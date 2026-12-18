import Mathlib

namespace BourinNorm

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev I6 := Fin 3 ⊕ Fin 3
abbrev M6 := Matrix I6 I6 ℂ

def long (r e : ℝ) := r + r^2/e
def short (r e : ℝ) := r^2/long r e
def wide (r e : ℝ) := 2*long r e-short r e

theorem long_pos {r e : ℝ} (hr : 0<r) (he : 0<e) : 0<long r e := by
  unfold long
  positivity

theorem short_pos {r e : ℝ} (hr : 0<r) (he : 0<e) : 0<short r e := by
  unfold short
  have := long_pos hr he
  positivity

theorem prod_long_short {r e : ℝ} (hr : 0<r) (he : 0<e) :
    long r e * short r e = r^2 := by
  unfold short
  field_simp [ne_of_gt (long_pos hr he)]

theorem short_lt {r e : ℝ} (hr : 0<r) (he : 0<e) : short r e < e := by
  rw [short, div_lt_iff₀ (long_pos hr he)]
  unfold long
  rw [mul_add, mul_div_cancel₀ _ he.ne']
  nlinarith [mul_pos he hr]

theorem wide_ge {r e : ℝ} (hr : 0<r) (he : 0<e) : r≤wide r e := by
  have hL : r≤long r e := by
    unfold long
    have : 0≤r^2/e := by positivity
    linarith
  have ht : short r e≤r := by
    rw [short,div_le_iff₀ (long_pos hr he)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hL)]
  unfold wide
  linarith

def left (r e : ℝ) : M3 :=
  diagonal ![(long r e:ℂ),(wide r e:ℂ),(short r e:ℂ)]

def right (r e : ℝ) : M3 :=
  diagonal ![(long r e:ℂ),(short r e:ℂ),(wide r e:ℂ)]

def off (r : ℝ) : M3 :=
  !![0,(r:ℂ),0; 0,0,(r:ℂ); (r:ℂ),0,0]

def assembled (r e : ℝ) : M6 :=
  fromBlocks (left r e) (off r) (off r).conjTranspose (right r e)

theorem off_mul_adjoint (r : ℝ) :
    off r * (off r).conjTranspose = ((r:ℂ)^2) • (1:M3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off,Matrix.mul_apply,Fin.sum_univ_three,
    Matrix.conjTranspose_apply,Matrix.one_apply,pow_two]

theorem adjoint_mul_off (r : ℝ) :
    (off r).conjTranspose * off r = ((r:ℂ)^2) • (1:M3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off,Matrix.mul_apply,Fin.sum_univ_three,
    Matrix.conjTranspose_apply,Matrix.one_apply,pow_two]

theorem normal_off (r : ℝ) : off r * (off r).conjTranspose = (off r).conjTranspose * off r := by
  rw [off_mul_adjoint,adjoint_mul_off]

theorem off_norm {r : ℝ} (hr : 0<r) : ‖off r‖=r := by
  have h := l2_opNorm_conjTranspose_mul_self (off r)
  rw [adjoint_mul_off,norm_smul,norm_one,mul_one,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr] at h
  nlinarith [norm_nonneg (off r)]

theorem diagonal_sum (r e : ℝ) : left r e + right r e = ((2*long r e:ℝ):ℂ) • (1:M3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [left,right,wide,Matrix.one_apply] <;> push_cast <;> ring

theorem diagonal_sum_norm {r e : ℝ} (hr : 0<r) (he : 0<e) :
    ‖left r e + right r e‖ = 2*long r e := by
  rw [diagonal_sum,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by have := long_pos hr he; positivity)]

def gram (r e : ℝ) : Matrix I6 (Fin 3) ℂ := fun i =>
  match i with
  | .inl a => (if a=0 then ![(Real.sqrt (long r e):ℂ),0,0]
      else if a=1 then ![0,(Real.sqrt r:ℂ),0]
      else ![0,0,(Real.sqrt (short r e):ℂ)])
  | .inr a => (if a=0 then ![0,0,(Real.sqrt (long r e):ℂ)]
      else if a=1 then ![(Real.sqrt (short r e):ℂ),0,0]
      else ![0,(Real.sqrt r:ℂ),0])

def extra (r e : ℝ) : I6 → ℂ :=
  fun i => if i=Sum.inl 1 ∨ i=Sum.inr 2 then ((wide r e-r:ℝ):ℂ) else 0

theorem assembled_gram {r e : ℝ} (hr : 0<r) (he : 0<e) :
    assembled r e = gram r e * (gram r e).conjTranspose + diagonal (extra r e) := by
  have hL := (long_pos hr he).le
  have ht := (short_pos hr he).le
  have hsL := Real.mul_self_sqrt hL
  have hst := Real.mul_self_sqrt ht
  have hsr := Real.mul_self_sqrt hr.le
  have hcross : Real.sqrt (long r e)*Real.sqrt (short r e)=r := by
    rw [← Real.sqrt_mul hL,prod_long_short hr he,Real.sqrt_sq hr.le]
  have hcross' := mul_comm (Real.sqrt (short r e)) (Real.sqrt (long r e))
  rw [hcross] at hcross'
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [assembled,left,right,off,gram,extra,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_three,Matrix.fromBlocks] <;>
    push_cast <;> norm_cast <;> linarith

theorem assembled_psd {r e : ℝ} (hr : 0<r) (he : 0<e) :
    (assembled r e).PosSemidef := by
  rw [assembled_gram hr he]
  apply (posSemidef_self_mul_conjTranspose (gram r e)).add
  apply PosSemidef.diagonal
  intro i
  unfold extra
  split
  · change (0:ℂ) ≤ ((wide r e-r:ℝ):ℂ)
    exact_mod_cast (sub_nonneg.mpr (wide_ge hr he))
  · simp

def eigenvector : I6 → ℂ := fun i => if i=Sum.inl 1 ∨ i=Sum.inr 2 then 1 else 0

theorem eigenvector_eq (r e : ℝ) :
    assembled r e *ᵥ eigenvector = ((wide r e+r:ℝ):ℂ) • eigenvector := by
  funext i
  rcases i with i|i <;> fin_cases i <;>
    simp [assembled,left,right,off,eigenvector,Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.fromBlocks,add_comm]

theorem assembled_norm_lower {r e : ℝ} (hr : 0<r) (he : 0<e) :
    wide r e+r ≤ ‖assembled r e‖ := by
  let v : EuclideanSpace ℂ I6 := (EuclideanSpace.equiv I6 ℂ).symm eigenvector
  have hne : v≠0 := by
    intro h
    have hh := congrArg (fun v : EuclideanSpace ℂ I6 => v (Sum.inl 1)) h
    simpa [v,eigenvector] using hh
  have hnorm : 0<‖v‖ := norm_pos_iff.mpr hne
  have h := (assembled r e).l2_opNorm_mulVec v
  have heq : (assembled r e) *ᵥ (v : I6 → ℂ) = ((wide r e+r:ℝ):ℂ) • eigenvector := by
    exact eigenvector_eq r e
  rw [heq, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [wide_ge hr he])] at h
  exact le_of_mul_le_mul_right h hnorm

end
end BourinNorm
