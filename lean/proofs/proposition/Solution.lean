import Target
import NormSharp

open scoped Matrix.Norms.L2Operator ComplexOrder

theorem wishpool_solution : wishpool_target_prop := by
  intro r ε hr hε
  refine ⟨3,by decide,0,BourinNorm.left r ε,BourinNorm.right r ε,BourinNorm.off r,
    BourinNorm.normal_off r,?_,BourinNorm.assembled_psd hr hε,?_⟩
  · intro z hz
    rw [sub_zero,← BourinNorm.off_norm hr]
    exact spectrum.norm_le_norm_of_mem hz
  · rw [BourinNorm.diagonal_sum_norm hr hε]
    change 2*BourinNorm.long r ε+r-ε ≤ ‖BourinNorm.assembled r ε‖
    have h := BourinNorm.assembled_norm_lower hr hε
    have ht := BourinNorm.short_lt hr hε
    unfold BourinNorm.wide at h
    linarith
