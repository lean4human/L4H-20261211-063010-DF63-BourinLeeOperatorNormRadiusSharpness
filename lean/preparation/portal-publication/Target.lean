import Mathlib

open scoped Matrix.Norms.L2Operator ComplexOrder

def wishpool_target_prop : Prop :=
  ∀ r ε : ℝ, 0 < r → 0 < ε →
    ∃ n : ℕ, 1 ≤ n ∧
      ∃ (center : ℂ) (A B N : Matrix (Fin n) (Fin n) ℂ),
        let block := Matrix.fromBlocks A N (Matrix.conjTranspose N) B
        N * Matrix.conjTranspose N = Matrix.conjTranspose N * N ∧
        (∀ z ∈ spectrum ℂ N, ‖z - center‖ ≤ r) ∧
        block.PosSemidef ∧
        ‖A + B‖ + r - ε ≤ ‖block‖
