import Canon.GroupTheory.Coxeter.AffineWeyl

namespace AffineWeyl.Widening.AffineLength

/-- The source's assumption fails: the transposition `(0 1)` of `ℤ` does not commute with the shift
by `2`, so it is not in `W̃'` of type `Ã₁`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.
Catalogue: rt-con-length-function-affine-symmetric-group. -/
theorem swap_not_periodic :
    ¬ ∀ i : ℤ, Equiv.swap (0 : ℤ) 1 (i + 2) = Equiv.swap (0 : ℤ) 1 i + 2 := by
  intro h
  have h0 := h 0
  norm_num [Equiv.swap_apply_def] at h0

/-- `(0, 1)` is an inversion of the transposition `(0 1)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.

Catalogue: rt-con-length-function-affine-symmetric-group. -/
theorem mem_affineInversions_swap :
    ((0 : ℤ), (1 : ℤ)) ∈ (Equiv.swap (0 : ℤ) 1).affineInversions :=
  ⟨zero_lt_one, by rw [Equiv.swap_apply_right, Equiv.swap_apply_left]; exact zero_lt_one⟩

/-- `(0, 1)` is the only inversion of the transposition `(0 1)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.

Catalogue: rt-con-length-function-affine-symmetric-group. -/
theorem eq_of_mem_affineInversions_swap {p : ℤ × ℤ}
    (hp : p ∈ (Equiv.swap (0 : ℤ) 1).affineInversions) : p = (0, 1) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨hij, hs⟩ := hp
  change i < j at hij
  change Equiv.swap (0 : ℤ) 1 j < Equiv.swap (0 : ℤ) 1 i at hs
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at hs
  have hi : i = 0 := by split_ifs at hs <;> omega
  have hj : j = 1 := by split_ifs at hs <;> omega
  rw [hi, hj]

/-- The declaration evaluated outside `W̃'`: `l((0 1)) = 1` for `n = 2`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.
Catalogue: rt-con-length-function-affine-symmetric-group. -/
theorem affineLength_swap : (Equiv.swap (0 : ℤ) 1).affineLength 2 = 1 := by
  rw [Equiv.Perm.affineLength, Nat.card_eq_one_iff_exists]
  refine ⟨Quot.mk _ ⟨_, mem_affineInversions_swap⟩, fun y ↦ ?_⟩
  induction y using Quot.ind with
  | mk p =>
    have hp := eq_of_mem_affineInversions_swap p.2
    congr 1
    exact Subtype.ext hp

end AffineWeyl.Widening.AffineLength
