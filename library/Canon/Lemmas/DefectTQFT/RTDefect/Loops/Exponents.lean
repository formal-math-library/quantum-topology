/-
How often two strands of a braid pass below each other.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetryMul

/-!
# How often two strands of a braid pass below each other

Two strands of a braid that do not change places pass below each other equally often, counted with
signs.  If they change places, the one that goes to the right passes below once more.

## Main results

* `DefectTQFT.RTDefect.exponent_strand_sub`: the difference of the two numbers.
-/

open Braid Published3.closedBraidLongitude

namespace DefectTQFT.RTDefect

variable {n : ℕ}

/-- The strands of a product of two braids pass below each other in both of them. -/
theorem exponent_strand_mul (β γ : BraidGroup n) (j j' : Fin n) :
    exponent (BraidGroup.toPerm n (β * γ) j') (strand (β * γ) j) =
      exponent (BraidGroup.toPerm n γ j') (strand γ j) *
        exponent (BraidGroup.toPerm n β (BraidGroup.toPerm n γ j'))
          (strand β (BraidGroup.toPerm n γ j)) := by
  rw [strand_mul, map_mul (exponent _), map_mul (BraidGroup.toPerm n), Equiv.Perm.mul_apply,
    exponent_artinRepresentation (exists_isStrandLongitude β)]

/-- **How often two strands pass below each other**: the difference depends only on the order of
their ends. -/
theorem exponent_strand_sub (β : BraidGroup n) {j j' : Fin n} (h : j ≠ j') :
    (exponent (BraidGroup.toPerm n β j') (strand β j)).toAdd -
        (exponent (BraidGroup.toPerm n β j) (strand β j')).toAdd =
      (if j < j' then 1 else 0) -
        if BraidGroup.toPerm n β j < BraidGroup.toPerm n β j' then 1 else 0 := by
  have hone (k : Fin n) : strand (1 : BraidGroup n) k = 1 :=
    strand_eq (by simp [IsStrandLongitude])
  have hβ : β ∈ Subgroup.closure (Set.range (BraidGroup.σ (n := n))) :=
    BraidGroup.closure_range_σ (n := n) ▸ Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction generalizing j j' with
  | mem β hβ =>
    obtain ⟨a, rfl⟩ := hβ
    have hof (k l : Fin n) : (exponent k (FreeGroup.of l)).toAdd = if l = k then 1 else 0 := by
      rw [exponent, FreeGroup.lift_apply_of, Pi.mulSingle_apply]
      split_ifs <;> simp_all
    rw [strand_eq (isStrandLongitude_σ a j), strand_eq (isStrandLongitude_σ a j'),
      BraidGroup.toPerm_σ_eq_swap a]
    simp only [apply_ite (exponent _), map_one, apply_ite Multiplicative.toAdd, toAdd_one, hof,
      Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def] at h ⊢
    split_ifs <;> (try dsimp only at *) <;> omega
  | one => simp [hone]
  | mul β γ _ _ hβ hγ =>
    have h₁ := hγ h
    have h₂ := hβ ((BraidGroup.toPerm n γ).injective.ne h)
    rw [exponent_strand_mul, exponent_strand_mul, toAdd_mul, toAdd_mul, map_mul,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    omega
  | inv β _ hβ =>
    have hinv (k : Fin n) : BraidGroup.toPerm n β (BraidGroup.toPerm n β⁻¹ k) = k := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    have h₁ := hβ ((BraidGroup.toPerm n β⁻¹).injective.ne h)
    have h₂ (j j' : Fin n) := congrArg Multiplicative.toAdd (exponent_strand_mul β β⁻¹ j j')
    simp only [mul_inv_cancel, hone, map_one, toAdd_one, toAdd_mul, hinv] at h₁ h₂
    have h₃ := h₂ j j'
    have h₄ := h₂ j' j
    omega

end DefectTQFT.RTDefect
