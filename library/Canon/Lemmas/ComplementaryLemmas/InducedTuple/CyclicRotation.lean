import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal

/-!
# The cyclic group permutes the places freely and transitively

## Main definitions

* `ComplementaryLemmas.InducedTuple.rotationTo`: the rotation that takes a fixed place to a given one.
-/

universe u

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.InducedTuple

/-- A power of the rotation adds its exponent. -/
theorem finRotate_pow_apply {n : ℕ} (k : ℕ) (i : Fin (n + 1)) :
    (finRotate (n + 1) ^ k) i = i + Fin.ofNat (n + 1) k := by
  induction k with
  | zero => exact (add_zero i).symm
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, add_assoc]
    refine congrArg (i + ·) (Fin.ext ?_)
    simp [Fin.val_add]

/-- The cyclic group permutes the places freely and transitively. -/
theorem bijective_cyclicRotation {n : ℕ} (i : Fin n) : Function.Bijective
    fun g : FinPointed.cyclicGroup.{u} n => FinPointed.cyclicRotation n g i := by
  obtain _ | n := n
  · exact i.elim0
  have h (j : Fin (n + 1)) : (finRotate (n + 1) ^ (j - i).val) i = j := by
    rw [finRotate_pow_apply, Fin.ofNat_val_eq_self, add_sub_cancel]
  constructor
  · rintro ⟨f, k, rfl⟩ ⟨f', l, rfl⟩ hkl
    refine congrArg ULift.up (Subtype.ext (Equiv.ext fun j => ?_))
    change (finRotate (n + 1) ^ k) i = (finRotate (n + 1) ^ l) i at hkl
    change (finRotate (n + 1) ^ k) j = (finRotate (n + 1) ^ l) j
    have hc (m : ℤ) : (finRotate (n + 1) ^ m) j =
        (finRotate (n + 1) ^ (j - i).val) ((finRotate (n + 1) ^ m) i) := by
      conv_lhs => rw [← h j]
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, ← zpow_add,
        add_comm m]
    rw [hc, hc, hkl]
  · exact fun j => ⟨⟨_, ((j - i).val : ℤ), rfl⟩, h j⟩

/-- The element of the cyclic group that takes a fixed place to a given one. -/
def rotationTo {n : ℕ} (i : Fin n) : Fin n ≃ FinPointed.cyclicGroup.{u} n :=
  (Equiv.ofBijective _ (bijective_cyclicRotation i)).symm

theorem cyclicRotation_rotationTo {n : ℕ} (i j : Fin n) :
    FinPointed.cyclicRotation.{u} n (rotationTo i j) i = j :=
  Equiv.ofBijective_apply_symm_apply _ (bijective_cyclicRotation i) j

end ComplementaryLemmas.InducedTuple
