import Canon.DefectTQFT.TrivialRT.Marking
import Canon.DefectTQFT.TrivialRT.StateSum.Sanity
import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests of the Euler weights

* Every non-zero scalar is a weight and zero is none.
* A surface without defects has the field as its space of states, and the weights are the
  invertible elements of this algebra.
* Two balls that a sphere separates in the three-sphere contribute the squares of their weights.
* Over the field with three elements there are two weights.
-/

noncomputable section

namespace DefectTQFT.MarkingSanity

variable {k : Type} [Field k]

/-- The weights are the non-zero scalars. -/
theorem exists_weight_iff (a : k) : (∃ φ : EulerWeight k, (φ : k) = a) ↔ a ≠ 0 :=
  ⟨fun ⟨φ, h⟩ => h ▸ φ.ne_zero, fun h => ⟨Units.mk0 a h, rfl⟩⟩

/-- The weights are the invertible states of a surface without defects. -/
theorem nonempty_units_states_equiv (M : StratifiedComplex (trivialRTLabel k) 1)
    [IsEmpty (SurfaceCell M)] [IsEmpty (LineCell M)] :
    Nonempty ((ObjectColouring M → k)ˣ ≃* EulerWeight k) :=
  haveI : Unique (ObjectColouring M) := ⟨⟨isEmptyElim, isEmptyElim⟩, fun _ => Subsingleton.elim _ _⟩
  ⟨Units.mapEquiv (RingEquiv.piUnique fun _ : ObjectColouring M => k).toMulEquiv⟩

/-- A ball has Euler characteristic one, so the regions on the two sides of a sphere in the
three-sphere contribute the squares of their weights. -/
theorem value_sphere (φ φ' : EulerWeight k)
    (cin cout : ObjectColouring (StateSumSanity.noEnd k)) :
    (StateSumSanity.sphereChoices 1 φ φ').stateSum id id cin cout = (φ : k) ^ 2 * (φ' : k) ^ 2 := by
  simp [StateSumSanity.stateSum_sphereInS3]

/-- Over the field with three elements there are two weights. -/
theorem card_weight_three : Nat.card (EulerWeight (ZMod 3)) = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

end DefectTQFT.MarkingSanity

end
