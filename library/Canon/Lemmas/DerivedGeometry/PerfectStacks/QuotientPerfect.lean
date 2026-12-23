import Canon.Lemmas.DerivedGeometry.PerfectStacks.UnitGenerated
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Objects built finitely from dualisable objects are dualisable

An object built finitely from objects with dualisable shifts is dualisable once it has an internal
hom to the unit; this is how the compact objects of a quotient stack, built from the twisted
generators, are seen to be dualisable (Ben-Zvi–Francis–Nadler, Corollary 3.22).

## Main results

* `DerivedGeometry.PerfectStacks.exists_exactPairing_shift`: shifts of dualisable objects.
* `DerivedGeometry.PerfectStacks.exists_exactPairing_of_envelope`: duals of finitely built objects.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open scoped ZeroObject

universe w v u

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]

/-- If the shifts of the unit are dualisable, so are the shifts of a dualisable object. -/
lemma exists_exactPairing_shift [∀ M : C, (tensorLeft M).CommShift ℤ]
    (hline : ∀ n : ℤ, ∃ L : C, Nonempty (ExactPairing ((𝟙_ C)⟦n⟧) L)) {W W' : C}
    [ExactPairing W W'] (n : ℤ) : ∃ L : C, Nonempty (ExactPairing (W⟦n⟧) L) := by
  obtain ⟨L, ⟨_⟩⟩ := hline n
  exact ⟨L ⊗ W', ⟨exactPairingCongrLeft (X' := W ⊗ (𝟙_ C)⟦n⟧)
    ((shiftFunctor C n).mapIso (ρ_ W).symm ≪≫
    (((tensorLeft W).commShiftIso n).app (𝟙_ C)).symm)⟩⟩

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [MonoidalPreadditive C] [∀ M : C, (tensorRight M).CommShift ℤ]
  [∀ M : C, (tensorRight M).IsTriangulated]

/-- An object built finitely from objects with dualisable shifts is dualisable, once it has an
internal hom to the unit. -/
theorem exists_exactPairing_of_envelope [IsTriangulated C] {P : ObjectProperty C} [P.Nonempty]
    (hP : ∀ W, P W → ∀ n : ℤ, ∃ L : C, Nonempty (ExactPairing (W⟦n⟧) L)) {D M : C}
    {e : D ⊗ M ⟶ 𝟙_ C} (he : IsTransposeUniversal e) (hM : P.triangEnvelope M) :
    ∃ p : ExactPairing M D, p.evaluation' = e := by
  have := isTriangulated_universalAt (e := e)
  have hle : P.triangEnvelope ≤ universalAt e :=
    (ObjectProperty.triangEnvelope_le_iff _).2 fun W hW n => by
      obtain ⟨L, ⟨_⟩⟩ := hP W hW n
      exact isTransposeUniversal_pairingAt_of_exactPairing he _ L
  have hMM : IsTransposeUniversal (pairingAt e M) :=
    isTransposeUniversal_pairingAt_iso ((shiftFunctorZero C ℤ).app M).symm (hle _ hM 0)
  have h₁ : IsTransposeUniversal (pairingAt e (𝟙_ C)) :=
    he.of_iso (λ_ D).hom (𝟙 _) (by rw [pairingAt_unit, Category.comp_id])
  exact exists_exactPairing_of_pairingTransposeRight e (hMM (𝟙_ C)).2 (h₁ (D ⊗ 𝟙_ C)).1

end DerivedGeometry.PerfectStacks
