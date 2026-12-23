/-
Classes presented by morphisms do not see twisted circles in slots.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BlowDown.Standard

/-!
# Removing a twisted circle

A tangle which presents a class in the class of a morphism with a twisted circle round some
strands gives one for the morphism without the circle.

## Main results

* `FiniteTypeFoundations.BlowDown.exists_withoutCircle_isPresentedClass`
-/

open CategoryTheory MonoidalCategory
open TangleB (FramedHom)
open TangleB.RibbonCat (ofList twistedCircle)

namespace FiniteTypeFoundations.BlowDown

/-- **The tangle without a twisted circle of a presented tangle.** -/
theorem exists_withoutCircle_isPresentedClass {g f k : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {v w p u : List Bool} (L : ofList v ⟶ ofList w ⊗ ofList p)
    (U : ofList w ⊗ ofList p ⟶ ofList u) {S : FramedTangleB (g + f) k} {y : CobordismClass g f}
    (hy : IsPresentedClass S y)
    (hcl : (FramedHom.stacking.real (L ≫ twistedCircle ε w ▷ ofList p ≫ U)).IsClassOf S) :
    ∃ (c : ℕ) (S' : FramedTangleB (g + f) c),
      (FramedHom.stacking.real (L ≫ U)).IsClassOf S' ∧ IsPresentedClass S' y := by
  have hS : HasStandardEnds S := by
    obtain ⟨B, M, hB, -⟩ := hy
    exact hB.hasStandardEnds
  obtain ⟨c, S', x, hS', hx⟩ := StatementNotions.BlowDown.exists_withoutCircle hε L U hS hcl
  exact ⟨c, S', hS', isPresentedClass_eq_of_twistedCircle hε L U hy hx hcl hS' ▸ hx⟩

end FiniteTypeFoundations.BlowDown
