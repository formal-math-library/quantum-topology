import Canon.Lemmas.DerivedGeometry.PerfectStacks.CofreeDescent

/-!
# With a compact unit dualisable objects are compact

Maps out of an object with a dual are maps out of the unit, so they see only finitely many summands
of a coproduct when those out of the unit do, tensoring preserving coproducts.

See more: Ben-Zvi–Francis–Nadler, proof of Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.factorsFiniteSums_of_exactPairing`: the statement.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open CategoryTheory.Triangulated.CompactThick
open scoped ZeroObject

universe w v u v₂ u₂

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (W : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight W)]

/-- With a compact unit, dualisable objects are compact. -/
theorem factorsFiniteSums_of_exactPairing (h : factorsFiniteSums.{w} C (𝟙_ C)) (X X' : C)
    [ExactPairing X X'] : factorsFiniteSums.{w} C X := by
  intro J Y _ f
  obtain ⟨s, hs⟩ := finitelySupported_of_adjunction Adjunction.id (tensorRight X')
    (Functor.rightUnitor _) (X := 𝟙_ C) h Y
    (tensorRightHomEquiv (𝟙_ C) X X' (∐ Y) ((λ_ X).hom ≫ f))
  refine ⟨s, (cancel_epi (λ_ X).hom).1 ?_⟩
  apply (tensorRightHomEquiv (𝟙_ C) X X' (∐ Y)).injective
  rw [← Category.assoc, tensorRightHomEquiv_naturality]
  exact hs

end DerivedGeometry.PerfectStacks
