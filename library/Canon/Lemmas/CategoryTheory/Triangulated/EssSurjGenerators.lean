import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Essential surjectivity from compact generators in the image

The essential image of a full triangulated functor that preserves coproducts is
triangulated and closed under coproducts.  So the functor is essentially surjective as soon as
the image contains compact objects that detect zero objects.

## Main results

* `CategoryTheory.Functor.essSurj_of_compact_generators`: the criterion.
-/

universe w

namespace CategoryTheory.Functor

open Category Limits Pretriangulated Triangulated

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [CategoryTheory.IsTriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]

/-- A full triangulated functor that preserves coproducts and has compact generators of
its target in its essential image is essentially surjective. -/
theorem essSurj_of_compact_generators [HasCoproducts.{w} C] [HasCoproducts.{w} D]
    [LocallySmall.{w} D] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    {ι : Type w} (S : ι → D)
    (hc : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} D ((S i)⟦n⟧))
    (hgen : ∀ X : D, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hS : ∀ i, F.essImage (S i)) : F.EssSurj := by
  have : ∀ J : Type w, F.essImage.IsClosedUnderColimitsOfShape (Discrete J) := fun J => by
    refine ⟨fun Z hZ => ?_⟩
    obtain ⟨hZ⟩ := hZ
    choose X e using fun j : J => hZ.prop_diag_obj ⟨j⟩
    let i : Discrete.functor X ⋙ F ≅ hZ.diag := Discrete.natIso fun j => (e j.as).some
    exact ⟨colimit (Discrete.functor X), ⟨IsColimit.coconePointsIsoOfNatIso
      (isColimitOfPreserves F (colimit.isColimit _)) hZ.isColimit i⟩⟩
  exact ⟨CompactLocalizing.prop_of_compact_generators F.essImage S hc hS hgen⟩

end CategoryTheory.Functor
