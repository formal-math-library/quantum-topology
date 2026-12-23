/-
Composition of arrows commutes with maps of 2-fold Segal spaces.
-/
import Canon.FusionFieldTheory.Proofs.Core.Composition
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Naturality of composition

A map of complete 2-fold Segal spaces carries composition witnesses to composition witnesses. So
on the homotopy categories of spaces of arrows it commutes with composition, naturally in both
arrows: this is the interchange law when the map is itself a composition along another direction.

* `FusionFieldTheory.Core.exists_compositionFunctor_natural`: **composition is natural.**
-/

universe u

open CategoryTheory Simplicial Opposite

namespace FusionFieldTheory.Core

open HigherCat NUpleSimplicialSpace

variable {X Y : NUpleSimplicialSpace.{u} 2}

/-- **Composition is natural in maps of complete 2-fold Segal spaces.** -/
theorem exists_compositionFunctor_natural (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (ψ : X ⟶ Y) (f g h : X.Obj) :
    Nonempty (compositionFunctor f g h hX ⋙ hoCat.map (homSpaceMap ψ f h) ≅
      (hoCat.map (homSpaceMap ψ f g)).prod (hoCat.map (homSpaceMap ψ g h)) ⋙
        compositionFunctor (objMap ψ f) (objMap ψ g) (objMap ψ h) hY) := by
  have := isEquivalence_witnessPair f g h hX
  let w := witnessPair f g h
  have e : w ⋙ (hoCat.map (homSpaceMap ψ f g)).prod (hoCat.map (homSpaceMap ψ g h)) =
      hoCat.map (compSpaceMap ψ f g h) ⋙
        witnessPair (objMap ψ f) (objMap ψ g) (objMap ψ h) := by
    have e₁ := congrArg hoCat.map (compSpaceMap_comp_compFirst ψ f g h)
    have e₂ := congrArg hoCat.map (compSpaceMap_comp_compSecond ψ f g h)
    rw [hoCat.map_comp, hoCat.map_comp] at e₁ e₂
    exact (congrArg₂ Functor.prod' e₁ e₂).symm
  have e₃ := congrArg hoCat.map (compSpaceMap_comp_compComposite ψ f g h)
  rw [hoCat.map_comp, hoCat.map_comp] at e₃
  let L := hoCat.map (homSpaceMap ψ f h)
  let R := (hoCat.map (homSpaceMap ψ f g)).prod (hoCat.map (homSpaceMap ψ g h)) ⋙
    compositionFunctor (objMap ψ f) (objMap ψ g) (objMap ψ h) hY
  let κ : w ⋙ compositionFunctor f g h hX ⋙ L ≅ w ⋙ R :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (compositionFunctorIso f g h hX) L ≪≫ eqToIso e₃.symm ≪≫
      Functor.isoWhiskerLeft (hoCat.map (compSpaceMap ψ f g h))
        (compositionFunctorIso (objMap ψ f) (objMap ψ g) (objMap ψ h) hY).symm ≪≫
      eqToIso (congrArg (· ⋙ compositionFunctor (objMap ψ f) (objMap ψ g) (objMap ψ h) hY)
        e.symm)
  exact ⟨((Functor.whiskeringLeft _ _ _).obj w).preimageIso κ⟩

end FusionFieldTheory.Core
