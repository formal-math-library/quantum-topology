import Canon.CobordismGeneral.ClassifyingSpace.Proofs.EdgeGroupoid
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Special
import Mathlib.CategoryTheory.Localization.Pi
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The edge groupoids of the classifying diagonals of tuples

The homotopy category commutes with finite products, and so does the free groupoid, a
localization at all morphisms. With the Segal maps weak equivalences, the edge groupoid of the
tuples is equivalent to the tuples of edge groupoids.

## Main results

* `CobordismGeneral.isEquivalence_pi_edgeMap`: edge groupoids commute with finite products.
* `CobordismGeneral.isEquivalence_pi_edgeMap_bordismDiagonal`: the Segal functors are
  equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat

noncomputable section

namespace CobordismGeneral

/-- The product of a family of categories, as a fan in the category of categories. -/
abbrev piFan {J : Type} (C : J → Cat.{u, u}) : Fan C :=
  Fan.mk (Cat.of (∀ j, C j)) fun j => (Pi.eval (fun j => C j) j).toCatHom

/-- The product of a family of categories is its product in the category of categories. -/
def isLimitPiFan {J : Type} (C : J → Cat.{u, u}) : IsLimit (piFan C) :=
  Fan.IsLimit.mk _ (fun s => (Functor.pi' fun j => (s.proj j).toFunctor).toCatHom)
    (fun _ _ => Cat.Hom.ext rfl)
    (fun _ _ hm => Cat.Hom.ext (Functor.pi_ext _ _ fun j => congrArg Cat.Hom.toFunctor (hm j)))

/-- The homotopy category of a finite product is the product of the homotopy categories. -/
theorem isEquivalence_pi_hoFunctor {m : ℕ} (X : Fin m → SSet.{u}) :
    (Functor.pi' fun j => (SSet.hoFunctor.map (Limits.Pi.π X j)).toFunctor).IsEquivalence := by
  have hlim := isLimitFanMkObjOfIsLimit SSet.hoFunctor X _ (productIsProduct X)
  let φ := hlim.conePointUniqueUpToIso (isLimitPiFan fun j => SSet.hoFunctor.obj (X j))
  have e : φ.hom.toFunctor =
      Functor.pi' fun j => (SSet.hoFunctor.map (Limits.Pi.π X j)).toFunctor :=
    Functor.pi_ext _ _ fun j => congrArg Cat.Hom.toFunctor
      (hlim.conePointUniqueUpToIso_hom_comp (isLimitPiFan fun j => SSet.hoFunctor.obj (X j)) ⟨j⟩)
  exact e ▸ (Cat.equivOfIso φ).isEquivalence_functor

/-- The edge groupoid of a finite product is the product of the edge groupoids. -/
theorem isEquivalence_pi_edgeMap {m : ℕ} (X : Fin m → SSet.{u}) :
    (Functor.pi' fun j => edgeMap (Limits.Pi.π X j)).IsEquivalence := by
  let C := fun j => (SSet.hoFunctor.obj (X j) : Type u)
  let P : SSet.hoFunctor.obj (∏ᶜ X) ⥤ ∀ j, C j :=
    Functor.pi' fun j => (SSet.hoFunctor.map (Limits.Pi.π X j)).toFunctor
  have : P.IsEquivalence := isEquivalence_pi_hoFunctor X
  let L := Functor.pi fun j => FreeGroupoid.of (C j)
  let L₁ := FreeGroupoid.of (SSet.hoFunctor.obj (∏ᶜ X))
  let L₂ := P ⋙ L
  have hL : L.IsLocalization (MorphismProperty.pi fun j => (⊤ : MorphismProperty (C j))) :=
    inferInstance
  have : L₂.IsLocalization ⊤ :=
    Functor.IsLocalization.of_equivalence_source L
      (MorphismProperty.pi fun j => (⊤ : MorphismProperty (C j))) L₂ ⊤ P.asEquivalence.symm
      (fun _ _ f _ => MorphismProperty.le_isoClosure _ _ trivial)
      (fun _ _ _ _ => inferInstance)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight P.asEquivalence.counitIso L ≪≫
        L.leftUnitor)
  exact Functor.isEquivalence_of_iso
    (Localization.isoUniqFunctor L₁ L₂ ⊤ (Functor.pi' fun j => edgeMap (Limits.Pi.π X j))
      (Iso.refl _)).symm

/-- The Segal functors of the edge groupoids of the classifying diagonals of tuples of bordisms
are equivalences. -/
theorem isEquivalence_pi_edgeMap_bordismDiagonal (n m : ℕ) :
    (Functor.pi' fun β : Fin m =>
      edgeMap ((bordismDiagonal n).map (SegalGamma.segalMorphism m β))).IsEquivalence := by
  let s := Limits.Pi.lift fun β : Fin m =>
    (bordismDiagonal n).map (SegalGamma.segalMorphism m β)
  have := isEquivalence_edgeMap (f := s) (isWeakEquivalence_pi_lift_bordismDiagonal n m)
  have := isEquivalence_pi_edgeMap fun _ : Fin m => (bordismDiagonal n).obj (1 : ℕ)
  have e : (edgeMap s ⋙ Functor.pi' fun β : Fin m =>
      edgeMap (Limits.Pi.π (fun _ : Fin m => (bordismDiagonal n).obj (1 : ℕ)) β)) =
      Functor.pi' fun β : Fin m =>
        edgeMap ((bordismDiagonal n).map (SegalGamma.segalMorphism m β)) :=
    Functor.pi_ext _ _ fun β =>
      (edgeMap_comp s _).symm.trans (congrArg edgeMap (Limits.Pi.lift_π _ β))
  rw [← e]
  infer_instance

end CobordismGeneral
