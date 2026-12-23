import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveMonoids
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.Quasicategory.ShapeIso
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Functors to the nerve of a large category

For a small category `J` the maps from the nerve of `J` to the nerve of a large category `D` form
the nerve of the category of functors from `J` to `D`.

## Main definitions and results

* `ComplementaryLemmas.NerveFunctors.functorsIso`: the isomorphism.
* `ComplementaryLemmas.NerveFunctors.functorsIso_hom_comp_evalAt`: the value at an object of `J`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed InfinityCat.FunctorNerve

noncomputable section

namespace ComplementaryLemmas.NerveFunctors

variable (J : Type) [SmallCategory J] (D : Type (u + 1)) [Category.{u} D]

/-- The nerve of `J`, with its morphisms in a larger universe. -/
def shapeIso : nerve (AsSmall.{u + 1} J) ≅ smallNerve.{u} (ULiftHom.{u} J) where
  hom := nerveMap (AsSmall.down ⋙ ULiftHom.up ⋙ AsSmall.up)
  inv := nerveMap (AsSmall.down ⋙ ULiftHom.down ⋙ AsSmall.up)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The functors from `J`, with its morphisms in a larger universe. -/
def categoryIso : (nerve (J ⥤ D) : SSet.{u + 1}) ≅ nerve (ULiftHom.{u} J ⥤ D) where
  hom := nerveMap ((Functor.whiskeringLeft _ _ D).obj ULiftHom.down)
  inv := nerveMap ((Functor.whiskeringLeft _ _ D).obj ULiftHom.up)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The nerve of functors as maps between nerves. -/
def nerveIso :
    nerve (ULiftHom.{u} J ⥤ D) ≅ (ihom (smallNerve.{u} (ULiftHom.{u} J))).obj (nerve D) :=
  ⟨ofFunctorNerve _ D, toFunctorNerve _ D, ofFunctorNerve_toFunctorNerve,
    toFunctorNerve_ofFunctorNerve⟩

/-- **The nerve of the category of functors** is the simplicial set of maps between nerves. -/
def functorsIso : (nerve (J ⥤ D) : SSet.{u + 1}) ≅
    (ihom (nerve (AsSmall.{u + 1} J))).obj (nerve D) :=
  have := ShapeIso.isIso_pre_app (shapeIso.{u} J) (nerve D)
  categoryIso J D ≪≫ nerveIso J D ≪≫ asIso ((pre (shapeIso.{u} J).hom).app (nerve D))

/-- Functors as maps between nerves, evaluated on chains. -/
theorem uncurry_functorsIso_hom : uncurry (functorsIso J D).hom =
    (_ ◁ (categoryIso J D).hom) ≫ ((shapeIso.{u} J).hom ▷ _) ≫ evalNerve (ULiftHom.{u} J) D := by
  have h : (functorsIso J D).hom = (categoryIso J D).hom ≫ curry (evalNerve _ D) ≫
    (pre (shapeIso.{u} J).hom).app (nerve D) := rfl
  rw [h, uncurry_natural_left]
  refine congrArg (_ ≫ ·) ?_
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, whiskerLeft_curry_ihom_ev_app]

variable {J D}

/-- The vertex of an object of `J`. -/
abbrev vertex (n : J) : (nerve (AsSmall.{u + 1} J)) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj n)

/-- **The value at an object of `J`** is the value of functors. -/
theorem functorsIso_hom_comp_evalAt (n : J) : (functorsIso J D).hom ≫ evalAt (nerve D) (vertex n) =
    nerveMap ((CategoryTheory.evaluation J D).obj n) := by
  rw [InfinityCat.comp_evalAt, uncurry_functorsIso_hom]
  ext d y
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i k f ↦ heq_of_eq ?_
  exact (congrArg (_ ≫ ·) (((y : ComposableArrows (J ⥤ D) _).obj k).map_id n)).trans
    (Category.comp_id _)

/-- **The map of nerves of a functor** on the finite based sets `⟨n⟩`. -/
theorem homOfVertex_functorsIso_hom_app (F : (nerve (FinBasedSet.Skel ⥤ D) : SSet.{u + 1}) _⦋0⦌) :
    homOfVertex ((functorsIso FinBasedSet.Skel D).hom.app _ F) =
      NerveMonoids.nerveOf (nerveEquiv F) := by
  rw [homOfVertex_app, uncurry_functorsIso_hom]
  obtain ⟨F, rfl⟩ := nerveEquiv.symm.surjective F
  ext d y
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i k f ↦ heq_of_eq (Category.id_comp _)

end ComplementaryLemmas.NerveFunctors
