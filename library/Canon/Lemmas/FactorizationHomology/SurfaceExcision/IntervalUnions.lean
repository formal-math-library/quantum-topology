/-
Disjoint unions and images of intervals, in every universe.
-/
import Canon.Lemmas.FactorizationHomology.IntervalCoCartesian
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalMotion
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.Category.ULift

/-!
# Disjoint unions and images of families of disc-like open subsets

In every universe a morphism of families whose target consists of the unions of the members of
its source is coCartesian over pointed finite sets.  A continuous increasing map of the line
carries families of disc-like open subsets to families of disc-like open subsets.

## Main definitions

* `FactorizationHomology.IntervalOp.imageFunctor`

## Main results

* `FactorizationHomology.IntervalOp.Fam.isCoCartesianEdge_of_mem_eq`
* `FactorizationHomology.IntervalOp.isDiscLike_image`
-/

universe u

open CategoryTheory Simplicial Set InfinityCat

namespace FactorizationHomology.IntervalOp

namespace Fam

variable {J : Set ℝ}

/-- A morphism of families whose target consists of the unions of the members of its source is
coCartesian over pointed finite sets. -/
theorem isCoCartesianEdge_of_mem_eq {X Y : Fam.{u} J} (f : X ⟶ Y)
    (hf : ∀ j, Y.mem j = pushMem X f.down.1 j) :
    IsCoCartesianEdge (IntervalOp.proj.{u} J) (ComposableArrows.mk₁ f) := by
  let B := ULiftHom.{u} FinPtd.{u + 1}
  let P : Fam.{u} J ⥤ B := Fam.index J ⋙ ULiftHom.up
  let toB : NFin.{u + 1} ⟶ nerve B :=
    { app := fun _ => ↾fun c => c ⋙ ULiftHom.up
      naturality := fun _ _ _ => rfl }
  let ofB : nerve B ⟶ NFin.{u + 1} :=
    { app := fun _ => ↾fun c => c ⋙ ULiftHom.down
      naturality := fun _ _ _ => rfl }
  have hto : IntervalOp.proj.{u} J ≫ toB = nerveMap P := rfl
  have hof : nerveMap P ≫ ofB = IntervalOp.proj.{u} J := rfl
  have h : IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) :=
    (isCoCartesianEdge_nerveMap_mk₁_iff P f).2 fun Z g w hw => by
      obtain ⟨h, ⟨hh, hfh⟩, huniq⟩ :=
        existsUnique_of_mem_eq f hf g w.down (congrArg ULift.down hw)
      exact ⟨h, ⟨ULift.ext _ _ hh, hfh⟩,
        fun h' hh' => huniq h' ⟨congrArg ULift.down hh'.1, hh'.2⟩⟩
  intro n σ₀ τ hτ hσ₀
  obtain ⟨σ, hσ, hστ⟩ := h n σ₀ (τ ≫ toB)
    (by rw [← hto, ← Category.assoc, hτ, Category.assoc]) hσ₀
  refine ⟨σ, hσ, ?_⟩
  rw [← hof, ← Category.assoc, hστ, Category.assoc,
    show toB ≫ ofB = 𝟙 NFin.{u + 1} from rfl, Category.comp_id]

end Fam

/-- The image of a disc-like open subset of the line under an increasing continuous map is
disc-like. -/
theorem isDiscLike_image {g : ℝ → ℝ} (hg : Continuous g) (hm : StrictMono g) {U : Set ℝ}
    (hU : IsDiscLike univ U) : IsDiscLike univ (g '' U) := by
  have h := isDiscLike_motionCore hg hm zero_le_one le_rfl le_rfl hU (isSteady_self g 1 U)
  rwa [motionCore_self, linearPath_one] at h

/-- The functor that replaces each member of a family by its image under an increasing
continuous map of the line. -/
def imageFunctor (g : ℝ → ℝ) (hg : Continuous g) (hm : StrictMono g) :
    Fam.{u} (univ : Set ℝ) ⥤ Fam.{u} (univ : Set ℝ) where
  obj X := Fam.of fun i => ⟨g '' X.mem i, isDiscLike_image hg hm (X.down.2 i).2⟩
  map f := Fam.homMk f.down.1
    ⟨fun i i' j hi hi' hne => (disjoint_image_iff hm.injective).2 (f.down.2.1 i i' j hi hi' hne),
      fun i j hi => image_mono (f.down.2.2 i j hi)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end FactorizationHomology.IntervalOp
