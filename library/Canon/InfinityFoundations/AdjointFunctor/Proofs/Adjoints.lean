import Canon.InfinityCat.AccessibleFunctor
import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.SolutionSet.Existence

/-!
# Adjoints and the preservation of colimits and limits

A functor out of a presentable infinity-category into a locally small one has a right adjoint
exactly when it preserves small colimits.  A functor between presentable infinity-categories has
a left adjoint exactly when it is accessible and preserves small limits: the left adjoint moves
the generators to objects compact for a larger cardinal, and conversely every object is compact
for some cardinal, so has a small solution set.

See more: Lurie, *Higher topos theory*, Proposition 5.2.3.5, Proposition 5.4.7.7 and Corollary
5.5.2.9.

## Main results

* `InfinityFoundations.exists_rightAdjoint_iff`: left adjoints and colimits.
* `InfinityFoundations.preservesSmallLimits_of_isLeftAdjoint`: right adjoints and limits.
* `InfinityFoundations.exists_leftAdjoint_iff`: right adjoints, limits and accessibility.
-/

universe w u

open CategoryTheory Simplicial SSet

namespace InfinityFoundations

open InfinityCat

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- A functor of presentable infinity-categories has a right adjoint exactly when it preserves
small colimits. -/
theorem exists_rightAdjoint_iff (hC : InfinityCat.IsPresentable.{w} C)
    (hD : InfinityCat.IsPresentable.{w} D) (F : C ⟶ D) : (∃ G : D ⟶ C, IsLeftAdjoint F G) ↔ PreservesSmallColimits.{w} F := by
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let D' : SSet.QCat.{u} := ⟨D, inferInstance⟩
  let F' : C' ⟶ D' := ObjectProperty.homMk F
  constructor
  · rintro ⟨G, h⟩ K _ p c hc
    obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F')
      (G := (ObjectProperty.homMk G : D' ⟶ C')) h
    exact adj.mapsToColimit hc
  · intro hF
    obtain ⟨G, hG⟩ := exists_isLeftAdjoint_of_overObjects F' fun d =>
      exists_isStronglyFinal_overObjects hC (hasSmallFillers_of_locallySmall hD.2.1) F
        ((preservesSmallColimits_iff F).1 hF) d
    exact ⟨G.hom, hG⟩

/-- A functor with a left adjoint preserves small limits. -/
theorem preservesSmallLimits_of_isLeftAdjoint {F : C ⟶ D} {L : D ⟶ C}
    (h : IsLeftAdjoint L F) : InfinityCat.PreservesSmallLimits.{w} F := by
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let D' : SSet.QCat.{u} := ⟨D, inferInstance⟩
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction
    (F := (ObjectProperty.homMk L : D' ⟶ C')) (G := (ObjectProperty.homMk F : C' ⟶ D')) h
  exact adj.preservesSmallLimits

/-- A functor of presentable infinity-categories has a left adjoint exactly when it preserves
small limits and is accessible. -/
theorem exists_leftAdjoint_iff (hC : InfinityCat.IsPresentable.{w} C)
    (hD : InfinityCat.IsPresentable.{w} D) (F : C ⟶ D) :
    (∃ L : D ⟶ C, IsLeftAdjoint L F) ↔
      InfinityCat.PreservesSmallLimits.{w} F ∧ IsAccessibleFunctor.{w} F := by
  refine ⟨fun ⟨L, h⟩ => ⟨preservesSmallLimits_of_isLeftAdjoint h,
    isAccessibleFunctor_of_isLeftAdjoint hC hD h⟩, fun ⟨hlim, hacc⟩ => ?_⟩
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let D' : SSet.QCat.{u} := ⟨D, inferInstance⟩
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_of_underObjects
    (ObjectProperty.homMk F : C' ⟶ D')
    (exists_isStronglyInitial_of_isAccessibleFunctor hD hC hlim hacc)
  exact ⟨L.hom, hL⟩

end InfinityFoundations
