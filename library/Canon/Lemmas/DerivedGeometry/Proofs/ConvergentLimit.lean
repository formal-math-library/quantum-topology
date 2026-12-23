import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.AffineConvergence
import Canon.Lemmas.DerivedGeometry.Proofs.LimitDescent

/-!
# Convergence is a limit condition

A prestack is convergent when the functor to spaces that classifies it carries the Postnikov tower
of every animated algebra to a limit of spaces.

## Main results

* `SSet.isLocalAlong_iff_isLimitOfDiagram`: locality along a diagram in a simplicial set with an
  initial vertex.
* `InfinityCat.isLocalAlong_nerveMap_iff_isFinalCone`,
  `InfinityCat.isLocalAlong_nerveMap_iff_isLimitOfDiagram`: the same for a functor to a category
  with an initial object.
* `DerivedGeometry.Prestack.isConvergent_iff_isLimitOfDiagram`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityFoundations ComplementaryLemmas.DeformationTheory DerivedGeometry animatedAlgebras

noncomputable section

namespace SSet

open InfinityCat in
/-- **Locality along a cone is the limit condition**, for the inclusion `j : L ⟶ K` of a diagram in
a simplicial set `K` with an initial vertex, the cone point. -/
theorem isLocalAlong_iff_isLimitOfDiagram {B L K : SSet.{w + 1}} (hL : ∀ n, Small.{w} (L.obj n))
    {W : Over B} {F : B ⟶ kanComplexNerve.{w}} (hF : IsClassifiedBySpaces W.hom F) {j : L ⟶ K}
    {r : cylinderCone L ⟶ K} (hr : cylinderCone.base L ≫ r = j)
    (hr' : leftAnodyne (pushout.inl _ _ ≫ r : Δ[0] ⟶ K)) (T : K ⟶ B) {c : ConeOver (j ≫ T ≫ F)}
    (hc : coneCylinder c = pushout.inr _ _ ≫ r ≫ T ≫ F)
    (hc' : coneApex c = (r ≫ T ≫ F).app _ (cylinderCone.apex L)) :
    IsLocalAlong (Over.homMk j rfl : Over.mk (j ≫ T) ⟶ Over.mk T) W ↔ IsLimitOfDiagram _ c := by
  subst hr
  have hv : leftAnodyne (pushout.inl _ _ : Δ[0] ⟶ cylinderCone L) := by
    have h := cylinderCone.leftAnodyne_const_apex L
    rwa [cylinderCone.const_apex] at h
  have hρ := isLocalAlong_of_leftAnodyne_comp hv r hr' T hF.1
  let i : Over.mk ((cylinderCone.base L ≫ r) ≫ T) ⟶ Over.mk (r ≫ T) :=
    Over.homMk (cylinderCone.base L) (Category.assoc _ _ _).symm
  have hi : i ≫ (Over.homMk r rfl : Over.mk (r ≫ T) ⟶ Over.mk T) =
      Over.homMk (cylinderCone.base L ≫ r) rfl := Over.OverMorphism.ext rfl
  have h := isLocalAlong_base_iff_isLimitOfDiagram hL hF (r ≫ T) (c := c) hc hc'
  refine Iff.trans ?_ h
  exact ⟨fun h => hρ.of_comp_right (hi ▸ h), fun h => hi ▸ IsLocalAlong.comp (g := i) h hρ⟩

end SSet

namespace InfinityCat

variable {B : SSet.{w + 1}} {W : Over B} {F : B ⟶ kanComplexNerve.{w}} {I J : Type (w + 1)}
  [SmallCategory I] [SmallCategory J] {x : J} {G : I ⥤ J}

/-- **Locality along a cone is the limit condition**, for a functor `G` to a category with an
initial object `x`, the cone point. -/
theorem isLocalAlong_nerveMap_iff_isFinalCone (hF : IsClassifiedBySpaces W.hom F)
    (hI : ∀ n, Small.{w} ((nerve I).obj n)) (hx : IsInitial x)
    (α : (Functor.const I).obj x ⟶ G) (T : nerve J ⟶ B) :
    IsLocalAlong (Over.homMk (nerveMap G) rfl : Over.mk (nerveMap G ≫ T) ⟶ Over.mk T) W ↔
      IsFinalCone (nerveHomotopy α ≫ T ≫ F) ((T ≫ F).app (op ⦋0⦌) (nerveEquiv.symm x)) := by
  have : Quasicategory kanComplexNerve.{w} := SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨c, hc, hc'⟩ := exists_coneCylinder_eq (p := nerveMap G ≫ T ≫ F)
    (nerveHomotopy α ≫ T ≫ F) ((T ≫ F).app (op ⦋0⦌) (nerveEquiv.symm x))
    ((ι₀_nerveHomotopy_assoc α _).trans ((congrArg (· ≫ T ≫ F) (nerveMap_const x)).trans
      (SSet.const_comp _ _))) (ι₁_nerveHomotopy_assoc α _)
  let r : cylinderCone (nerve I) ⟶ nerve J :=
    pushout.desc (SSet.const (nerveEquiv.symm x)) (nerveHomotopy α)
      ((comp_const _ _).trans ((ι₀_nerveHomotopy α).trans (nerveMap_const x)).symm)
  have hr : cylinderCone.base _ ≫ r = nerveMap G := by
    rw [Category.assoc, pushout.inr_desc, ι₁_nerveHomotopy]
  have hr₀ : pushout.inl _ _ ≫ r = SSet.const (nerveEquiv.symm x) := pushout.inl_desc _ _ _
  have hr₁ : pushout.inr _ _ ≫ r = nerveHomotopy α := pushout.inr_desc _ _ _
  have hr' : leftAnodyne (pushout.inl _ _ ≫ r : Δ[0] ⟶ nerve J) :=
    hr₀ ▸ leftAnodyne_initialObject hx
  have hrx : r.app _ (cylinderCone.apex _) = nerveEquiv.symm x :=
    (SSet.yonedaEquiv_comp _ r).symm.trans
      ((congrArg SSet.yonedaEquiv hr₀).trans (yonedaEquiv_const _))
  refine (isLocalAlong_iff_isLimitOfDiagram hI hF hr hr' T (c := c)
    (hc.trans ((congrArg (· ≫ T ≫ F) hr₁.symm).trans (Category.assoc _ _ _)))
    (hc'.trans (congrArg ((T ≫ F).app _) hrx.symm))).trans ?_
  rw [← hc, ← hc']
  exact isLimitCone_iff_isFinalCone c

/-- **Locality along a cone is the limit condition**, for a functor `G` from a category with an
object to one with an initial object `x`, the cone point. -/
theorem isLocalAlong_nerveMap_iff_isLimitOfDiagram [Nonempty I] (hF : IsClassifiedBySpaces W.hom F)
    (hI : ∀ n, Small.{w} ((nerve I).obj n)) (hx : IsInitial x)
    (α : (Functor.const I).obj x ⟶ G) (T : nerve J ⟶ B) :
    IsLocalAlong (Over.homMk (nerveMap G) rfl : Over.mk (nerveMap G ≫ T) ⟶ Over.mk T) W ↔
      ∃ c : ConeOver (nerveMap G ≫ T ≫ F), coneCylinder c = nerveHomotopy α ≫ T ≫ F ∧
        IsLimitOfDiagram _ c := by
  have : Quasicategory kanComplexNerve.{w} := SSet.quasicategory_infinityCategoryOfSpaces
  have h₀ : ι₀ ≫ nerveHomotopy α ≫ T ≫ F =
      SSet.const ((T ≫ F).app (op ⦋0⦌) (nerveEquiv.symm x)) :=
    (ι₀_nerveHomotopy_assoc α _).trans ((congrArg (· ≫ T ≫ F) (nerveMap_const x)).trans
      (SSet.const_comp _ _))
  rw [isLocalAlong_nerveMap_iff_isFinalCone hF hI hx α T]
  refine ⟨fun h => ?_, fun ⟨c, hc, hl⟩ => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_coneCylinder_eq (p := nerveMap G ≫ T ≫ F) _ _ h₀
      (ι₁_nerveHomotopy_assoc α _)
    exact ⟨c, hc, (isLimitCone_iff_isFinalCone c).2 (by rwa [hc, hc'])⟩
  · have e := (ι₀_coneCylinder c).symm.trans ((congrArg (ι₀ ≫ ·) hc).trans h₀)
    let v : (nerve I) _⦋0⦌ := nerveEquiv.symm (Classical.arbitrary I)
    have hc' := (SSet.const_app_vertex _ v).symm.trans
      ((congrArg (fun φ => φ.app (op ⦋0⦌) v) e).trans (SSet.const_app_vertex _ v))
    exact hc ▸ hc' ▸ (isLimitCone_iff_isFinalCone c).1 hl

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

open InfinityCat in
/-- **Convergence is a limit condition**: the prestack given by a functor `F` to spaces is
convergent exactly when `F A` is the limit of the spaces `F Aₙ` for every algebra `A` with Postnikov
tower `⋯ → A₁ → A₀`. -/
theorem isConvergent_iff_isLimitOfDiagram {Y : Prestack k}
    {F : animatedAlgebras k ⟶ kanComplexNerve.{u}} (hF : IsClassifiedBySpaces Y.obj.hom F)
    (α : (Functor.const (AsSmall.{u + 1} ℕᵒᵖ)).obj (AsSmall.up.obj WithInitial.star) ⟶
      AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up) :
    Y.IsConvergent ↔ ∀ T : towerShape.{u} ⟶ animatedAlgebras k, IsPostnikovTower T →
      ∃ c : ConeOver (towerInclusion ≫ T ≫ F), coneCylinder c = nerveHomotopy α ≫ T ≫ F ∧
        IsLimitOfDiagram _ c :=
  forall₂_congr fun T _ => isLocalAlong_nerveMap_iff_isLimitOfDiagram hF small_nerve_tower
    (WithInitial.starInitial.isInitialObj AsSmall.equiv.functor _) α T

end DerivedGeometry.Prestack

end
