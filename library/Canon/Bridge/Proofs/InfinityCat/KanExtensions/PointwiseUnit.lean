import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Transport
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.UnitPrism
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Small colimits give pointwise left Kan extensions

For small quasicategories `C` and `D` the slices `C ×_D D_{/d}` are small, so a quasicategory with
small colimits has the colimits along any `f : C ⟶ D`.  The unit of an extension to the collage by
colimit cocones, read on the slices of the join construction, exhibits its values on `D` as a
pointwise left Kan extension.

## Main results

* `InfinityCat.KanExtensions.hasColimitsAlong_of_hasSmallColimits`
* `InfinityCat.KanExtensions.isPointwiseLeftKanExtension_of_isExtendedAt`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase)
open InfinityFoundations (sliceOverCone IsPointwiseLeftKanExtension)

universe w u

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}} [Quasicategory E] (f : C ⟶ D)

omit [Quasicategory E] in
/-- The slices of small simplicial sets are small. -/
theorem small_comma (hC : ∀ n, Small.{w} (C.obj n)) (hD : ∀ n, Small.{w} (D.obj n))
    (d : D _⦋0⦌) (n : SimplexCategoryᵒᵖ) : Small.{w} ((comma f d : SSet.{u}).obj n) := by
  have := hC n
  have := hD (op ⦋n.unop.len + 1⦌)
  exact small_of_injective
    (f := fun z : (comma f d : SSet.{u}).obj n ↦
      ((z.1.1.1, z.1.2) : D.obj (op ⦋n.unop.len + 1⦌) × C.obj n))
    fun z z' e ↦ Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (congrArg Prod.snd e :))

/-- A quasicategory with small colimits has the colimits along a map of small simplicial sets. -/
theorem hasColimitsAlong_of_hasSmallColimits (hC : ∀ n, Small.{w} (C.obj n))
    (hD : ∀ n, Small.{w} (D.obj n)) (hE : HasSmallColimits.{w} E) (F : C ⟶ E) :
    HasColimitsAlong f F := fun d ↦
  (hE _ (small_comma f hC hD d) ((SSet.baseChange.complex f (overVertex.forget d)).ι ≫ snd _ _ ≫ F)).elim fun c hc ↦
    ⟨_, _, ι₀_coconeCylinder c,
      isColimitCocone_iff_isColimitCylinder.1 (isColimitCocone_of_sset hc)⟩

/-- The unit of an extension by colimit cocones to the collage exhibits its values on the base as
a pointwise left Kan extension. -/
theorem isPointwiseLeftKanExtension_of_isExtendedAt [Quasicategory D] {G : mapCollage f ⟶ E}
    (hG : ∀ d, IsExtendedAt (IsSource f) G ((inclBase f).app _ d)) :
    IsPointwiseLeftKanExtension f (inclSource f ≫ G) (inclBase f ≫ G)
      (inclSource f ▷ Δ[1] ≫ toBase f ≫ G) := by
  refine ⟨by rw [ι₀_comp_assoc, ← Category.assoc ι₀, SSet.mapCollage.ι₀_toBase, Category.id_comp],
    by rw [ι₁_comp_assoc, ← Category.assoc ι₁, SSet.mapCollage.ι₁_toBase, Category.assoc,
      reassoc_of% SSet.mapCollage.inclSource_proj f], fun d ↦ ?_⟩
  obtain ⟨σ, h₂, h₀, hk⟩ := exists_unit_comp_commaCone f (hG d)
  let P : SSet.{u} := pullback f (Export.sliceOverVertexForget d)
  have hP : IsPullback (pullback.fst f (Export.sliceOverVertexForget d))
      (pullback.snd f _ ≫ (Export.SliceOverVertexBridge.iso d).hom) f (overVertex.forget d) :=
    (IsPullback.of_hasPullback f (Export.sliceOverVertexForget d)).of_iso
      (Iso.refl _) (Iso.refl _) (Export.SliceOverVertexBridge.iso d) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [sliceOverVertexForget_eq])
  let j := (baseChange.isPullback f (overVertex.forget d)).isoIsPullback _ _ hP
  have hj₁ : j.inv ≫ commaProj f d = pullback.fst f _ :=
    IsPullback.isoIsPullback_inv_fst _ _ (baseChange.isPullback f (overVertex.forget d)) hP
  have hj₂ : j.inv ≫ (SSet.baseChange.complex f (overVertex.forget d)).ι ≫ fst _ _ =
      pullback.snd f _ ≫ (Export.SliceOverVertexBridge.iso d).hom :=
    IsPullback.isoIsPullback_inv_snd _ _ (baseChange.isPullback f (overVertex.forget d)) hP
  refine ⟨j.inv ▷ Δ[2] ≫ σ, ?_, ?_, ?_⟩
  · rw [← Category.assoc, whisker_exchange, Category.assoc, h₂, ← comp_whiskerRight_assoc, hj₁]
  · rw [← Category.assoc, whisker_exchange, Category.assoc, h₀, commaCone, sliceOverCone_eq]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, hj₂, comp_whiskerRight_assoc]
  · rw [← Category.assoc, whisker_exchange, Category.assoc, isColimitCocone_iff_isColimitCylinder]
    exact Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _ hk

end InfinityCat.KanExtensions
