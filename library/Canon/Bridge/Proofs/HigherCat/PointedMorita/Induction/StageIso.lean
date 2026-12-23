import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.BoundaryLevels

/-!
# Isomorphic stages have isomorphic restrictions

A map of stages carrying facets to facets pulls families of levels back, compatibly with the
restrictions to the boundaries, and isomorphic stages have isomorphic restriction maps.

## Main results

* `HigherCat.Bridge.BoundaryStage.Iso.nonempty_arrowIso`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex NerveSection IsStablyCompositeLevel)

namespace HigherCat.Bridge.BoundaryStage

variable {n m : ℕ}

/-- A natural map of multi-simplices carrying facets to facets. -/
structure Hom (σ τ : BoundaryStage n m) where
  /-- The map of multi-simplices. -/
  index : σ.index ⟶ τ.index
  /-- The facet of a facet. -/
  onFacet : σ.Facet → τ.Facet
  /-- The map of the multi-simplices of the facets. -/
  facetIndex : ∀ i, σ.facetIndex i ⟶ τ.facetIndex (onFacet i)
  /-- The inclusions of the facets agree. -/
  comm : ∀ i, σ.facet i ≫ index = facetIndex i ≫ τ.facet (onFacet i)

/-- An isomorphism of stages: inverse natural maps carrying facets to facets. -/
structure Iso (σ τ : BoundaryStage n m) where
  /-- The map. -/
  hom : Hom σ τ
  /-- The inverse. -/
  inv : Hom τ σ
  /-- The composite is the identity. -/
  hom_inv_id : hom.index ≫ inv.index = 𝟙 _
  /-- The other composite is the identity. -/
  inv_hom_id : inv.index ≫ hom.index = 𝟙 _

variable {σ τ : BoundaryStage n m} (e : Hom σ τ) (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})

namespace Hom

/-- The squares of facets commute on the bases of the levels. -/
theorem levelBase_comm (i : σ.Facet) (v : MultiSimplex (m + 1)) :
    (levelBase n).map ((σ.facet i).app v) ≫ (levelBase n).map (e.index.app v) =
      (levelBase n).map ((e.facetIndex i).app v) ≫
        (levelBase n).map ((τ.facet (e.onFacet i)).app v) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← NatTrans.comp_app, ← NatTrans.comp_app, e.comm]

/-- The map of the boundaries. -/
noncomputable def onBoundary (v : MultiSimplex (m + 1)) :
    (σ.boundary v : SSet.{0}) ⟶ (τ.boundary v : SSet.{0}) :=
  SSet.Subcomplex.lift ((σ.boundary v).ι ≫ (levelBase n).map (e.index.app v)) (by
    rintro k _ ⟨⟨_, i, y, rfl⟩, rfl⟩
    exact ⟨e.onFacet i, ((levelBase n).map ((e.facetIndex i).app v)).app k y,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (e.levelBase_comm i v) k) y).symm⟩)

/-- The map of a facet commutes with the inclusions into the boundaries. -/
theorem facetMap_comp (i : σ.Facet) (v : MultiSimplex (m + 1)) :
    σ.facetMap i v ≫ e.onBoundary v =
      (levelBase n).map ((e.facetIndex i).app v) ≫ τ.facetMap (e.onFacet i) v := by
  refine (cancel_mono (τ.boundary v).ι).1 ?_
  exact e.levelBase_comm i v

variable {F} in
theorem isBoundaryLevel_pullback {v : MultiSimplex (m + 1)}
    {s : NerveSection (τ.boundaryProjection v) F} (hs : τ.IsBoundaryLevel F s) :
    σ.IsBoundaryLevel F (v := v) (s.pullback (e.onBoundary v)) := fun i => by
  refine Eq.mp (congrArg IsStablyCompositeLevel ?_)
    ((hs (e.onFacet i)).pullback ((MultiSimplex.firstIndices n).map ((e.facetIndex i).app v))
      (((e.facetIndex i).app v) (Fin.last n)))
  exact NerveSection.ext (funext fun k => funext fun x => eq_of_heq (NerveSection.app_congr_heq s
    (ConcreteCategory.congr_hom (NatTrans.congr_app (e.facetMap_comp i v) k) x).symm))

/-- Levels pulled back along a map of stages. -/
noncomputable def onTotal : τ.total F ⟶ σ.total F :=
  Functor.whiskerRight (NatTrans.op e.index) (levelsSpace F)

/-- Families on boundaries pulled back along a map of stages. -/
noncomputable def onBoundarySpace : τ.boundarySpace F ⟶ σ.boundarySpace F where
  app v := NerveSection.familyMap (F := F) (p := τ.boundaryProjection v.unop)
    (e.onBoundary v.unop) (P := τ.IsBoundaryLevel F) (P' := σ.IsBoundaryLevel F)
    fun _ hs => e.isBoundaryLevel_pullback hs
  naturality v w g := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
    refine NerveSection.ext (funext fun k => funext fun x => eq_of_heq
      (NerveSection.app_congr_heq t.1 (Prod.ext (Subtype.ext ?_) rfl)))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (((levelBase n).map_comp _ _).symm.trans
      ((congrArg (levelBase n).map (e.index.naturality g.unop).symm).trans
        ((levelBase n).map_comp _ _))) k) x.1.1

/-- Pulling back commutes with restriction to the boundaries. -/
theorem onTotal_restriction :
    e.onTotal F ≫ σ.restriction F = τ.restriction F ≫ e.onBoundarySpace F :=
  NatTrans.ext (funext fun _ => rfl)

end Hom

variable {F}

/-- Inverse maps of stages give inverse maps of boundaries. -/
theorem Hom.onBoundary_comp {e : Hom σ τ} {e' : Hom τ σ} (h : e.index ≫ e'.index = 𝟙 _)
    (v : MultiSimplex (m + 1)) : e.onBoundary v ≫ e'.onBoundary v = 𝟙 _ := by
  refine (cancel_mono (σ.boundary v).ι).1 ?_
  show ((σ.boundary v).ι ≫ (levelBase n).map (e.index.app v)) ≫
    (levelBase n).map (e'.index.app v) = 𝟙 _ ≫ (σ.boundary v).ι
  rw [Category.assoc, ← Functor.map_comp, ← NatTrans.comp_app, h, NatTrans.id_app,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- Pulling back along inverse maps of stages changes no family on a boundary. -/
theorem Hom.onBoundarySpace_comp {e : Hom σ τ} {e' : Hom τ σ}
    (h : e.index ≫ e'.index = 𝟙 _) :
    e'.onBoundarySpace F ≫ e.onBoundarySpace F = 𝟙 _ := by
  refine NatTrans.ext (funext fun v => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_)
  refine NerveSection.ext (funext fun k => funext fun x => eq_of_heq
    (NerveSection.app_congr_heq t.1 (Prod.ext ?_ rfl)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.onBoundary_comp h v.unop) k) x.1

/-- Pulling back along inverse maps of stages changes no level. -/
theorem Hom.onTotal_comp {e : Hom σ τ} {e' : Hom τ σ} (h : e.index ≫ e'.index = 𝟙 _) :
    e'.onTotal F ≫ e.onTotal F = 𝟙 _ :=
  (Functor.whiskerRight_comp (F := levelsSpace F) _ _).symm.trans
    ((congrArg (fun a => Functor.whiskerRight (NatTrans.op a) (levelsSpace F)) h).trans
      (Functor.whiskerRight_id' (levelsSpace F)))

/-- Isomorphic stages have isomorphic restrictions. -/
theorem Iso.nonempty_arrowIso (e : Iso σ τ) (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) :
    Nonempty (Arrow.mk (σ.restriction F) ≅ Arrow.mk (τ.restriction F)) :=
  ⟨Arrow.isoMk ⟨e.inv.onTotal F, e.hom.onTotal F, Hom.onTotal_comp e.hom_inv_id,
      Hom.onTotal_comp e.inv_hom_id⟩
    ⟨e.inv.onBoundarySpace F, e.hom.onBoundarySpace F, Hom.onBoundarySpace_comp e.hom_inv_id,
      Hom.onBoundarySpace_comp e.inv_hom_id⟩
    (e.inv.onTotal_restriction F)⟩

end HigherCat.Bridge.BoundaryStage
