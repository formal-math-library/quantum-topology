import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.FibreStep
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.LevelInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyCover

/-!
# Levels of composite algebras and their boundaries

A boundary stage in `m` remaining directions is a way of putting their multi-simplices among those
of all `n` directions, with some natural maps into it, its facets.  It has the uple space of
families of composite levels, the uple space of families on the union of the images of the facets
which are composite levels on each, and the restriction between them, a levelwise Kan fibration.

## Main definitions

* `HigherCat.Bridge.levelsSpace`
* `HigherCat.Bridge.BoundaryStage`, with `total`, `boundarySpace` and `restriction`

## Main results

* `HigherCat.Bridge.BoundaryStage.fibration_restriction`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon (MultiSimplex NerveSection levelProjection levelBaseMap IsStablyCompositeLevel)

namespace HigherCat.Bridge

variable {n m : ℕ}

/-- The maps into the first indices times the simplex of the last, functorially. -/
noncomputable def levelBase (n : ℕ) : MultiSimplex (n + 1) ⥤ SSet.{0} where
  obj v := nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ ⊗
    SSet.stdSimplex.obj (v (Fin.last n))
  map g := levelBaseMap ((MultiSimplex.firstIndices n).map g) (g (Fin.last n))
  map_id v := by
    refine SSet.hom_ext fun k => ?_
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext ?_ ?_
    · show (x.1 ⋙ (Over.map (𝟙 _)).op) = x.1
      rw [Over.mapId_eq]
      rfl
    · exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x.2))
  map_comp g g' := by
    refine SSet.hom_ext fun k => ?_
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext ?_ ?_
    · show (x.1 ⋙ (Over.map ((MultiSimplex.firstIndices n).map g ≫
        (MultiSimplex.firstIndices n).map g')).op) = _
      rw [Over.mapComp_eq]
      rfl
    · exact SSet.stdSimplex.objEquiv.injective
        (Category.assoc (SSet.stdSimplex.objEquiv x.2) (g _) (g' _)).symm

/-- The projection of the base of the levels to the multi-simplices. -/
noncomputable abbrev baseProjection (v : MultiSimplex (n + 1)) :
    (levelBase n).obj v ⟶ nerve (MultiSimplex n)ᵒᵖ :=
  levelProjection ((MultiSimplex.firstIndices n).obj v) (v (Fin.last n))

/-- The uple space of families of composite levels. -/
noncomputable def levelsSpace (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) : NUpleSimplicialSpace.{u} (n + 1) where
  obj v := NerveSection.familySpace (baseProjection v.unop) F IsStablyCompositeLevel
  map g := Canon.levelRestrict F ((MultiSimplex.firstIndices n).map g.unop) (g.unop (Fin.last n))
  map_id v := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
    exact NerveSection.ext (funext fun k => funext fun x => eq_of_heq (NerveSection.app_congr_heq
      t.1 (Prod.ext (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((levelBase n).map_id v.unop) k) x.1 :) rfl)))
  map_comp g g' := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
    exact NerveSection.ext (funext fun k => funext fun x => eq_of_heq (NerveSection.app_congr_heq
      t.1 (Prod.ext (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((levelBase n).map_comp g'.unop g.unop) k) x.1 :) rfl)))

/-- Multi-simplices in `m` remaining directions put among those in `n` directions, with the facets
of their boundary; parallel maps are separated in each remaining direction. -/
structure BoundaryStage (n m : ℕ) where
  /-- The multi-simplices of all the directions. -/
  index : MultiSimplex (m + 1) ⥤ MultiSimplex (n + 1)
  /-- The facets. -/
  Facet : Type
  /-- The multi-simplices of a facet. -/
  facetIndex : Facet → MultiSimplex (m + 1) ⥤ MultiSimplex (n + 1)
  /-- The inclusion of a facet. -/
  facet : ∀ i, facetIndex i ⟶ index
  /-- Maps with the same composite with a map into the first indices agree somewhere. -/
  separates : ∀ {w : MultiSimplex n} {v v' : MultiSimplex (m + 1)}
    (a : w ⟶ (MultiSimplex.firstIndices n).obj (index.obj v)) (f f' : v ⟶ v'),
    a ≫ (MultiSimplex.firstIndices n).map (index.map f) =
      a ≫ (MultiSimplex.firstIndices n).map (index.map f') →
    ∀ i : Fin m, ∃ x, (f i.castSucc).toOrderHom x = (f' i.castSucc).toOrderHom x

namespace BoundaryStage

variable (σ : BoundaryStage n m) (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})

/-- The union of the images of the facets. -/
noncomputable def boundary (v : MultiSimplex (m + 1)) :
    ((levelBase n).obj (σ.index.obj v)).Subcomplex where
  obj k := {x | ∃ i, ∃ y : ((levelBase n).obj ((σ.facetIndex i).obj v)).obj k,
    ((levelBase n).map ((σ.facet i).app v)).app k y = x}
  map g := by
    rintro _ ⟨i, y, rfl⟩
    exact ⟨i, ((levelBase n).obj _).map g y,
      NatTrans.naturality_apply ((levelBase n).map ((σ.facet i).app v)) g y⟩

/-- A facet inside the boundary. -/
noncomputable def facetMap (i : σ.Facet) (v : MultiSimplex (m + 1)) :
    (levelBase n).obj ((σ.facetIndex i).obj v) ⟶ (σ.boundary v : SSet.{0}) :=
  SSet.Subcomplex.lift ((levelBase n).map ((σ.facet i).app v)) (by
    rintro k _ ⟨y, rfl⟩
    exact ⟨i, y, rfl⟩)

/-- Maps of multi-simplices carry the boundary into the boundary. -/
theorem app_mem_boundary {v v' : MultiSimplex (m + 1)} (g : v' ⟶ v) {k : SimplexCategoryᵒᵖ}
    {x : ((levelBase n).obj (σ.index.obj v')).obj k} (hx : x ∈ (σ.boundary v').obj k) :
    ((levelBase n).map (σ.index.map g)).app k x ∈ (σ.boundary v).obj k := by
  obtain ⟨i, y, rfl⟩ := hx
  refine ⟨i, ((levelBase n).map ((σ.facetIndex i).map g)).app k y, ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (((levelBase n).map_comp _ _).symm.trans ((congrArg (levelBase n).map
      ((σ.facet i).naturality g)).trans ((levelBase n).map_comp _ _))) k) y)

/-- Maps of multi-simplices on the boundaries. -/
noncomputable def boundaryMap {v v' : MultiSimplex (m + 1)} (g : v' ⟶ v) :
    (σ.boundary v' : SSet.{0}) ⟶ (σ.boundary v : SSet.{0}) :=
  SSet.Subcomplex.lift ((σ.boundary v').ι ≫ (levelBase n).map (σ.index.map g)) (by
    rintro k _ ⟨x, rfl⟩
    exact σ.app_mem_boundary g x.2)

/-- The projection of the boundary. -/
noncomputable abbrev boundaryProjection (v : MultiSimplex (m + 1)) :
    (σ.boundary v : SSet.{0}) ⟶ nerve (MultiSimplex n)ᵒᵖ :=
  (σ.boundary v).ι ≫ baseProjection (σ.index.obj v)

/-- A section on the boundary which is a composite level on every facet. -/
def IsBoundaryLevel {v : MultiSimplex (m + 1)}
    (s : NerveSection (σ.boundaryProjection v) F) : Prop :=
  ∀ i, IsStablyCompositeLevel (F := F)
    (k := (MultiSimplex.firstIndices n).obj ((σ.facetIndex i).obj v))
    (b := (σ.facetIndex i).obj v (Fin.last n)) (s.pullback (σ.facetMap i v))

variable {F} in
theorem IsBoundaryLevel.pullback {v v' : MultiSimplex (m + 1)} (g : v' ⟶ v)
    {s : NerveSection (σ.boundaryProjection v) F} (hs : σ.IsBoundaryLevel F s) :
    σ.IsBoundaryLevel F (v := v') (s.pullback (σ.boundaryMap g)) := fun i => by
  have h := (hs i).pullback ((MultiSimplex.firstIndices n).map ((σ.facetIndex i).map g))
    (((σ.facetIndex i).map g) (Fin.last n))
  have e : σ.facetMap i v' ≫ σ.boundaryMap g =
      (levelBase n).map ((σ.facetIndex i).map g) ≫ σ.facetMap i v := by
    refine (cancel_mono (σ.boundary v).ι).1 ?_
    show (levelBase n).map ((σ.facet i).app v') ≫ (levelBase n).map (σ.index.map g) =
      (levelBase n).map ((σ.facetIndex i).map g) ≫ (levelBase n).map ((σ.facet i).app v)
    rw [← Functor.map_comp, ← Functor.map_comp, (σ.facet i).naturality]
  refine Eq.mp (congrArg IsStablyCompositeLevel ?_) h
  exact NerveSection.ext (funext fun k => funext fun x => eq_of_heq (NerveSection.app_congr_heq s
    (ConcreteCategory.congr_hom (NatTrans.congr_app e k) x).symm))

/-- The uple space of families on the boundaries. -/
noncomputable def boundarySpace : NUpleSimplicialSpace.{u} (m + 1) where
  obj v := NerveSection.familySpace (σ.boundaryProjection v.unop) F (σ.IsBoundaryLevel F)
  map g := NerveSection.familyMap (F := F) (p := σ.boundaryProjection _) (σ.boundaryMap g.unop)
    (P := σ.IsBoundaryLevel F) (P' := σ.IsBoundaryLevel F)
    fun _ hs => IsBoundaryLevel.pullback σ g.unop hs
  map_id v := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
    refine NerveSection.ext (funext fun k => funext fun x => eq_of_heq
      (NerveSection.app_congr_heq t.1 (Prod.ext (Subtype.ext ?_) rfl)))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg (levelBase n).map (σ.index.map_id v.unop)).trans
        ((levelBase n).map_id _)) k) x.1.1
  map_comp {v v' v''} g g' := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
    refine NerveSection.ext (funext fun k => funext fun x => eq_of_heq
      (NerveSection.app_congr_heq t.1 (Prod.ext (Subtype.ext ?_) rfl)))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg (levelBase n).map (σ.index.map_comp g'.unop g.unop)).trans
        ((levelBase n).map_comp _ _)) k) x.1.1

/-- The uple space of families of composite levels of a stage. -/
noncomputable abbrev total : NUpleSimplicialSpace.{u} (m + 1) :=
  σ.index.op ⋙ levelsSpace F

/-- A composite level restricts to the boundary. -/
theorem isBoundaryLevel_pullback {v : MultiSimplex (m + 1)}
    (s : NerveSection (baseProjection (σ.index.obj v)) F) (hs : IsStablyCompositeLevel s) :
    σ.IsBoundaryLevel F (s.pullback (σ.boundary v).ι) := fun i =>
  hs.pullback ((MultiSimplex.firstIndices n).map ((σ.facet i).app v))
    (((σ.facet i).app v) (Fin.last n))

/-- Restriction to the boundary. -/
noncomputable def restriction : σ.total F ⟶ σ.boundarySpace F where
  app v := NerveSection.familyMap (σ.boundary v.unop).ι (P' := σ.IsBoundaryLevel F)
    (σ.isBoundaryLevel_pullback F)
  naturality _ _ _ := rfl

variable {F} (hF : ∀ c, SSet.Quasicategory (F.obj c))

include hF

/-- Restriction to the boundary is a levelwise Kan fibration. -/
theorem fibration_restriction (v : (MultiSimplex (m + 1))ᵒᵖ) :
    Fibration ((σ.restriction F).app v) :=
  have : Mono (σ.boundary v.unop).ι := inferInstance
  @NerveSection.fibration_familyMap _ _ _ _ _ _ IsStablyCompositeLevel hF _ this
    (σ.IsBoundaryLevel F) (σ.isBoundaryLevel_pullback F)
    fun t ht _ => Canon.isStablyCompositeLevel_invariant hF t ht

/-- The levels of a stage are Kan complexes. -/
theorem kanComplex_total (v : (MultiSimplex (m + 1))ᵒᵖ) : SSet.KanComplex ((σ.total F).obj v) :=
  Canon.kanComplex_levelFamilySpace hF _ _

/-- The levels of the boundary are Kan complexes. -/
theorem kanComplex_boundarySpace (v : (MultiSimplex (m + 1))ᵒᵖ) :
    SSet.KanComplex ((σ.boundarySpace F).obj v) :=
  NerveSection.kanComplex_familySpace hF fun t ht a b h i =>
    Canon.isStablyCompositeLevel_invariant hF (t.restrictBase (σ.facetMap i v.unop))
      (fun e ⟨c, hc⟩ => ht ((σ.facetMap i v.unop ▷ (Δ[1] : SSet.{0})).app _ e)
        ⟨(σ.facetMap i v.unop).app _ c, (congrArg ((σ.facetMap i v.unop).app _) hc).trans
          (NatTrans.naturality_apply (σ.facetMap i v.unop) _ c)⟩)
      a b (h i)

end BoundaryStage

end HigherCat.Bridge
