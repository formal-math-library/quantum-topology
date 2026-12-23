import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.DerivedGeometry.DGCategory
import Canon.InfinityCat.CatInfty
import Canon.InfinityCat.ModuleTensorProduct
import Canon.InfinityCat.SimplicialSubcategory
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.ModuleFunctorComposition

/-!
# The infinity-category of DG categories

A DG category is a stable infinity-category with all small colimits on which the complexes act,
preserving small colimits in each variable.  DG categories and the linear functors between them
that preserve small colimits form an infinity-category: the coherent nerve of the simplicial
category in which the maps from `C` to `D` are the core of the infinity-category of such functors.

## Main definitions

* `DerivedGeometry.CocompleteDGCategory k`: the DG categories.
* `DerivedGeometry.DGCatCont k`: the infinity-category of DG categories.
* `DerivedGeometry.DGCatCont.underlying k`: the functor that forgets the action of the complexes.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- A *DG category* over `k`: a module over the symmetric monoidal infinity-category `Vect` of
complexes whose underlying infinity-category, the fibre over the set without further points, is
stable and has all small colimits, and on which `Vect` acts by a functor that preserves small
colimits in each variable.  Those whose underlying infinity-category is presentable, as a note of
the source asks, are the DG categories in presentable infinity-categories
(`DerivedGeometry.CocompleteDGCategory.isDGCategory_iff`); the sheaves on a disjoint union of as
many points as the universe has sets are a DG category that is not presentable.

See more: gaitsgory-rozenblyum-vol1 p.126 ; gaitsgory-rozenblyum-vol1 p.53
Convention: cocomplete means that all small colimits exist, small meaning of the universe of `k`; presentability, which a note on the source's p. 88 adds, is not asked (`IsDGCategory` asks it), so that the sheaves on every prestack are included; a module over `Vect` is one over a commutative algebra. -/
structure CocompleteDGCategory where
  /-- The total space of the module. -/
  total : SSet.{u + 1}
  /-- The map to the finite sets with a marked point. -/
  toBase : total ⟶ NMarked.{u + 1} Unit
  /-- The family of complexes in a family of the module. -/
  toVect : total ⟶ (Vect k : SSet.{u + 1})
  /-- It is a module over `Vect`. -/
  isCommutativeModule : IsCommutativeModule (vectProj k) toBase toVect
  /-- The underlying infinity-category is stable. -/
  isStableCategory : SSet.IsStableCategory (fibre toBase (NMarked.pt 0) : SSet.{u + 1})
  /-- The underlying infinity-category has all small colimits. -/
  hasSmallColimits : HasSmallColimits.{u} (fibre toBase (NMarked.pt 0) : SSet.{u + 1})
  /-- The action, a functor of a complex and an object that is determined up to equivalence,
  preserves small colimits in each variable. -/
  preservesColimits : ∀ T, IsActionFunctor (associativeMonoidal (vectProj k))
    (commutativeModuleRestrictionToMonoidal (vectProj k) toBase toVect
      isCommutativeModule.comp_eq) T → PreservesColimitsInEachVariable.{u} T

namespace CocompleteDGCategory

variable {k}

/-- The total space over the finite sets with a marked point and over `Vect`. -/
noncomputable abbrev toOver (C : CocompleteDGCategory k) :
    Over (NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1})) :=
  Over.mk (lift C.toBase C.toVect)

/-- The underlying infinity-category, an object of the simplicial category of
infinity-categories. -/
noncomputable abbrev underlying (C : CocompleteDGCategory k) : CatObj.{u + 1} :=
  (⟨(fibre C.toBase (NMarked.pt 0) : SSet.{u + 1}), C.isStableCategory.quasicategory⟩ :
    SSet.QCat.{u + 1})

variable (C D E : CocompleteDGCategory k)

/-- The space of maps of DG categories: the core of the infinity-category of linear functors that
preserve small colimits. -/
noncomputable def mappingSpace : (sHom C.toOver D.toOver).Subcomplex :=
  core (sHom C.toOver D.toOver) ⊓ InfinityCat.fullSubcomplex (sHom C.toOver D.toOver)
    {v | IsCocontinuousModuleFunctor.{u} C.toBase C.toVect D.toBase D.toVect
      ((homEquiv' C.toOver D.toOver).symm v).left}

variable {C D E}

/-- A map of total spaces is a vertex of the space of maps exactly if it is a linear functor that
preserves small colimits. -/
theorem homEquiv'_mem_mappingSpace_iff (F : C.toOver ⟶ D.toOver) :
    homEquiv' C.toOver D.toOver F ∈ (mappingSpace C D).obj (op ⦋0⦌) ↔
      IsCocontinuousModuleFunctor.{u} C.toBase C.toVect D.toBase D.toVect F.left := by
  refine ⟨fun h => ?_, fun h => ⟨fun e => ?_, fun v => ?_⟩⟩
  · have h' := h.2 (𝟙 _)
    simpa using h'
  · have he : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
    subst he
    have h' {X : SSet.{u + 1}} (x : X _⦋0⦌) :
        IsInvertibleEdge (Edge.mk' (X.map (SimplexCategory.σ 0).op x)) :=
      isInvertibleEdge_of_edge_eq (f := Edge.id x) rfl (isInvertibleEdge_id x)
    exact h' _
  · have hv : v = 𝟙 _ := Subsingleton.elim _ _
    subst hv
    simpa using h

/-- The spaces of maps are closed under composition. -/
theorem comp_mem_mappingSpace {d : SimplexCategoryᵒᵖ}
    {a : (sHom C.toOver D.toOver).obj d} {b : (sHom D.toOver E.toOver).obj d}
    (ha : a ∈ (mappingSpace C D).obj d) (hb : b ∈ (mappingSpace D E).obj d) :
    (sHomComp C.toOver D.toOver E.toOver).app d (a, b) ∈ (mappingSpace C E).obj d := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
      (e := Edge.mk' (X := (sHom C.toOver D.toOver ⊗ sHom D.toOver E.toOver : SSet.{u + 1}))
        ((sHom C.toOver D.toOver).map e.op a, (sHom D.toOver E.toOver).map e.op b))
      (isInvertibleEdge_of_edge_eq rfl (ha.1 e))
      (isInvertibleEdge_of_edge_eq rfl (hb.1 e))).map (sHomComp C.toOver D.toOver E.toOver))
    exact (NatTrans.naturality_apply (sHomComp C.toOver D.toOver E.toOver) e.op
      (show (sHom C.toOver D.toOver ⊗ sHom D.toOver E.toOver : SSet.{u + 1}).obj d from (a, b)))
  · change IsCocontinuousModuleFunctor.{u} C.toBase C.toVect E.toBase E.toVect
      ((homEquiv' C.toOver E.toOver).symm _).left
    have h := NatTrans.naturality_apply (sHomComp C.toOver D.toOver E.toOver) v.op
      (show (sHom C.toOver D.toOver ⊗ sHom D.toOver E.toOver : SSet.{u + 1}).obj d from (a, b))
    have hF : IsCocontinuousModuleFunctor.{u} C.toBase C.toVect E.toBase E.toVect
        ((homEquiv' C.toOver D.toOver).symm ((sHom C.toOver D.toOver).map v.op a) ≫
          (homEquiv' D.toOver E.toOver).symm ((sHom D.toOver E.toOver).map v.op b)).left :=
      (ha.2 v).comp (hb.2 v)
    rw [← (homEquiv' C.toOver E.toOver).symm_apply_apply
      ((homEquiv' _ _).symm _ ≫ (homEquiv' _ _).symm _), CoherentNerve.homEquiv'_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hF
    exact h ▸ hF

variable (k) in
/-- The simplicial category of DG categories, cut out of the simplicial sets over the finite sets
with a marked point and over `Vect`. -/
noncomputable def subcategory :
    SimplicialSubcategory (Over (NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1})))
      (CocompleteDGCategory k) where
  obj := toOver
  hom := mappingSpace
  id_mem C := (homEquiv'_mem_mappingSpace_iff _).2 (by
    refine ⟨Category.id_comp _, Category.id_comp _, fun e he => he, ?_⟩
    have h : fibreMap (𝟙 C.total) (Category.id_comp C.toBase) (NMarked.pt 0) = 𝟙 _ := by
      rw [← cancel_mono (fibre C.toBase (NMarked.pt 0)).ι]
      simp [fibreMap]
    exact (congrArg SSet.PreservesSmallColimits.{u} h).mpr
      (PresentableObj.preservesSmallColimits_id _))
  comp_mem := comp_mem_mappingSpace

/-- Simplices of maps of total spaces act on the underlying infinity-categories. -/
noncomputable def underlyingMaps (C D : CocompleteDGCategory k) :
    sHom C.toOver D.toOver ⟶ sHom C.underlying.carrier D.underlying.carrier where
  app n := ↾fun σ =>
    { app := fun m f => ↾fun (x : C.underlying.carrier.obj m) => ⟨σ.1.app m f x.1, by
        have h := congrArg Prod.fst (ConcreteCategory.congr_hom (σ.2 m f) x.1)
        have h' : D.toBase.app m (σ.1.app m f x.1) = C.toBase.app m x.1 := h
        exact (congrArg (· ∈ (Subcomplex.ofSimplex (NMarked.pt.{u + 1} (ι := Unit) 0)).obj m)
          h').mpr x.2⟩
      naturality := fun {m m'} g f => by
        ext x
        have h := ConcreteCategory.congr_hom (σ.1.naturality g f) (show C.total.obj m from x.1)
        exact Subtype.ext h }
  naturality _ _ _ := rfl

end CocompleteDGCategory

namespace DGCatCont

variable {k}

/-- The simplicial functor that sends a DG category to its underlying infinity-category. -/
noncomputable def underlyingFunctor :
    EnrichedFunctor SSet.{u + 1} (CocompleteDGCategory.subcategory k).Obj CatObj.{u + 1} where
  obj C := CocompleteDGCategory.underlying C
  map C D := Subcomplex.lift ((CocompleteDGCategory.mappingSpace C D).ι ≫
      CocompleteDGCategory.underlyingMaps C D) (by
    rintro d _ ⟨a, rfl⟩ e
    exact isInvertibleEdge_of_edge_eq
      (NatTrans.naturality_apply (CocompleteDGCategory.underlyingMaps C D) e.op a.1)
      ((a.2.1 e).map (CocompleteDGCategory.underlyingMaps C D)))
  map_id C := by
    ext n x
    rfl
  map_comp C D E := by
    ext n x
    rfl

variable (k) in
/-- DG categories over infinity-categories: every DG category has an underlying infinity-category,
and every linear functor an underlying functor. -/
noncomputable def overCatInfty : Over CatInfty.{u + 1} :=
  Over.mk (CoherentNerve.mapOfEnriched (underlyingFunctor (k := k)))

end DGCatCont

/-- The infinity-category `DGCat_cont` of DG categories: its objects are the stable
infinity-categories with all small colimits on which `Vect` acts, preserving small colimits in
each variable, and its maps are the linear functors that preserve small colimits.

See more: gaitsgory-rozenblyum-vol1 p.126 ; gaitsgory-rozenblyum-vol1 p.53
Convention: given as the coherent nerve of the simplicial category whose mapping spaces are the cores of the infinity-categories of such functors (the source's p. 127); cocomplete means that all small colimits exist; those that are presentable too (a note on the source's p. 88) form a full subcategory. -/
noncomputable def DGCatCont : SSet.{u + 2} :=
  (DGCatCont.overCatInfty k).left

/-- The functor from DG categories to infinity-categories that forgets the action of `Vect`.

See more: gaitsgory-rozenblyum-vol1 p.183 -/
noncomputable def DGCatCont.underlying : DGCatCont k ⟶ CatInfty.{u + 1} :=
  (DGCatCont.overCatInfty k).hom

end DerivedGeometry
