import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.CubeStage
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.LeadingBase

/-!
# The boundary beside a leading block

For a leading block `a` with maps into it, the boundary of the stage it gives is the product of the
base of the levels at the other block and the union of the chains of maps through those maps.

## Main definitions

* `HigherCat.Bridge.leadingUnion`, `HigherCat.Bridge.leadingUnionFacet`
* `HigherCat.Bridge.leadingBoundaryMap`

## Main results

* `HigherCat.Bridge.leadingBaseMap_facet`
* `HigherCat.Bridge.bijective_leadingBoundaryMap`
* `HigherCat.Bridge.leadingBoundaryMap_natural`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open Canon (MultiSimplex)
open Canon.SymmetricMonoidalQuasicategory (leadingShape)
open HigherCat.Bridge.BoundaryStage (eqToHom_app_apply)

namespace Canon.MultiSimplex

variable {r k : ℕ} (a : MultiSimplex r) (v : MultiSimplex k)

/-- Maps of the leading block commute with joining chains. -/
theorem leadingChains_whiskerLeft {a' : MultiSimplex r} (g : a' ⟶ a) :
    nerve (Over v)ᵒᵖ ◁ nerveMap (Over.map g).op ≫ leadingChains a v =
      leadingChains a' v ≫ nerveMap (Over.map ((joinIndex r k).map
        (CategoryTheory.Prod.mkHom g (𝟙 v) : (a', v) ⟶ (a, v)))).op := by
  have key : (𝟭 (Over v)).prod (Over.map g) ⋙ leadingOver a v = leadingOver a' v ⋙
      Over.map ((joinIndex r k).map (CategoryTheory.Prod.mkHom g (𝟙 v) : (a', v) ⟶ (a, v))) := by
    have hobj : ∀ z, ((𝟭 (Over v)).prod (Over.map g) ⋙ leadingOver a v).obj z =
        (leadingOver a' v ⋙ Over.map ((joinIndex r k).map
          (CategoryTheory.Prod.mkHom g (𝟙 v) : (a', v) ⟶ (a, v)))).obj z := fun z ↦ by
      refine congrArg Over.mk (hom_ext_blocks ?_ ?_)
      · simp [joinOver, outerProj_map_joinIndex, eqToHom_map, joinSplitIso_hom_app]
      · simp [joinOver, innerProj_map_joinIndex, eqToHom_map, joinSplitIso_hom_app]
    refine CategoryTheory.Functor.hext hobj fun x y f ↦ over_hom_heq _ _ (hobj x) (hobj y) ?_
    simp [joinOver]
    exact (Category.id_comp _).symm
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact congrArg (fun Φ : Over v × Over a' ⥤ Over ((joinIndex r k).obj (a, v)) ↦
    ((Functor.prod' z.1 z.2 ⋙ (prodOpEquiv (Over v)).inverse ⋙ Φ.op :) :
      ComposableArrows (Over ((joinIndex r k).obj (a, v)))ᵒᵖ m.unop.len)) key

end Canon.MultiSimplex

namespace HigherCat.Bridge

variable {r m : ℕ} (a : MultiSimplex r) {ι : Type} (c : ι → MultiSimplex r) (f : ∀ i, c i ⟶ a)

/-- The chains of maps through a map, among all. -/
noncomputable abbrev leadingChainsMap {b : MultiSimplex r} (g : b ⟶ a) :
    nerve (Over b)ᵒᵖ ⟶ nerve (Over a)ᵒᵖ :=
  nerveMap (Over.map g).op

/-- The union of the chains of maps through the facets. -/
noncomputable def leadingUnion : (nerve (Over a)ᵒᵖ).Subcomplex where
  obj k := {x | ∃ i, ∃ y : (nerve (Over (c i))ᵒᵖ).obj k, (leadingChainsMap a (f i)).app k y = x}
  map g := by
    rintro _ ⟨i, y, rfl⟩
    exact ⟨i, (nerve _).map g y, NatTrans.naturality_apply (leadingChainsMap a (f i)) g y⟩

/-- A facet inside the union. -/
noncomputable def leadingUnionFacet (i : ι) :
    nerve (Over (c i))ᵒᵖ ⟶ (leadingUnion a c f : SSet.{0}) :=
  SSet.Subcomplex.lift (leadingChainsMap a (f i)) (by
    rintro k _ ⟨y, rfl⟩
    exact ⟨i, y, rfl⟩)

/-- Every chain of the union lies in a facet. -/
theorem exists_leadingUnionFacet_eq {k : SimplexCategoryᵒᵖ}
    (x : (leadingUnion a c f : SSet.{0}).obj k) :
    ∃ i y, (leadingUnionFacet a c f i).app k y = x := by
  obtain ⟨i, y, hy⟩ := x.2
  exact ⟨i, y, Subtype.ext hy⟩

variable {a c f} (v : MultiSimplex (m + 1))

/-- The pairs of bases commute with the inclusion of a facet. -/
theorem leadingBaseMap_facet (i : ι) {k : SimplexCategoryᵒᵖ}
    (z : ((levelBase m).obj v ⊗ nerve (Over (c i))ᵒᵖ).obj k) :
    ((levelBase (r + m)).map (((joinStage m a c f).facet i).app v)).app k
        ((leadingBaseMap (c i) v).app k z) =
      (leadingBaseMap a v).app k ((z.1, (leadingChainsMap a (f i)).app k z.2) :
        ((levelBase m).obj v ⊗ nerve (Over a)ᵒᵖ).obj k) := by
  refine Prod.ext ?_ ?_
  · have h : (eqToHom (leadingIndex_firstIndices (c i) m)).app v ≫
        (MultiSimplex.firstIndices (r + m)).map (((joinStage m a c f).facet i).app v) =
          (MultiSimplex.joinIndex r m).map
              (CategoryTheory.Prod.mkHom (f i) (𝟙 ((MultiSimplex.firstIndices m).obj v)) :
                (c i, (MultiSimplex.firstIndices m).obj v) ⟶
                  (a, (MultiSimplex.firstIndices m).obj v)) ≫
            (eqToHom (leadingIndex_firstIndices a m)).app v := by
      refine funext fun j => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x =>
        Fin.ext ?_))
      refine Eq.trans ?_ (eqToHom_app_apply _ v j _).symm
      induction j using Fin.addCases with
      | left l =>
        refine (MultiSimplex.joinIndex_map_left (f i) (𝟙 v) l _).trans (Eq.trans ?_
          (MultiSimplex.joinIndex_map_left (f i) (𝟙 _) l x).symm)
        exact congrArg (fun y => ((f i l).toOrderHom y : ℕ))
          (Fin.ext (eqToHom_app_apply _ v _ x))
      | right l =>
        refine (MultiSimplex.joinIndex_map_right (f i) (𝟙 v) l.castSucc _).trans (Eq.trans ?_
          (MultiSimplex.joinIndex_map_right (f i) (𝟙 _) l x).symm)
        exact eqToHom_app_apply _ v _ x
    have h' := congrArg (fun Φ => (nerveMap (Functor.op Φ)).app k
      ((MultiSimplex.leadingChains (c i) _).app k ((z.1.1, z.2) :
        (nerve (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ ⊗ nerve (Over (c i))ᵒᵖ).obj k)))
      ((Over.mapComp_eq _ _).symm.trans ((congrArg Over.map h).trans (Over.mapComp_eq _ _)))
    refine Eq.trans h' ?_
    exact congrArg (fun t => (nerveMap (Over.map ((eqToHom (leadingIndex_firstIndices a m)).app v)
      ).op).app k (t.app k ((z.1.1, z.2) :
        (nerve (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ ⊗ nerve (Over (c i))ᵒᵖ).obj k)))
      (MultiSimplex.leadingChains_whiskerLeft a _ (f i)).symm
  · have h : (eqToHom (leadingIndex_last (c i) m)).app v ≫
        ((joinStage m a c f).facet i).app v (Fin.last (r + m)) =
          (eqToHom (leadingIndex_last a m)).app v := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
      refine (MultiSimplex.joinIndex_map_right (f i) (𝟙 v) (Fin.last m) _).trans ?_
      have key : ∀ {G H : MultiSimplex (m + 1) ⥤ SimplexCategory} (e : G = H)
          (y : Fin ((G.obj v).len + 1)),
          (((eqToHom e).app v).toOrderHom y : ℕ) = y := by
        rintro G H rfl y
        rfl
      exact (key _ x).trans (key _ x).symm
    exact congrArg (fun t => (SSet.stdSimplex.map t).app k z.1.2) h

variable (a c f)

/-- The product of the base of the levels at `v` and the union, as the boundary at `v`. -/
noncomputable def leadingBoundaryMap :
    (levelBase m).obj v ⊗ (leadingUnion a c f : SSet.{0}) ⟶
      ((joinStage m a c f).boundary v : SSet.{0}) :=
  SSet.Subcomplex.lift ((levelBase m).obj v ◁ (leadingUnion a c f).ι ≫ leadingBaseMap a v) (by
    rintro k _ ⟨⟨b, x⟩, rfl⟩
    obtain ⟨i, y, hy⟩ := x.2
    exact ⟨i, (leadingBaseMap (c i) v).app k
      ((b, y) : ((levelBase m).obj v ⊗ nerve (Over (c i))ᵒᵖ).obj k),
        (leadingBaseMap_facet v i _).trans (congrArg (fun t => (leadingBaseMap a v).app k
          ((b, t) : ((levelBase m).obj v ⊗ nerve (Over a)ᵒᵖ).obj k)) hy)⟩)

/-- The pairs cover the boundary bijectively. -/
theorem bijective_leadingBoundaryMap (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((leadingBoundaryMap a c f v).app k) := by
  constructor
  · rintro ⟨b, x⟩ ⟨b', x'⟩ h
    have e := (bijective_leadingBaseMap a v k).1 (congrArg Subtype.val h :)
    exact Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  · rintro ⟨_, i, y, rfl⟩
    obtain ⟨z, rfl⟩ := (bijective_leadingBaseMap (c i) v k).2 y
    exact ⟨(z.1, (leadingUnionFacet a c f i).app k z.2),
      Subtype.ext (leadingBaseMap_facet v i z).symm⟩

/-- The pairs are natural in the other block. -/
theorem leadingBoundaryMap_natural {v' : MultiSimplex (m + 1)} (g : v' ⟶ v) :
    (levelBase m).map g ▷ _ ≫ leadingBoundaryMap a c f v =
      leadingBoundaryMap a c f v' ≫ (joinStage m a c f).boundaryMap g := by
  refine (cancel_mono ((joinStage m a c f).boundary v).ι).1 ?_
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact congrArg (fun t => t.app k ((z.1, z.2.1) :
    ((levelBase m).obj v' ⊗ nerve (Over a)ᵒᵖ).obj k)) (leadingBaseMap_natural a v g)

end HigherCat.Bridge
