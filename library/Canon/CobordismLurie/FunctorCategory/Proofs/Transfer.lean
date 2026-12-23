import Canon.CobordismLurie.FunctorCategory.Proofs.CellCore
import Canon.CobordismProgram.Powers.Proofs.Constancy

/-!
# The functor category through a fibrant model of the target

For functors `A` and `C` out of Segal's category and an injectively fibrant model `Z` of `C` the
coherent transformations out of the products of `A` with an n-uple simplicial space `X`, constant
on Segal's category, are weakly equivalent to the maps from `X` to the spaces of maps
`homSpaces (pointedForm A) Z`, naturally in `X`. For the walking cells this identifies the
n-uple simplicial space of symmetric monoidal functors with the maps out of the cells, which form
a complete n-fold Segal space.

## Main definitions and results

* `CobordismLurie.FunctorCategory.homU`, `toModel`, `isWeakEquivalence_toModel`.
* `CobordismLurie.FunctorCategory.isWeakEquivalence_postcomp_targetModel`.
* `CobordismLurie.FunctorCategory.isCompleteNFoldSegal_symmMonoidalFun`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismLurie.FunctorCategory

open Canon CobordismLow.Powers CobordismProgram.Powers HigherCat.Bridge
open Canon.GammaSpace (homSpaces mapSpaceHomSpacesIso constantLevels)

variable {n : ℕ} (A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n)
  (Z : GammaSpace.{0} n)

/-- The spaces of maps out of the products of the pointed form of `A` with the represented
multi-simplicial sets into a model `Z`. -/
noncomputable abbrev homU : MultiSimplicialSpace.{0} n := homSpaces (pointedForm A) Z

/-- The product read on the pointed form of the index category is the product. -/
noncomputable def prodDiagramIso (X : MultiSimplicialSpace.{0} n) :
    ofIndex (pointedForm A ⊗ constantLevels X) ≅ prodDiagram A X :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine congrArg (fun u : p ⟶ q => (Functor.uncurry.obj A).map u ⊗ₘ X.map f.2) ?_
    exact Prod.ext (fromCanonGamma_map_toCanonGamma f.1) rfl

/-- The identification of the products is natural in the multi-simplicial space. -/
theorem prodDiagramIso_naturality {X X' : MultiSimplicialSpace.{0} n} (g : X' ⟶ X) :
    (prodDiagramIso A X').inv ≫ Functor.whiskerLeft (indexEquivalence n).functor
        (pointedForm A ◁ Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) g) =
      (Functor.uncurry.obj A ◁ Functor.whiskerLeft (forgetPointed n) g) ≫
        (prodDiagramIso A X).inv :=
  NatTrans.ext (funext fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)

/-- A map into the spaces of maps as a coherent transformation out of the product into the
model. -/
noncomputable def toModel (X : MultiSimplicialSpace.{0} n) :
    mapSpace X (homU A Z) ⟶ HigherCat.coherentNat (prodDiagram A X) (ofIndex Z) :=
  (mapSpaceHomSpacesIso (pointedForm A) Z X).hom ≫
    reindexMap (indexEquivalence n).functor _ Z ≫
      mapSpace.precomp (prodDiagramIso A X).inv (ofIndex Z) ≫ toCoherentNat _ (ofIndex Z)

/-- Into an injectively fibrant model this comparison is a weak equivalence. -/
theorem isWeakEquivalence_toModel (hZ : IsInjectivelyFibrant Z)
    (X : MultiSimplicialSpace.{0} n) : IsWeakEquivalence (toModel A Z X) := by
  have : IsIso (mapSpace.precomp (prodDiagramIso A X).inv (ofIndex Z)) :=
    Iso.isIso_hom (mapSpace.isoOfIso (prodDiagramIso A X) (ofIndex Z))
  exact (IsWeakEquivalence.of_isIso _).comp ((IsWeakEquivalence.of_isIso _).comp
    ((IsWeakEquivalence.of_isIso _).comp
      (isWeakEquivalence_toCoherentNat _ (hZ.comp_equivalence (indexEquivalence n)))))

/-- The comparison is natural in the multi-simplicial space. -/
theorem toModel_naturality {X X' : MultiSimplicialSpace.{0} n} (g : X' ⟶ X) :
    mapSpace.precomp g (homU A Z) ≫ toModel A Z X' =
      toModel A Z X ≫ HigherCat.coherentNat.precomp
        (Functor.uncurry.obj A ◁ Functor.whiskerLeft (forgetPointed n) g) (ofIndex Z) := by
  have h := Canon.GammaSpace.mapSpaceHomSpacesIso_precomp g (pointedForm A) Z
  simp only [toModel, Category.assoc]
  rw [← Category.assoc (mapSpace.precomp g (homU A Z)), h, Category.assoc,
    ← Category.assoc (mapSpace.precomp _ Z), precomp_comp_reindexMap, Category.assoc,
    ← Category.assoc (mapSpace.precomp _ _) (mapSpace.precomp _ _), ← mapSpace.precomp_comp,
    prodDiagramIso_naturality, mapSpace.precomp_comp, Category.assoc,
    toCoherentNat_comp_precomp]

variable {A Z} {C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n}

/-- Composition with a fibrant model of the target is a weak equivalence of coherent
transformations. -/
theorem isWeakEquivalence_postcomp_targetModel (hC : ∀ d, SSet.KanComplex
      ((Functor.uncurry.obj C).obj d)) (hZ : IsInjectivelyFibrant Z)
    {β : Functor.uncurry.obj C ⟶ ofIndex Z} (hβ : ∀ d, HigherCat.IsWeakEquivalence (β.app d))
    (F : Diagram n) : IsWeakEquivalence (HigherCat.coherentNat.postcomp F β) :=
  (isWeakEquivalence_iff _).2 (isWeakEquivalence_postcomp F hβ hC
    (hZ.comp_equivalence (indexEquivalence n)).kanComplex_obj)

variable (A Z) in
/-- The symmetric monoidal functors into a model, as an n-uple simplicial space. -/
abbrev funModel : MultiSimplicialSpace.{0} n :=
  HigherCat.coherentHom (forgetPointed n) (Functor.uncurry.obj A) (ofIndex Z)

variable (A) in
/-- Composition with a map of targets on the spaces of symmetric monoidal functors. -/
noncomputable def funToModel (β : Functor.uncurry.obj C ⟶ ofIndex Z) :
    HigherCat.symmMonoidalFun A C ⟶ funModel A Z where
  app _ := HigherCat.coherentNat.postcomp _ β
  naturality _ _ _ := HigherCat.coherentNat.precomp_postcomp _ β

variable (A Z) in
/-- The maps out of the walking cells into the spaces of maps as symmetric monoidal functors
into the model. -/
noncomputable def cellsToModel : cellMaps (homU A Z) ⟶ funModel A Z where
  app k := toModel A Z (cellShape k.unop)
  naturality _ _ f :=
    toModel_naturality A Z ((HigherCat.NUpleSimplicialSpace.cell.{0} n).map f.unop)

/-- Composition with a fibrant model is a levelwise weak equivalence on symmetric monoidal
functors. -/
theorem isWeakEquivalence_funToModel (hC : ∀ d, SSet.KanComplex
      ((Functor.uncurry.obj C).obj d)) (hZ : IsInjectivelyFibrant Z)
    {β : Functor.uncurry.obj C ⟶ ofIndex Z} (hβ : ∀ d, HigherCat.IsWeakEquivalence (β.app d)) :
    IsLevelwiseWeakEquivalence (funToModel A β) := fun _ =>
  isWeakEquivalence_postcomp_targetModel hC hZ hβ _

/-- The symmetric monoidal functors into a complete target form a complete n-fold Segal space,
for every source. -/
theorem isCompleteNFoldSegal_symmMonoidalFun
    (A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n)
    (hC : HigherCat.IsSymmetricMonoidalComplete C) :
    HigherCat.IsCompleteNFoldSegal (HigherCat.symmMonoidalFun A C) := by
  obtain ⟨Z, β, hZ, hZ', hβ⟩ := exists_fibrant_model hC
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have hKZ : ∀ d, SSet.KanComplex ((ofIndex Z).obj d) :=
    (hZ'.comp_equivalence (indexEquivalence n)).kanComplex_obj
  have hcells : (funModel A Z).IsCompleteNFoldSegalSpace :=
    (isCompleteNFoldSegalSpace_cellMaps
      (Canon.GammaSpace.isCompleteSegalSpace_direction_homSpaces hZ hZ' (pointedForm A))
      (Canon.GammaSpace.isInjectivelyFibrant_homSpaces (pointedForm A) hZ')).of_levelwise
        (F := cellsToModel A Z) (fun k => isWeakEquivalence_toModel A Z hZ' _)
        fun k => kanComplex_coherentNat _ hKZ
  exact isCompleteNFoldSegal_of_canon (hcells.of_levelwise_target (F := funToModel A β)
    (isWeakEquivalence_funToModel hK hZ' hβ) fun k => kanComplex_coherentNat _ hK)

end CobordismLurie.FunctorCategory
