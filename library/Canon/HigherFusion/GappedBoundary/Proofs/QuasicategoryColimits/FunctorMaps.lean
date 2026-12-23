import Canon.HigherFusion.GappedBoundary.Proofs.QuasicategoryColimits.CoherentMaps
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.DiagramComposition

/-!
# The functor category as a simplicial space

The complete Segal space of the infinity-category of functors from a simplicial set `L` to an
infinity-category `C` is levelwise equivalent to the simplicial space of homotopy coherent maps from
`L` to the complete Segal space of `C`, naturally in `L`.

## Main results

* `HigherFusion.QuasicategoryDiagrams.isWeakEquivalence_functorMaps`
* `HigherFusion.QuasicategoryDiagrams.functorMaps_map`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
  HigherFusion InfinityCat

namespace HigherFusion.QuasicategoryDiagrams

variable {C K L : SSet.{0}}

/-- The products with the walking cells are natural in the cell. -/
theorem cellProduct_level {k k' : (Fin 1 → SimplexCategory)ᵒᵖ} (θ : k ⟶ k') (L : SSet.{0}) :
    (discreteSpace.obj L ◁ Functor.whiskerLeft (𝟭 _)
        ((NUpleSimplicialSpace.cell.{0} 1).map θ.unop)) ≫ cellProduct L k =
      cellProduct L k' ≫ discreteSpace.map (SSet.stdSimplex.map (θ.unop 0) ▷ L) := by
  refine NatTrans.ext (funext fun l => SSet.hom_ext fun r => ?_)
  ext ⟨x, ⟨⟨c⟩⟩⟩
  rfl

/-- The products with the walking cells are natural in the shape. -/
theorem cellProduct_shape (i : K ⟶ L) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    discreteSpace.map i ▷ _ ≫ cellProduct L k =
      cellProduct K k ≫ discreteSpace.map (SSet.stdSimplex.obj (k.unop 0) ◁ i) := by
  refine NatTrans.ext (funext fun l => SSet.hom_ext fun r => ?_)
  ext ⟨x, ⟨⟨c⟩⟩⟩
  rfl

/-- The functors from `L` to `C` as coherent maps, at one level. -/
noncomputable def levelMaps (C L : SSet.{0}) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (classifyingSegalSpace.obj ((ihom L).obj C)).obj k ⟶
      coherentNat (discreteSpace.obj L ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj k.unop))
        (classifyingSegalSpace.obj C) :=
  coreMap (uncurryFunctors (SSet.stdSimplex.obj (k.unop 0)) L C) ≫ coherentMaps C _ ≫
    coherentNat.precomp (cellProduct L k) _

/-- Uncurrying commutes with the structure maps of the complete Segal space. -/
theorem coreMap_uncurryFunctors_level {k k' : (Fin 1 → SimplexCategory)ᵒᵖ} (θ : k ⟶ k')
    (L C : SSet.{0}) :
    coreMap (uncurryFunctors (SSet.stdSimplex.obj (k.unop 0)) L C) ≫
        coreMap ((MonoidalClosed.pre (SSet.stdSimplex.map (θ.unop 0) ▷ L)).app C) =
      (classifyingSegalSpace.obj ((ihom L).obj C)).map θ ≫
        coreMap (uncurryFunctors (SSet.stdSimplex.obj (k'.unop 0)) L C) :=
  (coreMap_comp _ _).symm.trans ((congrArg coreMap (pre_comp_uncurryFunctors _ L C).symm).trans
    (coreMap_comp _ _))

/-- The functors from `L` to `C` as coherent maps to the complete Segal space of `C`. -/
noncomputable def functorMaps (C L : SSet.{0}) : classifyingSegalSpace.obj ((ihom L).obj C) ⟶
    coherentHom (𝟭 _) (discreteSpace.obj L) (classifyingSegalSpace.obj C) where
  app k := levelMaps C L k
  naturality k k' θ := by
    have h : coherentNat.precomp (cellProduct L k) (classifyingSegalSpace.obj C) ≫
        (coherentHom (𝟭 _) (discreteSpace.obj L) (classifyingSegalSpace.obj C)).map θ =
          coherentNat.precomp (discreteSpace.map (SSet.stdSimplex.map (θ.unop 0) ▷ L)) _ ≫
            coherentNat.precomp (cellProduct L k') _ :=
      (coherentNat.precomp_comp _ _ _).symm.trans ((congrArg
        (coherentNat.precomp · (classifyingSegalSpace.obj C)) (cellProduct_level θ L)).trans
          (coherentNat.precomp_comp _ _ _))
    exact (CommSq.horiz_comp ⟨coreMap_uncurryFunctors_level θ L C⟩ (CommSq.horiz_comp
      ⟨coherentMaps_precomp (C := C) (SSet.stdSimplex.map (θ.unop 0) ▷ L)⟩ ⟨h⟩)).w.symm

/-- Restriction along the isomorphism of the two products is a weak equivalence. -/
theorem isWeakEquivalence_precomp_cellProduct (L : SSet.{0}) (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (E : NUpleSimplicialSpace.{0} 1) :
    IsWeakEquivalence (coherentNat.precomp (cellProduct L k) E) := by
  have : IsIso (coherentNat.precomp (cellProduct L k) E) :=
    ⟨coherentNat.precomp (inv (cellProduct L k)) E, by
      rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id], by
      rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩
  exact isWeakEquivalence_of_isIso _

/-- **Functors are coherent maps.** The comparison is a weak equivalence at every level. -/
theorem isWeakEquivalence_functorMaps [SSet.Quasicategory C] (L : SSet.{0})
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((functorMaps C L).app k) := by
  have : IsIso (coreMap (uncurryFunctors (SSet.stdSimplex.obj (k.unop 0)) L C)) :=
    ⟨coreMap (curryFunctors (SSet.stdSimplex.obj (k.unop 0)) L C), by
      rw [← coreMap_comp]
      exact (congrArg coreMap (curryFunctorsIso _ L C).inv_hom_id).trans (coreMap_id _), by
      rw [← coreMap_comp]
      exact (congrArg coreMap (curryFunctorsIso _ L C).hom_inv_id).trans (coreMap_id _)⟩
  exact (isWeakEquivalence_of_isIso
    (coreMap (uncurryFunctors (SSet.stdSimplex.obj (k.unop 0)) L C))).comp
      ((isWeakEquivalence_coherentMaps _).comp (isWeakEquivalence_precomp_cellProduct L k _))

/-- The comparison is natural in the shape. -/
theorem functorMaps_map (i : K ⟶ L) :
    functorMaps C L ≫ coherentHom.map (𝟭 _) rfl (discreteSpace.map i) (𝟙 _) =
      classifyingSegalSpace.map ((MonoidalClosed.pre i).app C) ≫ functorMaps C K := by
  refine NatTrans.ext (funext fun k => ?_)
  have h : coherentNat.precomp (cellProduct L k) (classifyingSegalSpace.obj C) ≫
      (coherentHom.map (𝟭 _) rfl (discreteSpace.map i) (𝟙 (classifyingSegalSpace.obj C)) :
        coherentHom (𝟭 _) (discreteSpace.obj L) (classifyingSegalSpace.obj C) ⟶
          coherentHom (𝟭 _) (discreteSpace.obj K) (classifyingSegalSpace.obj C)).app k =
        coherentNat.precomp (discreteSpace.map (SSet.stdSimplex.obj (k.unop 0) ◁ i)) _ ≫
          coherentNat.precomp (cellProduct K k) _ := by
    rw [SplitColimits.coherentHom_map_app_eq, coherentNat.postcomp_id, Category.comp_id]
    exact (coherentNat.precomp_comp _ _ _).symm.trans ((congrArg
      (coherentNat.precomp · (classifyingSegalSpace.obj C)) (cellProduct_shape i k)).trans
        (coherentNat.precomp_comp _ _ _))
  have h' : coreMap (uncurryFunctors (SSet.stdSimplex.obj (k.unop 0)) L C) ≫
      coreMap ((MonoidalClosed.pre (SSet.stdSimplex.obj (k.unop 0) ◁ i)).app C) =
        coreMap ((ihom (SSet.stdSimplex.obj (k.unop 0))).map ((MonoidalClosed.pre i).app C)) ≫
          coreMap (uncurryFunctors (SSet.stdSimplex.obj (k.unop 0)) K C) :=
    (coreMap_comp _ _).symm.trans ((congrArg coreMap (map_comp_uncurryFunctors _ i C).symm).trans
      (coreMap_comp _ _))
  exact (CommSq.horiz_comp ⟨h'⟩ (CommSq.horiz_comp
    ⟨coherentMaps_precomp (C := C) (SSet.stdSimplex.obj (k.unop 0) ◁ i)⟩ ⟨h⟩)).w

end HigherFusion.QuasicategoryDiagrams
