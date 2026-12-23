import Canon.CobordismProgram.Powers.Proofs.GlobularCore

/-!
# Maps out of walking cells form the core

For a multi-simplicial space `U` the maps out of the walking cells form a multi-simplicial space,
which evaluation at the generic cells sends to `U`. When `U` is injectively fibrant and complete
Segal in every direction, this evaluation is a levelwise weak equivalence onto the core of `U`, so
the maps out of the walking cells form a complete n-fold Segal space.

## Main definitions and results

* `CobordismLurie.FunctorCategory.prodDiagram`: the product of a diagram with a multi-simplicial
  space constant on Segal's category.
* `CobordismLurie.FunctorCategory.cellMaps`: the multi-simplicial space of maps out of the cells.
* `CobordismLurie.FunctorCategory.cellMapsEval`: evaluation at the generic cells.
* `CobordismLurie.FunctorCategory.cellMapsToCore`: its factor through the core, and
  `isWeakEquivalence_cellMapsToCore`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismLurie.FunctorCategory

open Canon CobordismLow.Powers CobordismProgram.Powers HigherCat.Bridge

variable {n : ℕ}

/-- The product of the diagram of `A` with a multi-simplicial space constant on Segal's
category. -/
abbrev prodDiagram (A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u} n)
    (X : MultiSimplicialSpace.{u} n) : Index n ⥤ SSet.{u} :=
  Functor.uncurry.obj A ⊗ (forgetPointed n ⋙ X)

/-- The maps out of the walking cells into `U`, as a multi-simplicial space. -/
noncomputable def cellMaps (U : MultiSimplicialSpace.{0} n) : MultiSimplicialSpace.{0} n where
  obj k := mapSpace (cellShape k.unop) U
  map f := mapSpace.precomp ((HigherCat.NUpleSimplicialSpace.cell.{0} n).map f.unop) U
  map_id k := by
    rw [unop_id, CategoryTheory.Functor.map_id]
    ext l φ
    exact Category.id_comp _
  map_comp f g := by
    rw [unop_comp, CategoryTheory.Functor.map_comp, mapSpace.precomp_comp]

/-- A map of targets composes with maps out of the walking cells. -/
noncomputable def cellMapsMap {U U' : MultiSimplicialSpace.{0} n} (g : U ⟶ U') :
    cellMaps U ⟶ cellMaps U' where
  app k := mapSpace.postcomp (cellShape k.unop) g
  naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The value at the generic cells of the maps out of the walking cells. -/
noncomputable def cellMapsEval (U : MultiSimplicialSpace.{0} n) : cellMaps U ⟶ U where
  app k := mapEval (cellShape k.unop) U k (cellPoint (𝟙 k.unop))
  naturality k k' f := by
    ext q φ
    let φ' : cellShape k.unop ⋙ tensorRight (SSet.stdSimplex.obj q.unop) ⟶ U := φ
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (φ'.naturality f) q)
      ((((cellShape k.unop).obj k).map (SimplexCategory.const q.unop ⦋0⦌ 0).op
        (cellPoint (𝟙 k.unop)), mapSpace.idSimplex q) :
        ((cellShape k.unop).obj k).obj q × (SSet.stdSimplex.obj q.unop).obj q))
    refine congrArg ((φ'.app k').app q) (Prod.ext ?_ rfl)
    exact congrArg (fun e => ULift.up (Quot.mk _ e))
      ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)

/-- Maps out of the walking cells only meet the core. -/
instance isIso_cellMapsMap_coreι (U : MultiSimplicialSpace.{0} n) :
    IsIso (cellMapsMap U.coreι) := by
  have : ∀ k, IsIso ((cellMapsMap U.coreι).app k) := fun k =>
    isIso_postcomp_coreι U fun i l hl => surjective_cellShape_map_toZeroAbove k.unop i l hl _
  exact NatIso.isIso_of_isIso_app _

/-- The factor of evaluation at the generic cells through the core. -/
noncomputable def cellMapsToCore (U : MultiSimplicialSpace.{0} n) : cellMaps U ⟶ U.core :=
  inv (cellMapsMap U.coreι) ≫ cellMapsEval U.core

/-- The maps out of the walking cells are the core of a fibrant complete n-uple Segal space. -/
theorem isWeakEquivalence_cellMapsToCore {U : MultiSimplicialSpace.{0} n}
    (hC : ∀ i k, (U.direction i k).IsCompleteSegalSpace) (hU : IsInjectivelyFibrant U)
    (k : (MultiSimplex n)ᵒᵖ) : IsWeakEquivalence ((cellMapsToCore U).app k) := by
  change IsWeakEquivalence ((inv (cellMapsMap U.coreι)).app k ≫ (cellMapsEval U.core).app k)
  exact (IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_mapEval_cellShape
    (MultiSimplicialSpace.isInjectivelyFibrant_core hU)
    (MultiSimplicialSpace.isCompleteNFoldSegalSpace_core hC hU).toIsNFoldSegalSpace k.unop)

/-- The maps out of the walking cells have Kan levels. -/
theorem kanComplex_cellMaps {U : MultiSimplicialSpace.{0} n} (hU : IsInjectivelyFibrant U)
    (k : (MultiSimplex n)ᵒᵖ) : SSet.KanComplex ((cellMaps U).obj k) :=
  mapSpace.kanComplex hU

/-- The maps out of the walking cells form a complete n-fold Segal space. -/
theorem isCompleteNFoldSegalSpace_cellMaps {U : MultiSimplicialSpace.{0} n}
    (hC : ∀ i k, (U.direction i k).IsCompleteSegalSpace) (hU : IsInjectivelyFibrant U) :
    (cellMaps U).IsCompleteNFoldSegalSpace :=
  (MultiSimplicialSpace.isCompleteNFoldSegalSpace_core hC hU).of_levelwise_target
    (F := cellMapsToCore U) (fun k => isWeakEquivalence_cellMapsToCore hC hU k)
    (kanComplex_cellMaps hU)

end CobordismLurie.FunctorCategory
