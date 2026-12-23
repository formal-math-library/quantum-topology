import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Levels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Object
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderComplete

/-!
# The objects of the two-level lax coslice

At the grid without steps the power by the grid is the first two directions of the target, so it is
a symmetric monoidal complete two-fold Segal space, and there the pins change nothing: along the
chain length, the cells of the levels over that grid form complete Segal spaces.

## Main results

* `FusionFieldTheory.CosliceTwo.gridPowerZeroIso`: the power by the grid without steps.
* `FusionFieldTheory.CosliceTwo.isSymmetricMonoidalComplete_gridPower_zero`.
* `FusionFieldTheory.CosliceTwo.isCompleteSegalSpace_cells_levels`: the objects of the levels
  are complete.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open CobordismLow.Local (Index IsTarget)
open FusionFieldTheory.Codiagonal (colLevels lineFunctor pairIndex decalage)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- The index of the grid without steps has no steps. -/
theorem gridIndex_zero : gridIndex.obj (zeroIndex 2) = zeroIndex 3 :=
  funext fun j ↦ by fin_cases j <;> rfl

/-- The shape of the grid without steps is the unit. -/
def gridShapeZeroIso : gridShape.obj (zeroIndex 2) ≅ 𝟙_ (Canon.GammaSpace.{0} 3) :=
  eqToIso (congrArg (fun k ↦ (representables ⋙ (Functor.whiskeringLeft _ _ _).obj
    (CategoryTheory.Prod.snd _ _)).obj k) gridIndex_zero) ≪≫
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents
    (fun _ ↦
      { hom := ↾fun _ ↦ PUnit.unit
        inv := ↾fun _ ↦ toZero _
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ ↦ hom_zeroIndex_ext _ _
        inv_hom_id := rfl })
    fun _ ↦ rfl) fun _ ↦ rfl

/-- The power by the grid without steps is the first two directions of the target. -/
def gridPowerZeroIso (Z : Canon.GammaSpace.{0} 3) :
    firstTwo.obj Z ≅ (gridPower Z).obj (op (zeroIndex 2)) :=
  firstTwo.mapIso ((MonoidalClosed.unitNatIso.app Z) ≪≫
    (MonoidalClosed.internalHom.mapIso gridShapeZeroIso.op).app Z)

variable {Z : Canon.GammaSpace.{0} 3}

/-- The power by the grid without steps of a fibrant symmetric monoidal complete three-fold Segal
space is a symmetric monoidal complete two-fold Segal space. -/
theorem isSymmetricMonoidalComplete_gridPower_zero
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z) :
    IsSymmetricMonoidalComplete ((gridPower Z).obj (op (zeroIndex 2))) :=
  CobordismLow.Local.isSymmetricMonoidalComplete_of_levelwise (gridPowerZeroIso Z).hom
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
      (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))
    (fun m k ↦ (isTarget_gridPower hZ hZ' _).kan (m, k))
    fun m k ↦ @isWeakEquivalence_of_isIso _ _ _
      (((gridPowerZeroIso Z).app m).app k).isIso_hom

/-- The first entries of the grid without steps. -/
theorem colLevels_zero : colLevels.obj (zeroIndex 2) = zeroIndex 2 :=
  funext fun j ↦ by fin_cases j <;> rfl

/-- The line of a complete one-fold Segal space is a complete Segal space. -/
theorem isCompleteSegalSpace_lineFunctor_comp {B : NUpleSimplicialSpace.{0} 1}
    (h : IsCompleteNFoldSegal B) : IsCompleteSegalSpace (lineFunctor.op ⋙ B) := by
  have e : sliceFunctor (0 : Fin 1) (zeroIndex 1) = lineFunctor :=
    congrArg Functor.pi' (funext fun j ↦ if_pos (Subsingleton.elim j 0))
  have hz : zeroAfter (0 : Fin 1) (zeroIndex 1) = zeroIndex 1 :=
    funext fun j ↦ if_neg (by simp [Subsingleton.elim j 0])
  have := h.2.2 0 (zeroIndex 1)
  rwa [hz, NUpleSimplicialSpace.slice, e] at this

/-- The chains at one label over one grid. -/
def chains (r : SegalGamma) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SimplexCategoryᵒᵖ ⥤ (SegalGamma × SimplexCategoryᵒᵖ) × (Fin 2 → SimplexCategory)ᵒᵖ :=
  Prod.sectR r SimplexCategoryᵒᵖ ⋙ Prod.sectL (SegalGamma × SimplexCategoryᵒᵖ) q

/-- A diagram of simplicial spaces over grids, along the chains at one label over one grid. -/
def chainsIso (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1))
    (r : SegalGamma) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    lineFunctor.op ⋙ (G.obj q).obj r ≅ chains r q ⋙ (byLength ⋙ asCells).obj G :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    simp [chains, byLength, asCells, Prod.sectL, Prod.sectR]

/-- A simplicial object in bisimplicial spaces at each label, at one label and grid, is the cells
of its flip. -/
def cellsFlipIso (X : SegalGamma ⥤ SimplicialObject (NUpleSimplicialSpace.{0} 2)) (r : ℕ)
    (q : Fin 2 → SimplexCategory) :
    X.obj (r : SegalGamma) ⋙ (evaluation _ _).obj (op q) ≅ cells X.flip (Index.mk r q) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Eq.trans (by simp) (Category.id_comp _).symm)

/-- The first row of a target is symmetric monoidal. -/
theorem isSymmetricMonoidal_rowCells {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsTarget C) : IsSymmetricMonoidal (Codiagonal.rowCells C) :=
  ⟨fun r ↦ (NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff
      (Codiagonal.horIndex.op ⋙ C.obj r)).2
        (IsSegalSpace.of_iso (Functor.isoWhiskerRight (NatIso.op Codiagonal.horIndexIso) (C.obj r))
          (hC.segal r 0 (zeroIndex 2))),
    fun m k ↦ hC.special m (Codiagonal.rowPlace.op.obj k)⟩

/-- The base pinned levels are Kan complexes. -/
theorem kanComplex_basePinned (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (r : SegalGamma) (n : SimplexCategoryᵒᵖ)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((((basePinned Z).obj r).obj n).obj q) := by
  have hT := isTarget_gridPower hZ hZ'
  have hrow : ∀ q, IsSymmetricMonoidal (Codiagonal.rowCells ((gridPower Z).obj q)) := fun q ↦
    isSymmetricMonoidal_rowCells (hT q)
  have h₁ := Codiagonal.kanComplex_obj (Codiagonal.isTarget_decalage (hT q))
    (r, lineFunctor.op.obj n)
  have h₂ := Codiagonal.kanComplex_obj (Codiagonal.isTarget_constantColumns (hrow q))
    (r, lineFunctor.op.obj n)
  have h₃ := Codiagonal.kanComplex_obj
    (Codiagonal.isTarget_constantColumns (hrow (colLevels.op.obj q))) (r, lineFunctor.op.obj n)
  exact @kanComplex_hoPullback _ _ _ _ _ h₁ h₃ h₂

/-- Over the grid without steps the base pinned levels form complete Segal spaces along the length
of the chains. -/
theorem isCompleteSegalSpace_basePinned_zero
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (r : ℕ) :
    IsCompleteSegalSpace
      ((basePinned Z).obj (r : SegalGamma) ⋙ (evaluation _ _).obj (op (zeroIndex 2))) := by
  have hC := isSymmetricMonoidalComplete_gridPower_zero hZ hZ'
  have hB : IsCompleteSegalSpace
      (lineFunctor.op ⋙ ((gridBase Z).obj (op (zeroIndex 2))).obj (r : SegalGamma)) :=
    isCompleteSegalSpace_lineFunctor_comp ((Codiagonal.isSymmetricMonoidalComplete_base
      (Codiagonal.isSymmetricMonoidalComplete_rowCells hC)).2 r)
  have hU : IsCompleteSegalSpace
      (lineFunctor.op ⋙ ((gridUnder Z).obj (op (zeroIndex 2))).obj (r : SegalGamma)) :=
    isCompleteSegalSpace_lineFunctor_comp ((Codiagonal.isSymmetricMonoidalComplete_under hC).2 r)
  have hS : IsCompleteSegalSpace
      (lineFunctor.op ⋙ ((colLevels.op ⋙ gridBase Z).obj (op (zeroIndex 2))).obj
        (r : SegalGamma)) := by
    change IsCompleteSegalSpace (lineFunctor.op ⋙
      ((gridBase Z).obj (op (colLevels.obj (zeroIndex 2)))).obj (r : SegalGamma))
    rw [colLevels_zero]
    exact hB
  refine IsCompleteSegalSpace.of_iso ?_ (isCompleteSegalSpace_comp_hoPullbackFunctor
    (chains r (op (zeroIndex 2))) ((byLength ⋙ asCells).map (gridProj Z))
    ((byLength ⋙ asCells).map (strictBase Z))
    (hU.of_iso (chainsIso _ r _)) (hB.of_iso (chainsIso _ r _)) (hS.of_iso (chainsIso _ r _)))
  exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The objects of the levels are complete**: the cells over the grid without steps form
complete Segal spaces along the length of the chains. -/
theorem isCompleteSegalSpace_cells_levels
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (r : ℕ) :
    IsCompleteSegalSpace (cells (levels Z) (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌))) := by
  have e : pairIndex ⦋0⦌ ⦋0⦌ = zeroIndex 2 := funext fun j ↦ by fin_cases j <;> rfl
  rw [e]
  refine IsCompleteSegalSpace.of_iso
    (cellsFlipIso (basePinned Z ⋙ restrictObjects 2) r (zeroIndex 2)) ?_
  have hS := kanComplex_basePinned hZ hZ' (r : SegalGamma)
  exact (isCompleteSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerRight ((restrictObjectsι 2).app ((basePinned Z).obj (r : SegalGamma)))
      ((evaluation _ _).obj (op (zeroIndex 2))))
    (fun a ↦ isWeakEquivalence_restrictObjectsι_app_app_app _ hS _ _
      (by
        have h : toZero (zeroIndex 2) = 𝟙 (zeroIndex 2) := hom_zeroIndex_ext _ _
        simp only [h, op_id, CategoryTheory.Functor.map_id]
        exact isWeakEquivalence_id _))
    (fun a ↦ kanComplex_restrictObjects_obj_obj _ hS _ _) fun a ↦ hS _ _).2
      (isCompleteSegalSpace_basePinned_zero hZ hZ' r)

end FusionFieldTheory.CosliceTwo
