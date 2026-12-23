/-
Adjoints of all 1-morphisms of a 4-fold space from those of the 1-morphisms at the unit.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Decomposition
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Truncation

/-!
# Adjoints of 1-morphisms of a 4-fold space from those at the unit

The 1- and 2-cells of a symmetric monoidal complete 4-fold Segal space, and its homotopy category
on points, are those of its truncation to two directions.

## Main results

* `BraidedDualizability.isSymmetricMonoidalComplete_comp_truncation`
* `BraidedDualizability.admitsAdjointCells_one_of_unitEnds`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability

/-- Truncation by one direction keeps symmetric monoidal complete spaces, in any universe. -/
theorem isSymmetricMonoidalComplete_comp_truncation {n : ℕ}
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hT : IsSymmetricMonoidalComplete T) :
    IsSymmetricMonoidalComplete (T ⋙ NUpleSimplicialSpace.truncation n 1) := by
  have h := fun p : ℕ => isCompleteNFoldSegal_of_canon
    (isCompleteNFoldSegalSpace_truncation_obj
      (fun q => canon_isCompleteNFoldSegalSpace (hT.2 q)) p)
  exact ⟨⟨fun p => (h p).1, fun p k => hT.1.2 p _⟩, h⟩

/-- The homotopy categories on the points of a diagram of Segal spaces. -/
noncomputable def hoPointsOf (K : SegalGamma ⥤ SimplicialObject SSet.{u})
    (h : ∀ p, IsSegalSpace (K.obj p)) : SegalGamma ⥤ Cat.{u, u} where
  obj p := Cat.of (HoPoint (h p))
  map f := (HoPoint.map (K.map f)).toCatHom
  map_id p := by
    rw [K.map_id]
    exact Cat.Hom.ext HoPoint.map_id
  map_comp f g := by
    rw [K.map_comp]
    exact Cat.Hom.ext (HoPoint.map_comp (hZ' := h _) (K.map f) (K.map g))

/-- Every object of a monoidal diagram of categories has a dual. -/
def HasGammaDuals (P : SegalGamma ⥤ Cat.{u, u}) (hP : SegalDiagram P) : Prop :=
  letI := hP.monoidalCategory
  ∀ x : gammaLevel P 1, ∃ y, Nonempty (ExactPairing x y)

/-- Duals in the homotopy categories on points only depend on the diagram of Segal spaces. -/
theorem hasGammaDuals_congr {K K' : SegalGamma ⥤ SimplicialObject SSet.{u}} (e : K = K')
    (h : ∀ p, IsSegalSpace (K.obj p)) (h' : ∀ p, IsSegalSpace (K'.obj p))
    (hP : SegalDiagram (hoPointsOf K h)) (hP' : SegalDiagram (hoPointsOf K' h'))
    (H : HasGammaDuals _ hP) : HasGammaDuals _ hP' := by
  subst e
  exact H

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} (hB : IsSymmetricMonoidalComplete B)

/-- The 1- and 2-cells of the truncation to two directions. -/
theorem truncation_comp_cellsFunctor :
    ((B ⋙ NUpleSimplicialSpace.truncation 3 1) ⋙ NUpleSimplicialSpace.truncation 2 1) ⋙
        cellsFunctor 1 2 = B ⋙ cellsFunctor 1 4 := by
  have e : (cellIndexFunctor 1 2 ⋙ appendZeroFunctor 2 1) ⋙ appendZeroFunctor 3 1 =
      cellIndexFunctor 1 4 := by
    rw [CobordismGeneral.Slices.cellIndexFunctor_comp_appendZero (by decide),
      CobordismGeneral.Slices.cellIndexFunctor_comp_appendZero (by decide)]
  exact congrArg (fun F : SimplexCategory × SimplexCategory ⥤ (Fin 4 → SimplexCategory) =>
    B ⋙ (Functor.whiskeringLeft _ _ _).obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op) ⋙
      Functor.curry) e

/-- The first direction of the truncation to two directions. -/
theorem truncation_comp_firstSlice :
    ((B ⋙ NUpleSimplicialSpace.truncation 3 1) ⋙ NUpleSimplicialSpace.truncation 2 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 (zeroIndex 2)).op =
      B ⋙ (Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 (zeroIndex 4)).op := by
  have e : (sliceFunctor 0 (zeroIndex 2) ⋙ appendZeroFunctor 2 1) ⋙ appendZeroFunctor 3 1 =
      sliceFunctor 0 (zeroIndex 4) :=
    Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl
  exact congrArg (fun F : SimplexCategory ⥤ (Fin 4 → SimplexCategory) =>
    B ⋙ (Functor.whiskeringLeft _ _ _).obj F.op) e

include hB in
/-- **Adjoints of 1-morphisms from the unit.** In a symmetric monoidal complete 4-fold Segal
space in whose homotopy category every object has a dual, every 1-morphism has adjoints as soon
as every 1-morphism with an end at the unit has. -/
theorem admitsAdjointCells_one_of_unitEnds
    (dual : letI := (segalDiagram_hoPointsDiagram hB.1).monoidalCategory
      ∀ x : gammaLevel (hoPointsDiagram hB.1) 1, ∃ y, Nonempty (ExactPairing x y))
    (h : ∀ f, HasUnitEnd (B ⋙ cellsFunctor 1 4) f →
      HasAdjointCells ((B.obj (1 : ℕ)).cells 1) f) :
    AdmitsAdjointCells ((B.obj (1 : ℕ)).cells 1) := by
  let C := (B ⋙ NUpleSimplicialSpace.truncation 3 1) ⋙ NUpleSimplicialSpace.truncation 2 1
  have hC : IsSymmetricMonoidalComplete C :=
    isSymmetricMonoidalComplete_comp_truncation (isSymmetricMonoidalComplete_comp_truncation hB)
  have dual' : HasGammaDuals _ (segalDiagram_hoPointsDiagram hC.1) :=
    hasGammaDuals_congr (truncation_comp_firstSlice (B := B)).symm (isSegalSpace_firstSlice hB.1)
      (isSegalSpace_firstSlice hC.1) (segalDiagram_hoPointsDiagram hB.1)
      (segalDiagram_hoPointsDiagram hC.1) dual
  have transfer : ∀ {K K' : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}, K = K' →
      ((∀ f, HasUnitEnd K f → HasAdjointCells (K.obj (1 : ℕ)) f) →
        AdmitsAdjointCells (K.obj (1 : ℕ))) →
      (∀ f, HasUnitEnd K' f → HasAdjointCells (K'.obj (1 : ℕ)) f) →
        AdmitsAdjointCells (K'.obj (1 : ℕ)) := by
    rintro K K' rfl H
    exact H
  refine transfer (truncation_comp_cellsFunctor (B := B)) (fun h' f => ?_) h
  obtain ⟨ω, hω, e, -⟩ :=
    (forall_isAdjointable_of_unitEnds hC dual' h' f).exists_right
  obtain ⟨ω', hω', e', -⟩ :=
    (forall_isAdjointable_of_unitEnds hC dual' h' f).exists_left
  exact ⟨⟨ω, hω, e⟩, ω', hω', e'⟩

end BraidedDualizability
