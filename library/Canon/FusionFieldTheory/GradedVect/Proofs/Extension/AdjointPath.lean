/-
Squares of right adjoint edges are joined.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RightSide
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Squares of right adjoints of one edge

Edges with the same ends which are isomorphic 1-morphisms are joined by a path of edges constant
on the ends, so their squares of the plane are joined by a path constant on the first and the last
side. In particular this holds for two right adjoints of one edge: which square a right adjoint has
is decided by the adjunction alone.

## Main results

* `FusionFieldTheory.Extension.exists_squarePath_of_iso`: isomorphic edges have joined squares.
* `FusionFieldTheory.Extension.exists_squarePath_of_adjunctions`: right adjoints of one edge do.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
  CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 3}
  {hZs : IsSymmetricMonoidalComplete (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ Z))}
  (hF : Canon.IsInjectivelyFibrant Z)
  {x y : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 0}
  {e e' : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1}
  {hx : startOf e = x} {hy : endOf e = y} {hx' : startOf e' = x} {hy' : endOf e' = y}

include hF in
/-- **Isomorphic edges have joined squares**, by a path constant on the first and the last side. -/
theorem exists_squarePath_of_iso
    (i : valueArr (edgeRows hZs) (edgeColumns hZs) e hx hy ≅
      valueArr (edgeRows hZs) (edgeColumns hZs) e' hx' hy') :
    ∃ R : (Δ[1] : SSet.{0}) ⟶ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌) _⦋1⦌,
      intervalVertex 0 ≫ R = SSet.const (planeEdge e) ∧
      intervalVertex 1 ≫ R = SSet.const (planeEdge e') ∧
      R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
        SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) x) ∧
      R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
        SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) y) := by
  let H := diagramCells (fixIndex (.mk 1) 2 ⋙ Z)
  have : Fibration (CobordismGeneral.Algebras.arrowEndsMap (zeroColumn H)) :=
    fibration_arrowEndsMap_zeroColumn
      (fibration_squareColumns_objects (isInjectivelyFibrant_fixIndex hF (.mk 1)))
  have h : HoArrow.ofEdge (X := zeroColumn H) e = HoArrow.ofEdge (X := zeroColumn H) e' :=
    ((arrow_edgeClass_valueArr (edgeRows hZs) (edgeColumns hZs) e hx hy).symm.trans
      (congrArg (fun t => HoPoint.arrow t) ((edgeClass_eq_iff (edgeRows hZs) (edgeColumns hZs)
        (isCompleteSegalSpace_cells_row hZs (1 : ℕ))).2 ⟨i⟩))).trans
      (arrow_edgeClass_valueArr (edgeRows hZs) (edgeColumns hZs) e' hx' hy')
  obtain ⟨γ, h₀, h₁⟩ := CobordismGeneral.Algebras.ofEdge_eq_ofEdge_iff.1 h
  let S : (Δ[1] : SSet.{0}) ⟶ (H _⦋1⦌) _⦋0⦌ := SSet.yonedaEquiv.symm γ.edge
  have hS : ∀ (j : Fin 2) (w : levelPoint H 0),
      ((zeroColumn H).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋1⦌) γ.edge =
        ((zeroColumn H) _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w →
      S ≫ vertexApp H (op ⦋1⦌) (op ⦋0⦌) j = SSet.const w := fun j w hj ↦ by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hj.trans rfl
  have hSx : S ≫ vertexApp H (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2) = SSet.const x :=
    (hS 0 _ h₀).trans (congrArg SSet.const ((edgeSource_zeroColumn e).1.trans hx))
  have hSy : S ≫ vertexApp H (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) = SSet.const y :=
    (hS 1 _ h₁).trans (congrArg SSet.const ((edgeSource_zeroColumn e).2.trans hy))
  refine ⟨S ≫ Z.map (eqToHom planeEdgeIndex), ?_, ?_, planeEdge_path S hSx, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (intervalVertex_zero_comp_edge γ)).trans (SSet.const_comp _ _))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (intervalVertex_one_comp_edge γ)).trans (SSet.const_comp _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg (S ≫ ·) planeEdge_comp_end).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hSy).trans (SSet.const_comp _ _))))

include hF in
/-- **Right adjoints of one edge have joined squares.** -/
theorem exists_squarePath_of_adjunctions
    {u : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1}
    {hu : startOf u = y} {hu' : endOf u = x}
    (adj : valueArr (edgeRows hZs) (edgeColumns hZs) u hu hu' ⊣
      valueArr (edgeRows hZs) (edgeColumns hZs) e hx hy)
    (adj' : valueArr (edgeRows hZs) (edgeColumns hZs) u hu hu' ⊣
      valueArr (edgeRows hZs) (edgeColumns hZs) e' hx' hy') :
    ∃ R : (Δ[1] : SSet.{0}) ⟶ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌) _⦋1⦌,
      intervalVertex 0 ≫ R = SSet.const (planeEdge e) ∧
      intervalVertex 1 ≫ R = SSet.const (planeEdge e') ∧
      R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
        SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) x) ∧
      R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
        SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) y) :=
  exists_squarePath_of_iso (hZs := hZs) hF (Bicategory.conjugateIsoEquiv adj adj' (Iso.refl _))

end FusionFieldTheory.Extension
