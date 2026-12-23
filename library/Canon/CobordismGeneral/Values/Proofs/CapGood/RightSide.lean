import Canon.CobordismGeneral.Values.Proofs.CapGood.ValueClass
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths

/-!
# The second short edge of a unit square

In a bisimplicial Segal space with complete rows, complete column of edges and fibred ends of
edges let a square carry a unit over a triangle.  Any right adjoint of the first short edge,
between its ends, is an edge joined to the second short edge by a path which fixes their common
start: invertible 1-morphisms are paths, as the column of edges is complete, and right adjoints are
unique.

## Main results

* `CobordismGeneral.Values.isCompleteSegalSpace_zeroColumn_diagramCells`
* `CobordismGeneral.Values.exists_edgePath_of_isInvertible`
* `CobordismGeneral.Values.IsUnitSquare.exists_edgePath_of_adjunction`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
  SSet.modelCategoryQuillen CobordismLow CobordismLow.DimensionTwo.DualPart MonoidalCategory
  CartesianMonoidalCategory
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

variable {Z : Local.Diagram 2}
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

include hZ in
/-- The column of edges of a complete diagram is complete. -/
theorem isCompleteSegalSpace_zeroColumn_diagramCells :
    IsCompleteSegalSpace (zeroColumn (diagramCells Z)) := by
  let X := (Functor.curry.obj Z).obj (1 : ℕ)
  have h : IsCompleteSegalSpace
      ((Prod.sectL SimplexCategory (⦋0⦌ : SimplexCategory) ⋙ cellIndexFunctor 1 2).op ⋙ X) := by
    rw [sectL_comp_cellIndexFunctor one_pos (by decide : 1 < 2) ⦋0⦌]
    have := (hZ.2 (1 : ℕ)).2.2 ⟨0, by decide⟩ ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌))
    rwa [show zeroAfter (⟨0, by decide⟩ : Fin 2) ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)) =
      (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) from funext fun i => by
        fin_cases i <;> rfl] at this
  exact h

include hZ in
/-- The rows of the cells of a complete diagram at one label are Segal spaces. -/
theorem edgeRows (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((diagramCells Z).obj a) :=
  isSegalSpace_cells_row hZ (1 : ℕ) a

include hZ in
/-- The columns of the cells of a complete diagram at one label are Segal spaces. -/
theorem edgeColumns (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj b) :=
  isSegalSpace_cells_column hZ (1 : ℕ) b

section Path

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hcomp : ∀ a, IsCompleteSegalSpace (Y.obj a)) (hcol : IsCompleteSegalSpace (zeroColumn Y))
  [Fibration (squareColumns Y (op ⦋0⦌))] {x y t : levelPoint Y 0}

include hcomp hcol in
/-- **An invertible 1-morphism after an edge moves its end along a path.** -/
theorem exists_edgePath_of_isInvertible (g : levelPoint Y 1) (hs : startOf g = y)
    (ht : endOf g = t) {e : valueObj hr hc t ⟶ valueObj hr hc x} (he : IsInvertible e) :
    ∃ (v : levelPoint Y 1) (hvs : startOf v = y) (hvt : endOf v = x)
      (R : (Δ[1] : SSet.{0}) ⟶ (Y _⦋1⦌) _⦋0⦌),
      intervalVertex 0 ≫ R = SSet.const g ∧ intervalVertex 1 ≫ R = SSet.const v ∧
        R ≫ vertexApp Y (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2) = SSet.const y ∧
          Nonempty (valueArr hr hc g hs ht ≫ e ≅ valueArr hr hc v hvs hvt) := by
  let H := Y
  let X := zeroColumn H
  have hX : IsCompleteSegalSpace X := hcol
  obtain ⟨e', ⟨i⟩, ⟨j⟩⟩ := he
  have : IsIso (edgeClass hr hc e) := ⟨edgeClass hr hc e',
    by rw [← edgeClass_comp hr hc hcomp, (edgeClass_eq_iff hr hc hcomp).2 ⟨i.symm⟩,
      edgeClass_id hr hc hcomp],
    by rw [← edgeClass_comp hr hc hcomp, (edgeClass_eq_iff hr hc hcomp).2 ⟨j⟩,
      edgeClass_id hr hc hcomp]⟩
  obtain ⟨u, us, ut, hu⟩ := isPath_of_isIso (hZ := hc (op ⦋0⦌)) hX (edgeClass hr hc e)
  have := (hc (op ⦋0⦌)).1 0
  have := (hc (op ⦋0⦌)).1 1
  obtain ⟨p, hp₀, hp₁, hp⟩ := exists_pathArrow_eq u
  rw [us] at hp₀
  rw [ut] at hp₁
  have hgs : edgeSource X g = y := (edgeSource_zeroColumn g).1.trans hs
  have hgt : edgeTarget X g = t := (edgeSource_zeroColumn g).2.trans ht
  obtain ⟨R, hR₀, hR⟩ := exists_path_lift (squareColumns H (op ⦋0⦌))
    (SSet.const g : Δ[0] ⟶ (H _⦋1⦌) _⦋0⦌) (lift (SSet.const y) p) (by
      rw [comp_lift, comp_lift, hp₀, SSet.comp_const, SSet.const_comp, SSet.const_comp]
      exact congrArg₂ (fun a b => lift (SSet.const a) (SSet.const b)) hgs.symm hgt.symm)
  have hP : R ≫ vertexApp H (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2) = SSet.const y := by
    simpa using congrArg (· ≫ fst _ _) hR
  have hQ : R ≫ vertexApp H (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) = p := by
    simpa using congrArg (· ≫ snd _ _) hR
  obtain ⟨v, hR₁⟩ : ∃ v, intervalVertex 1 ≫ R = SSet.const v := ⟨_, eq_const_yonedaEquiv _⟩
  have hv₀ : edgeSource X v = y := eq_of_const_eq (K := X _⦋0⦌) (by
    rw [← SSet.const_comp, ← hR₁, Category.assoc]
    exact (congrArg (intervalVertex 1 ≫ ·) hP).trans (SSet.comp_const _ _))
  have hv₁ : edgeTarget X v = x := eq_of_const_eq (K := X _⦋0⦌) (by
    rw [← SSet.const_comp, ← hR₁, Category.assoc]
    exact (congrArg (intervalVertex 1 ≫ ·) hQ).trans hp₁)
  have hvs : startOf v = y := (edgeSource_zeroColumn v).1.symm.trans hv₀
  have hvt : endOf v = x := (edgeSource_zeroColumn v).2.symm.trans hv₁
  have key := HoPoint.comp_eq_comp_of_edgePath (hZ := hc (op ⦋0⦌)) R hR₀ hR₁ (SSet.const y) p
    hP.symm hQ.symm (edgeClass hr hc (valueArr hr hc g hs ht))
    (arrow_edgeClass_valueArr hr hc g hs ht) (edgeClass hr hc (valueArr hr hc v hvs hvt))
    (arrow_edgeClass_valueArr hr hc v hvs hvt) (𝟙 (edgeHoPoint hc y))
    (by rw [HoPoint.arrow_id, pathArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply])
    (edgeClass hr hc e) (by rw [hp, hu])
  refine ⟨v, hvs, hvt, R, hR₀, hR₁, hP, (edgeClass_eq_iff hr hc hcomp).1 ?_⟩
  rw [edgeClass_comp hr hc hcomp]
  exact key.trans (Category.id_comp _)

include hcomp hcol in
/-- **The second short edge of a unit square is the right adjoint.**  Any right adjoint of the
first short edge is, up to isomorphism, an edge joined to the second one by a path fixing the
start. -/
theorem IsUnitSquare.exists_edgePath_of_adjunction {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {z : levelPoint Y 2}
    (hU : DimensionTwo.DualPart.IsUnitSquare hr hc U z)
    (hs : startOf (edgeOf Y z 0 1) = x)
    (hm : endOf (edgeOf Y z 0 1) = y)
    (hm' : startOf (edgeOf Y z 1 2) = y)
    (r : valueObj hr hc y ⟶ valueObj hr hc x)
    (adj : valueArr hr hc (edgeOf Y z 0 1) hs hm ⊣ r) :
    ∃ (v : levelPoint Y 1) (hvs : startOf v = y) (hvt : endOf v = x)
      (R : (Δ[1] : SSet.{0}) ⟶ (Y _⦋1⦌) _⦋0⦌),
      intervalVertex 0 ≫ R = SSet.const (edgeOf Y z 1 2) ∧
        intervalVertex 1 ≫ R = SSet.const v ∧
        R ≫ vertexApp Y (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2) = SSet.const y ∧
          Nonempty (r ≅ valueArr hr hc v hvs hvt) := by
  obtain ⟨e, he, ⟨adj'⟩⟩ := hU.exists_adjunction_valueArr rfl hs hm hm' rfl
  obtain ⟨v, hvs, hvt, R, h₀, h₁, hR, ⟨i⟩⟩ :=
    exists_edgePath_of_isInvertible hr hc hcomp hcol (edgeOf Y z 1 2) hm' rfl he
  exact ⟨v, hvs, hvt, R, h₀, h₁, hR, ⟨Bicategory.conjugateIsoEquiv adj adj' (Iso.refl _) ≪≫ i⟩⟩

end Path

end CobordismGeneral.Values
