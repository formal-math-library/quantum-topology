import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Base
import Canon.CobordismProgram.Wall.Proofs.Base.Two.Elbow

/-!
# The piece of the elbow above the cut, as a pairing

Off the wall, the piece above the cut starts at the two points below it, folded, and has no point
at its end.  So it is a diagram of a pairing.

## Main definitions

* `CobordismProgram.Walls.elbowUnit`: the empty end.

## Main results

* `CobordismProgram.Walls.map_endArrow_one_elbowTop`: the start.
* `CobordismProgram.Walls.map_endArrow_zero_elbowTop`: the end.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.DimensionOne (Index vertexIndex labelsIndex endArrow foldTwo)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismGeneral.Slices (slicedType)

noncomputable section

namespace CobordismProgram.Walls

/-- **Above the cut the elbow starts at the two points, folded.** -/
theorem map_endArrow_one_elbowTop :
    ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.map (endArrow 1)).app (op ⦋0⦌) elbowTop =
      ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.map foldTwo).app (op ⦋0⦌)
        (elbowPoints 1) := by
  refine Subtype.ext ?_
  let X := fieldBord (slicedType 1)
  change (X.map (endArrow 1)).app (op ⦋0⦌)
      ((X.map (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3)))).app (op ⦋0⦌) elbowCut.1) =
    (X.map foldTwo).app (op ⦋0⦌)
      ((X.map (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) elbowLegs.1)
  have hy : (X.map (labelsIndex (SegalGamma.ofFun (m' := 1) ![1, 1]) 1)).app (op ⦋0⦌)
        elbowLegs.1 =
      (X.map (vertexIndex 1 (SimplexCategory.δ (2 : Fin 3)))).app (op ⦋0⦌) elbowCut.1 :=
    congrArg Subtype.val map_labelsIndex_elbowLegs
  have e₁ : vertexIndex 1 (SimplexCategory.δ (0 : Fin 3)) ≫ endArrow 1 =
      vertexIndex 1 (SimplexCategory.δ (2 : Fin 3)) ≫
        vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
    refine Prod.ext rfl (congrArg Quiver.Hom.op (funext fun _ ↦ ?_))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j; rfl))
  have e₂ : vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ foldTwo =
      labelsIndex (SegalGamma.ofFun (m' := 1) ![1, 1]) 1 ≫
        vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := rfl
  rw [← NatTrans.comp_app_apply, ← X.map_comp, e₁, ← NatTrans.comp_app_apply, ← X.map_comp, e₂,
    X.map_comp, X.map_comp, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hy]

/-- The end of the piece above the cut, with no label. -/
def elbowUnit : ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.obj (Index.mk 0 0)) _⦋0⦌ :=
  ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.map
    (labelsIndex (SegalGamma.ofFun (m' := 0) fun _ : Fin 1 ↦ 0) 0)).app (op ⦋0⦌)
    (((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.map (endArrow 0)).app (op ⦋0⦌) elbowTop)

/-- **Above the cut the elbow has no point at its end.** -/
theorem map_endArrow_zero_elbowTop :
    ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.map (endArrow 0)).app (op ⦋0⦌) elbowTop =
      ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.map
          CobordismLow.DimensionOne.unitArrow).app (op ⦋0⦌)
        elbowUnit := by
  refine Subtype.ext ?_
  let X := fieldBord (slicedType 1)
  change (X.map (endArrow 0)).app (op ⦋0⦌)
      ((X.map (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3)))).app (op ⦋0⦌) elbowCut.1) =
    (X.map CobordismLow.DimensionOne.unitArrow).app (op ⦋0⦌) ((X.map (labelsIndex
      (SegalGamma.ofFun (m' := 0)
      fun _ : Fin 1 ↦ 0) 0)).app (op ⦋0⦌) ((X.map (endArrow 0)).app (op ⦋0⦌)
        ((X.map (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3)))).app (op ⦋0⦌) elbowCut.1)))
  simp only [← NatTrans.comp_app_apply, ← Functor.map_comp, Category.assoc]
  refine (fieldBord_map_apply _ _).trans (Eq.trans ?_ (fieldBord_map_apply _ _).symm)
  have hempty : ∀ {φ : Fin 1 → Option (Fin 1)} {γ : ∀ _ : Fin 1, Fin (0 + 1) →o Fin (2 + 1)}
      (_ : ∀ r j, γ r j = 2) (p : Point 1 0),
      p ∉ (elbowCutFamily.reindex φ γ (𝟙 _)).family.total := fun {φ γ} hγ p hp ↦ by
    obtain ⟨hbox, β', -, -, hp'⟩ := exists_of_mem_total_reindex_self hp
    obtain ⟨x, t, h, -, he⟩ :=
      mem_total_circleFamily.1 (BordismFamily.mem_total_of_mem_part _ hp'.2)
    have hlo : (2 : ℝ) < t := by
      have h2 := (mem_box_iff.1 hbox).1
      change ![-(1 / 2), 7 / 8, (2 : ℝ)] (γ 0 0) < p.1.2 0 at h2
      rw [hγ 0 0, he] at h2
      exact h2
    nlinarith [mul_self_nonneg x]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp _ ↦ (hempty (fun r j ↦ ?_) p hp).elim
  · funext r
    refine IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_) <;>
    · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      fin_cases j
      rfl
  · refine ⟨fun hp ↦ (hempty (fun r j ↦ ?_) p (BordismFamily.mem_total_of_mem_part _ hp)).elim,
      fun hp ↦ (hempty (fun r j ↦ ?_) p (BordismFamily.mem_total_of_mem_part _ hp)).elim⟩ <;>
    · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      fin_cases j
      rfl
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    fin_cases j
    rfl

end CobordismProgram.Walls
