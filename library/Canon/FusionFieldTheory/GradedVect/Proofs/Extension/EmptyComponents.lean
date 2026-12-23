/-
The outer cuts of the arcs above the maximum and the columns of the maximum have no point.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MaximumArcs
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideCurves
import Canon.FusionFieldTheory.Proofs.Extension.EmptyFirst

/-!
# Empty ends in the components of the maximum

Over one interval of the first direction being without points is a property of components.  So the
columns of every oriented square in the component of the maximum of the second births have no
point, as those of the upper side have none, and neither has a line cut at an outer interval of a
curve in the component of the arcs above the maximum, as the cut circle has none.

## Main results

* `FusionFieldTheory.Extension.column_mem_of_π₀_mk_eq`: **empty columns along components.**
* `FusionFieldTheory.Extension.column_maximumMember_mem`: **those of the maximum.**
* `FusionFieldTheory.Extension.cutsAt_mem_emptyPart_of_π₀_mk_eq`: **outer cuts of the arcs.**
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast circleVertex capColour)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Codiagonal (lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap)
open FusionFieldTheory.TwoDim (orientedEmpty circleTop π₀_mk_topArcs)

noncomputable section

namespace FusionFieldTheory.Extension

/-- **Columns without points along components of squares.** -/
theorem column_mem_of_π₀_mk_eq
    {x y : ((fieldBord (structureClassType 2 (Signs 2))).obj
      (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) (v : Fin 2)
    (hx : orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌) x)) :
    orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌) y) := by
  have h' := congrArg (SSet.mapπ₀ ((fieldBord (structureClassType 2 (Signs 2))).map
    (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  exact mem_emptyPart_of_π₀_mk_eq rfl h' hx

/-- **The columns of the squares in the component of the maximum have no point.** -/
theorem column_mem_of_π₀_mk_eq_maximumMember
    {g : ((fieldBord (structureClassType 2 (Signs 2))).obj
      (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌}
    (h : SSet.π₀.mk g = SSet.π₀.mk maximumMember) (v : Fin 2) :
    orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌) g) :=
  column_mem_of_π₀_mk_eq (π₀_mk_upperMember.trans h.symm) v (column_upperMember_mem v)

/-- **The columns of the maximum have no point.** -/
theorem column_maximumMember_mem (v : Fin 2) :
    orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌) maximumMember) :=
  column_mem_of_π₀_mk_eq_maximumMember rfl v

/-- The cut circle has no point over its outer intervals. -/
theorem circleTop_end_mem (e : Fin 2) :
    (Rotation.emptyPart (frameType 1 1)).Mem
      (cutsAt (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] e))
        (((fieldBord (frameType 1 1)).map (inv (lineCell 1 2 0))).app (op ⦋0⦌)
          (((fieldBord (frameType 1 1)).map circleTop).app (op ⦋0⦌)
            (((forgetColour Slices.Directions).app _).app (op ⦋0⦌)
              (circleVertex capColour))))) := by
  let back : forgetLast.obj (Local.Index.mk 1 (cellIndex 2 0)) ⟶ lineIndex 1 ⦋2⦌ :=
    (𝟙 _, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 ⦋2⦌)
  have hinv : inv (lineCell 1 2 0) = back := by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    rfl
  let c := ((forgetColour Slices.Directions).app _).app (op ⦋0⦌) (circleVertex capColour)
  let u := circleTop ≫ back ≫ lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] e))
  have hu : cutsAt (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] e))
      (((fieldBord (frameType 1 1)).map (inv (lineCell 1 2 0))).app (op ⦋0⦌)
        (((fieldBord (frameType 1 1)).map circleTop).app (op ⦋0⦌) c)) =
      ((fieldBord (frameType 1 1)).map u).app (op ⦋0⦌) c := by
    rw [hinv, Functor.map_comp, Functor.map_comp, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply]
  rw [hu, CobordismLow.Opens.fieldBord_map_apply]
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨β, hbox, γ, -, hγ⟩ := mem_iUnion.1 hp
  change (p.1, Canon.TopologicalSimplex.map (𝟙 ⦋0⦌) p.2) ∈ CobordismLow.Slices.circlePart 0 at hγ
  obtain ⟨-, ht⟩ := CobordismLow.Slices.abs_le_one_of_mem_circlePart hγ
  rw [abs_le] at ht
  have hθ : ∀ j, (((u.2.unop 0).toOrderHom j : Fin 3) : ℕ) = 2 * (e : ℕ) := by
    intro j
    fin_cases e <;> fin_cases j <;> rfl
  obtain ⟨h₀, h₁⟩ := hbox 0
  change 5 / 2 * ((((u.2.unop 0).toOrderHom _ : Fin 3) : ℕ) : ℝ) - 3 < p.1.2 0 at h₀
  change p.1.2 0 < 5 / 2 * ((((u.2.unop 0).toOrderHom _ : Fin 3) : ℕ) : ℝ) - 2 at h₁
  rw [hθ] at h₀ h₁
  fin_cases e <;> norm_num at h₀ h₁ <;> linarith [ht.1, ht.2]

/-- **A curve in the component of the arcs above the maximum has no point over its outer
intervals.** -/
theorem cutsAt_mem_emptyPart_of_π₀_mk_eq {κ : ((fieldBord (frameType 1 1)).obj (lineIndex 1 ⦋2⦌))
    _⦋0⦌} (h : SSet.π₀.mk κ = SSet.π₀.mk maximumTop) (e : Fin 2) :
    (Rotation.emptyPart (frameType 1 1)).Mem
      (cutsAt (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] e)) κ) := by
  have h₁ := congrArg (SSet.mapπ₀ ((fieldBord (frameType 1 1)).map (inv (lineCell 1 2 0))))
    (π₀_mk_topArcs planeVertex)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁
  have h₂ := congrArg (SSet.mapπ₀ ((fieldBord (frameType 1 1)).map
    (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] e)))))
    ((h.trans (π₀_mk_maximumTop planeVertex)).trans h₁).symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₂
  exact mem_emptyPart_of_π₀_mk_eq rfl h₂ (circleTop_end_mem e)

/-- The outer cuts of the arcs above the maximum have no point. -/
theorem cutsAt_maximumTop_mem (e : Fin 2) :
    (Rotation.emptyPart (frameType 1 1)).Mem
      (cutsAt (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] e)) maximumTop) :=
  cutsAt_mem_emptyPart_of_π₀_mk_eq rfl e

end FusionFieldTheory.Extension
