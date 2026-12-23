/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Diagram
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.FiveSystem
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Mirror images of five cells

The reflection of space in a horizontal plane carries five cells to five cells of the opposite
sign: the charts of the cells are followed by the reflection, so their Jacobians change their
signs, the germs at the free faces still agree, and a column becomes a column after it is read
upside down.

## Main definitions

* `DefectTQFT.MoveBall.mirror`, `DefectTQFT.MoveBall.upsideDown`: the two reflections.
* `DefectTQFT.MoveBall.FiveCells.mirror`: the mirror image of five cells.

## Main results

* `DefectTQFT.MoveBall.FiveCells.isInnerRegular_mirror`: regularity with the opposite signs.
* `DefectTQFT.MoveBall.FiveCells.mirror_germ`: the germs at the free faces.
* `DefectTQFT.MoveBall.isSpaceChart_mirror`: the column of the mirror image.
-/

open Set Filter RibbonGraphB DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open TetraSystem (inward)

/-- The reflection in the horizontal plane through the origin. -/
def mirror : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))

theorem mirror_apply (x : ℝ × ℝ × ℝ) : mirror x = (x.1, x.2.1, -x.2.2) :=
  rfl

/-- The column read upside down. -/
def upsideDown (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, x.2.1, 1 - x.2.2)

theorem upsideDown_upsideDown (x : ℝ × ℝ × ℝ) : upsideDown (upsideDown x) = x := by
  simp [upsideDown]

theorem upsideDown_eq : upsideDown = fun x => mirror x + (0, 0, 1) := by
  funext x
  simp [upsideDown, mirror_apply]
  ring

theorem contDiff_upsideDown : ContDiff ℝ ∞ upsideDown := by
  rw [upsideDown_eq]
  exact mirror.contDiff.add contDiff_const

theorem fderiv_upsideDown (x v : ℝ × ℝ × ℝ) : fderiv ℝ upsideDown x v = mirror v := by
  rw [upsideDown_eq, fderiv_add_const, mirror.fderiv]
  rfl

/-- The reflection changes the sign of a determinant. -/
theorem det3_mirror_apply (a b c : ℝ × ℝ × ℝ) :
    det3 (mirror a) (mirror b) (mirror c) = -det3 a b c := by
  simp only [mirror_apply, det3]
  ring

theorem upsideDown_mem_column {x : ℝ × ℝ × ℝ} : upsideDown x ∈ column ↔ x ∈ column := by
  simp only [column, upsideDown, mem_ofPred_eq, mem_Icc]
  exact and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem upsideDown_mem_columnSlab {x : ℝ × ℝ × ℝ} :
    upsideDown x ∈ columnSlab ↔ x ∈ columnSlab := by
  simp only [columnSlab, upsideDown, mem_ofPred_eq, mem_Ioo]
  exact and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- **A column after both reflections is a column.** -/
theorem isSpaceChart_mirror {χ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (h : IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) χ U) :
    IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (fun x => mirror (χ (upsideDown x))) (upsideDown ⁻¹' U) := by
  have hopen : IsOpen (upsideDown ⁻¹' U) := h.isOpen.preimage contDiff_upsideDown.continuous
  have hχ : ContDiffOn ℝ ∞ χ U := contMDiffOn_iff_contDiffOn.1 h.contMDiffOn
  have hd : ContDiffOn ℝ ∞ (fun x => mirror (χ (upsideDown x))) (upsideDown ⁻¹' U) :=
    mirror.contDiff.comp_contDiffOn
      (hχ.comp contDiff_upsideDown.contDiffOn fun _ hx => hx)
  refine ⟨hopen, contMDiffOn_iff_contDiffOn.2 hd, fun x hx y hy e => ?_, fun p hp => ?_⟩
  · have := h.injOn hx hy (mirror.injective e)
    rw [← upsideDown_upsideDown x, this, upsideDown_upsideDown]
  · have hχp : DifferentiableAt ℝ χ (upsideDown p) :=
      ((hχ.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp))
    have e : ∀ v, fderiv ℝ (fun x => mirror (χ (upsideDown x))) p v =
        mirror (fderiv ℝ χ (upsideDown p) (mirror v)) := fun v => by
      rw [fderiv_fun_comp (f := fun x => χ (upsideDown x)) p mirror.differentiableAt
        (hχp.comp p (contDiff_upsideDown.differentiable (by simp) p))]
      simp only [ContinuousLinearMap.comp_apply, mirror.fderiv]
      rw [fderiv_fun_comp p hχp (contDiff_upsideDown.differentiable (by simp) p)]
      simp [fderiv_upsideDown]
    refine preservesAt_space_of_det3_pos ?_
    rw [e, e, e, det3_mirror_apply, det3_map, det3_mirror_apply]
    have := BordismRibbons.Reading.det3_pos_of_preservesAt (h.preservesAt _ hp)
    simp [det3] at this ⊢
    linarith

namespace FiveCells

variable {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P)

/-- **The mirror image of five cells.** -/
def mirror : FiveCells (MoveBall.mirror '' K) P where
  cell l := ⟨fun y => ⟨MoveBall.mirror (F.cell l y), mem_image_of_mem _ (F.cell l y).2⟩,
    (MoveBall.mirror.continuous.comp
      (continuous_subtype_val.comp (F.cell l).continuous)).subtype_mk _⟩
  cell_eq_iff i l hl l' hl' y y' := by
    rw [← F.cell_eq_iff i l hl l' hl', Subtype.ext_iff, Subtype.ext_iff]
    exact MoveBall.mirror.injective.eq_iff
  exists_cell i x := by
    obtain ⟨z, hz, e⟩ := x.2
    obtain ⟨l, hl, y, hy⟩ := F.exists_cell i ⟨z, hz⟩
    exact ⟨l, hl, y, Subtype.ext ((congrArg (fun v : K => MoveBall.mirror v.1) hy).trans e)⟩
  mem_frontier_iff i l hl y := by
    rw [← F.mem_frontier_iff i l hl y]
    show MoveBall.mirror.toHomeomorph (F.cell l y : ℝ × ℝ × ℝ) ∈
      frontier (MoveBall.mirror.toHomeomorph '' K) ↔ _
    rw [← Homeomorph.image_frontier]
    exact MoveBall.mirror.injective.mem_set_image
  cell_eq_of_point_eq l hl l' hl' y y' h :=
    Subtype.ext (congrArg (fun v : K => MoveBall.mirror v.1)
      (F.cell_eq_of_point_eq l hl l' hl' y y' h))
  point_eq_of_cell_eq l hl l' hl' y y' e hf := by
    refine F.point_eq_of_cell_eq l hl l' hl' y y'
      (Subtype.ext (MoveBall.mirror.injective (congrArg Subtype.val e))) ?_
    have hf' : MoveBall.mirror.toHomeomorph (F.cell l y : ℝ × ℝ × ℝ) ∈
        frontier (MoveBall.mirror.toHomeomorph '' K) := hf
    rw [← Homeomorph.image_frontier] at hf'
    exact MoveBall.mirror.injective.mem_set_image.1 hf'

theorem cellChart_mirror (l : Fin 5) :
    cellChart (F.mirror.cell l) = fun w => MoveBall.mirror (cellChart (F.cell l) w) := by
  funext w
  unfold cellChart
  split <;> rfl

theorem cellSew_mirror (l m : Fin 5) (j j' : Fin 4) :
    cellSew (F.mirror.cell l) (F.mirror.cell m) j j' =
      fun w => MoveBall.mirror (cellSew (F.cell l) (F.cell m) j j' w) := by
  funext w
  simp only [cellSew, cellChart_mirror]
  split <;> rfl

theorem interior_mirror : interior (MoveBall.mirror '' K) = MoveBall.mirror '' interior K :=
  (MoveBall.mirror.toHomeomorph.image_interior K).symm

theorem cellSign_not (σ i : Bool) (l : Fin 5) : cellSign (!σ) i l = !cellSign σ i l := by
  unfold cellSign
  cases σ <;> simp

/-- **The mirror image is regular with the opposite signs.** -/
theorem isInnerRegular_mirror (σ i : Bool)
    (hsmooth : ∀ l ∈ sideSet P i, ∀ p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
        ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (cellChart (F.cell l)) q)
    (hdet : ∀ l ∈ sideSet P i, ∀ p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1, 0 < (if cellSign σ i l then (1 : ℝ) else -1) *
        det3 (fderiv ℝ (cellChart (F.cell l)) p (1, 0, 0))
          (fderiv ℝ (cellChart (F.cell l)) p (0, 1, 0))
          (fderiv ℝ (cellChart (F.cell l)) p (0, 0, 1)))
    (hsew : ∀ l ∈ sideSet P i, ∀ m ∈ sideSet P i, l ≠ m →
      (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
          (TetraSystem.place m l)) q) ∧
        det3 (fderiv ℝ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
            (TetraSystem.place m l)) 0 (1, 0, 0))
          (fderiv ℝ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
            (TetraSystem.place m l)) 0 (0, 1, 0))
          (fderiv ℝ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
            (TetraSystem.place m l)) 0 (0, 0, 1)) ≠ 0) :
    (F.mirror.system (!σ) i).IsInnerRegular := by
  have hd : ∀ {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}, DifferentiableAt ℝ f p →
      det3 (fderiv ℝ (fun w => MoveBall.mirror (f w)) p (1, 0, 0))
        (fderiv ℝ (fun w => MoveBall.mirror (f w)) p (0, 1, 0))
        (fderiv ℝ (fun w => MoveBall.mirror (f w)) p (0, 0, 1)) =
      -det3 (fderiv ℝ f p (1, 0, 0)) (fderiv ℝ f p (0, 1, 0)) (fderiv ℝ f p (0, 0, 1)) := by
    intro f p hf
    rw [fderiv_fun_comp p MoveBall.mirror.differentiableAt hf, MoveBall.mirror.fderiv]
    exact det3_mirror_apply _ _ _
  refine F.mirror.isInnerRegular (!σ) i (fun l hl p hp => ?_) (fun l hl p hp => ?_)
    (fun l hl m hm hne => ?_)
  · rw [cellChart_mirror]
    exact (hsmooth l hl p hp).mono fun q hq => MoveBall.mirror.contDiff.contDiffAt.comp q hq
  · rw [cellChart_mirror, hd ((hsmooth l hl p hp).self_of_nhds.differentiableAt (by simp)),
      cellSign_not]
    refine lt_of_lt_of_eq (hdet l hl p hp) ?_
    cases cellSign σ i l <;> simp
  · rw [cellSew_mirror]
    refine ⟨(hsew l hl m hm hne).1.mono fun q hq =>
      MoveBall.mirror.contDiff.contDiffAt.comp q hq, ?_⟩
    rw [hd ((hsew l hl m hm hne).1.self_of_nhds.differentiableAt (by simp)), ne_eq, neg_eq_zero]
    exact (hsew l hl m hm hne).2

/-- **The germs at the free faces of the mirror image agree.** -/
theorem mirror_germ
    (h : ∀ a ∈ P, ∀ b ∉ P, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
      cellChart (F.cell a) (inward (TetraSystem.place a b) w.1 w.2.1 w.2.2) =
        cellChart (F.cell b) (inward (TetraSystem.place b a) w.1 w.2.1 w.2.2)) :
    ∀ a ∈ P, ∀ b ∉ P, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
      cellChart (F.mirror.cell a) (inward (TetraSystem.place a b) w.1 w.2.1 w.2.2) =
        cellChart (F.mirror.cell b) (inward (TetraSystem.place b a) w.1 w.2.1 w.2.2) :=
  fun a ha b hb => (h a ha b hb).mono fun w hw hz => by
    rw [cellChart_mirror, cellChart_mirror]
    exact congrArg _ (hw hz)

end FiveCells

end DefectTQFT.MoveBall

end
