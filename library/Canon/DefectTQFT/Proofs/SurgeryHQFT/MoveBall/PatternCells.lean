/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.FiveSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Weights
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face

/-!
# The five cells of a pattern in the ball

A relabelling of the positions in the pentagon by the five vertices carries the two sides of the
ball to the two sides of a pattern.  The cell that misses a vertex is the tetrahedron of the
quadrilateral of its position with the corners read in the order of the vertices, so the weights
are the five coordinates and the tetrahedra are five cells.

## Main definitions

* `DefectTQFT.MoveBall.corner`: the place of a vertex at a corner of a quadrilateral.
* `DefectTQFT.MoveBall.reslot`: the affine map of the model that reorders the corners.
* `DefectTQFT.MoveBall.patternCell`, `DefectTQFT.MoveBall.patternCells`: the cells.

## Main results

* `DefectTQFT.MoveBall.weight_slotPoint`: the weights are the five coordinates.
* `DefectTQFT.MoveBall.cellChart_patternCell`: a cell in the coordinates of the model.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex)
open ModelBall (point point_apply point_apply_self)
open TetraSystem (succAbove_place)

variable (τ : Fin 5 → ℝ × ℝ → ℝ) (hτ : ∀ l, Continuous (τ l)) (o : Equiv.Perm (Fin 5))
  (l : Fin 5)

/-- The place among the vertices other than `l` of the vertex at a corner of the quadrilateral
that omits the position of `l`. -/
def corner (a : Fin 4) : Fin 4 :=
  TetraSystem.place l (o (quad (o.symm l) a))

theorem succAbove_corner (a : Fin 4) : l.succAbove (corner o l a) = o (quad (o.symm l) a) :=
  succAbove_place fun e => quad_ne (o.symm l) a ((Equiv.eq_symm_apply o).2 e)

theorem corner_bijective : Function.Bijective (corner o l) :=
  Finite.injective_iff_bijective.1 fun a b h =>
    quad_injective _ (o.injective (by rw [← succAbove_corner, ← succAbove_corner, h]))

theorem sum_corner (u : Fin 4 → ℝ) : ∑ a, u (corner o l a) = ∑ a, u a :=
  (corner_bijective o l).sum_comp u

/-- The point of the model with given coordinates at the vertices other than `l`. -/
def slotPoint (u : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  ∑ a, u (corner o l a) • vertex a

theorem bary_slotPoint {u : Fin 4 → ℝ} (h : ∑ a, u a = 1) :
    bary (slotPoint o l u) = fun a => u (corner o l a) :=
  bary_sum_smul_vertex (u := fun a => u (corner o l a)) ((sum_corner o l u).trans h)

theorem slotPoint_mem (y : stdSimplex ℝ (Fin 4)) : slotPoint o l y ∈ solid := fun a => by
  rw [bary_slotPoint o l (stdSimplex.sum_eq_one y)]
  exact stdSimplex.zero_le y _

/-- **The weights of a point of a cell are its five coordinates.** -/
theorem weight_slotPoint (y : stdSimplex ℝ (Fin 4)) (m : Fin 5) :
    weight (o.symm l) (slotPoint o l y) m = point l y (o m) := by
  rcases eq_or_ne m (o.symm l) with rfl | hm
  · rw [weight_self, Equiv.apply_symm_apply, point_apply_self]
  · obtain ⟨a, rfl⟩ := (by decide : ∀ j i : Fin 5, i ≠ j → ∃ a, quad j a = i) _ m hm
    rw [weight_quad, bary_slotPoint o l (stdSimplex.sum_eq_one y), ← succAbove_corner, point_apply]

theorem exists_slotPoint {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    ∃ y : stdSimplex ℝ (Fin 4), slotPoint o l y = w := by
  let e := Equiv.ofBijective _ (corner_bijective o l)
  refine ⟨⟨fun a => bary w (e.symm a), fun a => hw _,
    (Equiv.sum_comp e.symm (bary w)).trans (DualModel.sum_bary w)⟩, ?_⟩
  refine Eq.trans ?_ (DualModel.sum_bary_smul_vertex w)
  show ∑ a, bary w (e.symm (e a)) • vertex a = _
  simp only [Equiv.symm_apply_apply]

/-- The affine map of the model that puts each corner at the place of its vertex. -/
def reslot (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  slotPoint o l (bary w)

theorem bary_reslot (w : ℝ × ℝ × ℝ) (a : Fin 4) :
    bary (reslot o l w) a = bary w (corner o l a) := by
  rw [reslot, bary_slotPoint o l (DualModel.sum_bary w)]

theorem reslot_mem {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) : reslot o l w ∈ solid := fun a => by
  rw [bary_reslot]
  exact hw _

theorem contDiff_reslot : ContDiff ℝ ∞ (reslot o l) := by
  unfold reslot slotPoint
  exact ContDiff.sum fun a _ =>
    (DualModel.contDiff_bary_apply (corner o l a)).smul contDiff_const

/-- **The cell that misses a vertex.** -/
def patternCell : C(stdSimplex ℝ (Fin 4), ballSpace) where
  toFun y := ⟨cellMap τ (o.symm l) (slotPoint o l y), cellMap_mem τ _ (slotPoint_mem o l y)⟩
  continuous_toFun := ((continuousOn_cellMap τ hτ (o.symm l)).comp_continuous
    (continuous_finsetSum _ fun _ _ =>
      ((continuous_apply _).comp continuous_subtype_val).smul continuous_const)
    (slotPoint_mem o l)).subtype_mk _

theorem patternCell_coe (y : stdSimplex ℝ (Fin 4)) :
    (patternCell τ hτ o l y : ℝ × ℝ × ℝ) = cellMap τ (o.symm l) (slotPoint o l y) :=
  rfl

/-- In the coordinates of the model a cell is its tetrahedron after the reordering. -/
theorem cellChart_patternCell {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    cellChart (patternCell τ hτ o l) w = cellMap τ (o.symm l) (reslot o l w) := by
  rw [cellChart_of_mem _ (w := w) ⟨hw, DualModel.sum_bary w⟩]
  rfl

/-- Inside the tetrahedron a cell in the coordinates of the model is locally that map. -/
theorem cellChart_patternCell_eventuallyEq {w : ℝ × ℝ × ℝ}
    (hw : w ∈ DualModel.openTetrahedron) :
    cellChart (patternCell τ hτ o l) =ᶠ[𝓝 w] fun q => cellMap τ (o.symm l) (reslot o l q) := by
  filter_upwards [DualModel.isOpen_openTetrahedron.mem_nhds hw] with q hq
  exact cellChart_patternCell τ hτ o l fun i => (hq i).le

variable {o} {P : Finset (Fin 5)} (ho : ∀ m, o m ∈ P ↔ layerSide m = false)

include ho in
theorem mem_sideSet_iff (i : Bool) : l ∈ sideSet P i ↔ layerSide (o.symm l) = i := by
  have h := ho (o.symm l)
  rw [Equiv.apply_symm_apply] at h
  cases i
  · exact h
  · rw [← Bool.not_eq_false, ← h]
    exact Finset.mem_compl

theorem weight_eq_iff (k : Fin 5) (y y' : stdSimplex ℝ (Fin 4)) :
    weight (o.symm k) (slotPoint o k y) = weight (o.symm l) (slotPoint o l y') ↔
      point k y = point l y' := by
  refine ⟨fun h => Subtype.ext (funext fun v => ?_), fun h => funext fun m => ?_⟩
  · have e := congrFun h (o.symm v)
    rwa [weight_slotPoint, weight_slotPoint, Equiv.apply_symm_apply] at e
  · rw [weight_slotPoint, weight_slotPoint, h]

/-- **The five cells of a pattern**, the relabelling `o` sending the positions `1` and `4` to the
two places of the pattern. -/
def patternCells (o : Equiv.Perm (Fin 5)) (ho : ∀ m, o m ∈ P ↔ layerSide m = false) :
    FiveCells ballSpace P where
  cell := patternCell τ hτ o
  cell_eq_iff i k hk l hl y y' := by
    rw [← weight_eq_iff, ← cellMap_eq_iff τ (((mem_sideSet_iff k ho i).1 hk).trans
      ((mem_sideSet_iff l ho i).1 hl).symm) (slotPoint_mem o k y) (slotPoint_mem o l y'),
      Subtype.ext_iff]
    rfl
  exists_cell i x := by
    obtain ⟨m, hm, w, hw, hx⟩ := exists_cellMap_side τ hτ i x.2
    obtain ⟨y, hy⟩ := exists_slotPoint o (o m) hw
    refine ⟨o m, (mem_sideSet_iff _ ho i).2 (by rw [Equiv.symm_apply_apply, hm]), y,
      Subtype.ext ?_⟩
    rw [patternCell_coe, hy, Equiv.symm_apply_apply, hx]
  mem_frontier_iff i l hl y := by
    rw [patternCell_coe, cellMap_mem_frontier_iff τ _ (slotPoint_mem o l y)]
    refine ⟨fun ⟨m, hm, h⟩ => ⟨o m, ?_, by rwa [← weight_slotPoint]⟩,
      fun ⟨v, hv, h⟩ => ⟨o.symm v, ?_, by rwa [weight_slotPoint, Equiv.apply_symm_apply]⟩⟩
    · rw [mem_sideSet_iff _ ho, Equiv.symm_apply_apply]
      rwa [(mem_sideSet_iff l ho i).1 hl] at hm
    · rw [(mem_sideSet_iff l ho i).1 hl]
      exact fun e => hv ((mem_sideSet_iff v ho i).2 e)
  cell_eq_of_point_eq k hk l hl y y' h := Subtype.ext <| by
    rw [patternCell_coe, patternCell_coe]
    refine cellMap_eq_of_weight_eq τ ?_ (slotPoint_mem o k y) (slotPoint_mem o l y')
      ((weight_eq_iff _ k y y').2 h)
    rw [(mem_sideSet_iff k ho false).1 hk,
      (mem_sideSet_iff l ho true).1 (Finset.mem_compl.2 hl)]
    exact Bool.false_ne_true
  point_eq_of_cell_eq k _ l _ y y' e hf :=
    (weight_eq_iff _ k y y').1
      (weight_eq_of_frontier τ (slotPoint_mem o k y) (slotPoint_mem o l y')
        (congrArg Subtype.val e) hf)

end DefectTQFT.MoveBall

end
