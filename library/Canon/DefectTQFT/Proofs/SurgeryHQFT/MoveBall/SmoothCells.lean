/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Cells
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The tetrahedra of the ball of a move near their pieces

Where a straightened point has room in its layer, the height in the layer is given by a smooth
formula and increases along the fibre, so the tetrahedron is smooth there and keeps the
orientation.  The square and the legs of the dual graph, and their images under the symmetries of
the tetrahedron, consist of such points, and near the middle of a face the tetrahedron is affine.

## Main definitions

* `DefectTQFT.MoveBall.IsRoom`: room in a layer.
* `DefectTQFT.MoveBall.IsPiecePoint`: a symmetric description of the points of the pieces.
* `DefectTQFT.MoveBall.facePlace`, `DefectTQFT.MoveBall.faceLevel`, `DefectTQFT.MoveBall.faceRate`:
  the affine map at the middle of a face.

## Main results

* `DefectTQFT.MoveBall.eventually_contDiffAt_cellMap`, `DefectTQFT.MoveBall.det3_cellMap_pos`:
  smoothness and orientation along the pieces.
* `DefectTQFT.MoveBall.eventually_cellMap_face`: the affine map at the middle of a face.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary leg)

/-! ### Room in a layer -/

theorem continuous_bary (i : Fin 4) : Continuous fun w => bary w i :=
  (continuous_apply i).comp DualModel.continuous_bary

/-- A point of the straightened tetrahedron **has room**: it is inside, over the core of the
quadrilateral, and either away from both sides or over a place where the levels are constant and
next to one side away from the edge in it. -/
def IsRoom (l : Fin 5) (v : ℝ × ℝ × ℝ) : Prop :=
  (∀ i, 0 < bary v i) ∧ 1 < quadDepth l (place l v) ∧
    ((band < lowerDepth v ∧ band < upperDepth v) ∨
      ((1 < pentagonDepth (place l v) ∧
          ∀ i, 1 < quadDepth i (place l v) ∨ quadDepth i (place l v) < 0) ∧
        ((v.2.1 ≠ 0 ∧ band < upperDepth v) ∨ (v.1 ≠ 0 ∧ band < lowerDepth v))))

theorem IsRoom.eventually {l : Fin 5} {v : ℝ × ℝ × ℝ} (h : IsRoom l v) :
    ∀ᶠ x in 𝓝 v, IsRoom l x := by
  have hp := continuous_place l
  have hy : Continuous fun x : ℝ × ℝ × ℝ => x.2.1 := by fun_prop
  obtain ⟨h₁, h₂, h₃⟩ := h
  have e₁ : ∀ᶠ x in 𝓝 v, ∀ i, 0 < bary x i :=
    eventually_all.2 fun i => (continuous_bary i).continuousAt.eventually (lt_mem_nhds (h₁ i))
  have e₂ := ((continuous_quadDepth l).comp hp).continuousAt.eventually (lt_mem_nhds h₂)
  have eA := fun (h : band < lowerDepth v) =>
    continuous_lowerDepth.continuousAt.eventually (lt_mem_nhds h)
  have eB := fun (h : band < upperDepth v) =>
    continuous_upperDepth.continuousAt.eventually (lt_mem_nhds h)
  rcases h₃ with ⟨hA, hB⟩ | ⟨⟨hP, hQ⟩, hs⟩
  · filter_upwards [e₁, e₂, eA hA, eB hB] with x a b c d using ⟨a, b, Or.inl ⟨c, d⟩⟩
  have e₃ := (continuous_pentagonDepth.comp hp).continuousAt.eventually (lt_mem_nhds hP)
  have e₄ : ∀ᶠ x in 𝓝 v, ∀ i, 1 < quadDepth i (place l x) ∨ quadDepth i (place l x) < 0 :=
    eventually_all.2 fun i => (hQ i).elim
      (fun h => (((continuous_quadDepth i).comp hp).continuousAt.eventually
        (lt_mem_nhds h)).mono fun _ => Or.inl)
      fun h => (((continuous_quadDepth i).comp hp).continuousAt.eventually
        (gt_mem_nhds h)).mono fun _ => Or.inr
  rcases hs with ⟨hv, hB⟩ | ⟨hv, hA⟩
  · filter_upwards [e₁, e₂, e₃, e₄, hy.continuousAt.eventually (isOpen_ne.mem_nhds hv), eB hB]
      with x a b c d f g using ⟨a, b, Or.inr ⟨⟨c, d⟩, Or.inl ⟨f, g⟩⟩⟩
  · filter_upwards [e₁, e₂, e₃, e₄, continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds hv),
      eA hA] with x a b c d f g using ⟨a, b, Or.inr ⟨⟨c, d⟩, Or.inr ⟨f, g⟩⟩⟩

theorem IsRoom.mem_solid {l : Fin 5} {v : ℝ × ℝ × ℝ} (h : IsRoom l v) : v ∈ solid :=
  fun i => (h.1 i).le

theorem IsRoom.depth_pos {l : Fin 5} {v : ℝ × ℝ × ℝ} (h : IsRoom l v) :
    0 < lowerDepth v ∧ 0 < upperDepth v := by
  rw [lowerDepth_eq, upperDepth_eq]
  exact ⟨mul_pos (by norm_num) (lt_min (h.1 0) (h.1 2)),
    mul_pos (by norm_num) (lt_min (h.1 1) (h.1 3))⟩

/-- Above the band of the lower side the lens height is past its cuff, and below that of the
upper side before it. -/
theorem lensHeight_bounds {ε : ℝ} (hε : 0 < ε) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    (ε < lowerDepth v → 2 * cuff ≤ lensHeight ε v) ∧
      (ε < upperDepth v → lensHeight ε v ≤ 1 - 2 * cuff) := by
  obtain ⟨hN, hM⟩ := weights_nonneg hε hv
  obtain ⟨z₀, z₁⟩ := abs_le.1 (abs_vertical_le hv)
  constructor <;> intro h
  · rw [lensHeight, saturate_of_ge hε h.le, le_div_iff₀
      (by linarith [mul_pos hε (show 0 < 1 + v.2.2 / 4 by linarith)])]
    have := mul_le_mul_of_nonneg_right (saturate_le hε (upperDepth v))
      (show 0 ≤ 1 - v.2.2 / 4 by linarith)
    simp only [cuff]
    nlinarith
  · rw [lensHeight, saturate_of_ge hε h.le, div_le_iff₀
      (by linarith [mul_pos hε (show 0 < 1 - v.2.2 / 4 by linarith)])]
    have := mul_le_mul_of_nonneg_right (saturate_le hε (lowerDepth v))
      (show 0 ≤ 1 + v.2.2 / 4 by linarith)
    simp only [cuff]
    nlinarith

/-- Next to a side and a band away from the other one the lens height is inside its cuff. -/
theorem lensHeight_cuffs {ε : ℝ} (hε : 0 < ε) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    (lowerDepth v ≤ ε / 20 → ε ≤ upperDepth v → lensHeight ε v ≤ cuff) ∧
      (upperDepth v ≤ ε / 20 → ε ≤ lowerDepth v → 1 - cuff ≤ lensHeight ε v) := by
  obtain ⟨hA, hB⟩ := mem_solid_iff.1 hv
  obtain ⟨z₀, z₁⟩ := abs_le.1 (abs_vertical_le hv)
  have p₀ := mul_pos hε (show 0 < 1 + v.2.2 / 4 by linarith)
  have p₁ := mul_pos hε (show 0 < 1 - v.2.2 / 4 by linarith)
  constructor <;> intro h h'
  · have := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + v.2.2 / 4 by linarith)
    have := mul_nonneg hA (show 0 ≤ 1 + v.2.2 / 4 by linarith)
    rw [lensHeight, saturate_of_le hε (d := lowerDepth v) (by linarith), saturate_of_ge hε h',
      div_le_iff₀ (by linarith)]
    simp only [cuff]
    nlinarith
  · have := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 - v.2.2 / 4 by linarith)
    have := mul_nonneg hB (show 0 ≤ 1 - v.2.2 / 4 by linarith)
    rw [lensHeight, saturate_of_le hε (d := upperDepth v) (by linarith), saturate_of_ge hε h',
      le_div_iff₀ (by linarith)]
    simp only [cuff]
    nlinarith

variable {τ : Fin 5 → ℝ × ℝ → ℝ} (hτ : IsTilt τ)

include hτ in
/-- **The height is smooth at a point with room.** -/
theorem contDiffAt_fibreHeight {l : Fin 5} {v : ℝ × ℝ × ℝ} (h : IsRoom l v) :
    ContDiffAt ℝ ∞ (fibreHeight τ l) v := by
  have hp := contDiff_place l
  have hz : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.snd
  have hm : ContDiff ℝ ∞ fun x => middleLevel l + τ l (place l x) :=
    contDiff_const.add ((hτ l).1.comp hp)
  have hmid : ∀ x, IsRoom l x → lowerLevel l (place l x) + 4 * rate ≤ middleLevel l + τ l (place l x) ∧
      middleLevel l + τ l (place l x) ≤ upperLevel l (place l x) - 4 * rate ∧
        16 * rate ≤ upperLevel l (place l x) - lowerLevel l (place l x) := fun x hx =>
    middleLevel_add_mem hx.2.1.le ((hτ l).2 _)
  -- between the cuffs
  have middle : band < lowerDepth v → band < upperDepth v →
      ContDiffAt ℝ ∞ (fibreHeight τ l) v := fun hA hB => by
    refine ((hm.add (contDiff_const (c := rate / 4) |>.mul hz)).contDiffAt
      (x := v)).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually, continuous_lowerDepth.continuousAt.eventually (lt_mem_nhds hA),
      continuous_upperDepth.continuousAt.eventually (lt_mem_nhds hB)] with x hx a b
    obtain ⟨m₀, m₁, m₂⟩ := hmid x hx
    obtain ⟨b₀, b₁⟩ := lensHeight_bounds band_pos hx.mem_solid
    show layerHeight _ _ _ _ _ _ = _
    rw [layerHeight_middle m₀ m₁ m₂ (b₀ a) (b₁ b), lensHeight_middle band_pos a.le b.le]
    ring
  rcases h.2.2 with ⟨hA, hB⟩ | ⟨⟨hP, hQ⟩, hs⟩
  · exact middle hA hB
  have hlev := (continuous_place l).continuousAt.eventually (eventually_levels_eq hP hQ)
  have hmp : ContDiffAt ℝ ∞ (lensHeight band) v → ContDiffAt ℝ ∞
      (fun x => middleLevel l + τ l (place l x) + rate * (2 * lensHeight band x - 1)) v := fun hh =>
    hm.contDiffAt.add (contDiffAt_const.mul ((contDiffAt_const.mul hh).sub contDiffAt_const))
  set L := lowerLevel l (place l v)
  set H := upperLevel l (place l v)
  have eq : ∀ᶠ x in 𝓝 v, fibreHeight τ l x =
      middleLevel l + τ l (place l x) + rate * (2 * lensHeight band x - 1) +
        cuffWeight (lensHeight band x) * (L + rate * lowerDepth x -
          (middleLevel l + τ l (place l x) + rate * (2 * lensHeight band x - 1))) +
        cuffWeight (1 - lensHeight band x) * (H - rate * upperDepth x -
          (middleLevel l + τ l (place l x) + rate * (2 * lensHeight band x - 1))) := by
    filter_upwards [h.eventually, hlev] with x hx hl
    obtain ⟨m₀, m₁, m₂⟩ := hmid x hx
    rw [fibreHeight, layerHeight, middlePart, gapRate_eq m₂, min_eq_right m₁, max_eq_right m₀,
      (hl l).1, (hl l).2]
  rcases hs with ⟨hy, hB⟩ | ⟨hx, hA⟩
  · have hh := contDiffAt_lensHeight band_pos h.mem_solid (Or.inr h.depth_pos.2) (Or.inl hy) (Or.inr hB)
    have hd : ContDiffAt ℝ ∞ lowerDepth v :=
      (contDiffAt_const.add hz.contDiffAt).sub (contDiffAt_const.mul
        ((contDiffAt_abs hy).comp v contDiff_snd.fst.contDiffAt))
    refine ((hmp hh).add ((contDiff_cuffWeight.contDiffAt.comp v hh).mul
      (((contDiffAt_const (c := L)).add ((contDiffAt_const (c := rate)).mul hd)).sub
        (hmp hh)))).congr_of_eventuallyEq ?_
    filter_upwards [eq, h.eventually,
      continuous_upperDepth.continuousAt.eventually (lt_mem_nhds hB)] with x hx hr hb
    rw [hx, cuffWeight_of_ge (h := 1 - lensHeight band x)
      (by linarith [(lensHeight_bounds band_pos hr.mem_solid).2 hb]), zero_mul, add_zero]
    rfl
  · have hh := contDiffAt_lensHeight band_pos h.mem_solid (Or.inl h.depth_pos.1) (Or.inr hA) (Or.inl hx)
    have hd : ContDiffAt ℝ ∞ upperDepth v :=
      (contDiffAt_const.sub hz.contDiffAt).sub (contDiffAt_const.mul
        ((contDiffAt_abs hx).comp v contDiff_fst.contDiffAt))
    refine ((hmp hh).add ((contDiff_cuffWeight.contDiffAt.comp v ((contDiffAt_const (c := (1 : ℝ))).sub hh)).mul
      (((contDiffAt_const (c := H)).sub ((contDiffAt_const (c := rate)).mul hd)).sub
        (hmp hh)))).congr_of_eventuallyEq ?_
    filter_upwards [eq, h.eventually,
      continuous_lowerDepth.continuousAt.eventually (lt_mem_nhds hA)] with x hx' hr ha
    rw [hx', cuffWeight_of_ge (h := lensHeight band x) ((lensHeight_bounds band_pos hr.mem_solid).1 ha),
      zero_mul, add_zero]
    rfl

include hτ in
theorem contDiffAt_layerMap {l : Fin 5} {v : ℝ × ℝ × ℝ} (h : IsRoom l v) :
    ContDiffAt ℝ ∞ (layerMap τ l) v :=
  (contDiff_place l).fst.contDiffAt.prodMk
    ((contDiff_place l).snd.contDiffAt.prodMk (contDiffAt_fibreHeight hτ h))

/-- The linear part of the affine map of a quadrilateral. -/
def placeRate (l : Fin 5) (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ∑ a, baryRate a w • position (quad l a)

theorem place_add_smul (l : Fin 5) (v w : ℝ × ℝ × ℝ) (t : ℝ) :
    place l (v + t • w) = place l v + t • placeRate l w := by
  simp only [place, placeRate, bary_add_smul, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
    mul_smul]

include hτ in
/-- The derivative along the fibre is positive. -/
theorem fderiv_fibreHeight_pos {l : Fin 5} {v : ℝ × ℝ × ℝ} (h : IsRoom l v) :
    0 < fderiv ℝ (fibreHeight τ l) v ((quadSlope l).1, (quadSlope l).2, 1) := by
  have he := isSlope_quadSlope l
  obtain ⟨hA, hB⟩ := h.depth_pos
  obtain ⟨z₀, z₁⟩ := abs_le.1 (abs_vertical_le h.mem_solid)
  set c := saturate band (lowerDepth v) * (saturate band (upperDepth v) * (1 - v.2.2 / 4)) /
    (16 * band ^ 2)
  have hc : 0 < c := div_pos (mul_pos (saturate_pos band_pos hA)
    (mul_pos (saturate_pos band_pos hB) (by linarith))) (by norm_num [band])
  have hlt := lowerLevel_lt_of_depth (l := l) h.mem_solid (Or.inl hA)
  set a := gapRate (lowerLevel l (place l v)) (upperLevel l (place l v))
  have ha : 0 < a := gapRate_pos hlt
  have hd : 0 < a * min (2 * c) (2 / 3) := mul_pos ha (lt_min (by linarith) (by norm_num))
  refine hd.trans_le ?_
  have hg : HasDerivAt (fun t => fibreHeight τ l (along (quadSlope l) v t))
      (fderiv ℝ (fibreHeight τ l) v ((quadSlope l).1, (quadSlope l).2, 1)) 0 :=
    ((contDiffAt_fibreHeight hτ h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (show HasDerivAt (fun t : ℝ => v + t • (((quadSlope l).1, (quadSlope l).2, 1) : ℝ × ℝ × ℝ))
        _ 0 by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (((quadSlope l).1, (quadSlope l).2, 1) : ℝ × ℝ × ℝ)).const_add v) (by simp)
  refine ge_of_tendsto hg.tendsto_slope_zero_right ?_
  have hsol : ∀ᶠ t in 𝓝 (0 : ℝ), along (quadSlope l) v t ∈ solid := by
    have hcont : Continuous fun t => along (quadSlope l) v t := by unfold along; fun_prop
    exact ((hcont.tendsto' 0 v (by simp)).eventually h.eventually).mono fun t ht => ht.mem_solid
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsol] with t (ht : 0 < t) hs
  have hh : lensHeight band v + c * t ≤ lensHeight band (along (quadSlope l) v t) :=
    lensHeight_add_le band_pos ⟨he.abs_lt.1.le, he.abs_lt.2.le⟩ ht.le h.mem_solid hs ⟨hA, hB⟩
  have hct : 0 ≤ c * t := mul_nonneg hc.le ht.le
  have key := layerHeight_add_le (m := middleLevel l + τ l (place l v)) hlt.le
    (lensHeight_mem band_pos h.mem_solid)
    (show lensHeight band v ≤ lensHeight band (along (quadSlope l) v t) by linarith)
    (lowerDepth_le_two h.mem_solid).1.2 (lowerDepth_le_two h.mem_solid).2.2
    (A' := lowerDepth (along (quadSlope l) v t)) (B' := upperDepth (along (quadSlope l) v t))
    (d := t * min (2 * c) (2 / 3))
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le).trans (by linarith))
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le).trans
      (by linarith [lowerDepth_along_add he v ht.le]))
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le).trans
      (by linarith [upperDepth_along_add he v ht.le]))
  simp only [along_zero, zero_add, smul_eq_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  simp only [fibreHeight, place_along]
  linarith

/-- The affine map of a quadrilateral keeps the orientation of the plane. -/
theorem cross_placeRate_pos (l : Fin 5) :
    0 < (placeRate l (1, 0, 0)).1 * (placeRate l (0, 1, 0)).2 -
      (placeRate l (1, 0, 0)).2 * (placeRate l (0, 1, 0)).1 := by
  fin_cases l <;> simp [placeRate, baryRate, bary, Fin.sum_univ_four, quad, position] <;> norm_num

include hτ in
/-- **A layer keeps the orientation at a point with room.** -/
theorem det3_layerMap_pos {l : Fin 5} {v : ℝ × ℝ × ℝ} (h : IsRoom l v) :
    0 < det3 (fderiv ℝ (layerMap τ l) v (1, 0, 0)) (fderiv ℝ (layerMap τ l) v (0, 1, 0))
      (fderiv ℝ (layerMap τ l) v (0, 0, 1)) := by
  have hd := ((contDiffAt_layerMap hτ h).differentiableAt (by simp)).hasFDerivAt
  have hf := ((contDiffAt_fibreHeight hτ h).differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ w : ℝ × ℝ × ℝ, fderiv ℝ (layerMap τ l) v w =
      ((placeRate l w).1, (placeRate l w).2, fderiv ℝ (fibreHeight τ l) v w) := fun w => by
    have hs : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    refine (hd.comp_hasDerivAt_of_eq 0 hs (by simp)).unique ?_
    have hp : HasDerivAt (fun t : ℝ => place l (v + t • w)) (placeRate l w) 0 := by
      simp only [place_add_smul]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (placeRate l w)).const_add (place l v)
    exact (hasFDerivAt_fst.comp_hasDerivAt 0 hp).prodMk
      ((hasFDerivAt_snd.comp_hasDerivAt 0 hp).prodMk
        (hf.comp_hasDerivAt_of_eq 0 hs (by simp)))
  have hpos := fderiv_fibreHeight_pos hτ h
  rw [show (((quadSlope l).1, (quadSlope l).2, 1) : ℝ × ℝ × ℝ) =
      (quadSlope l).1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (quadSlope l).2 • ((0 : ℝ), (1 : ℝ), (0 : ℝ))
        + ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_add, map_add, map_smul, map_smul] at hpos
  simp only [smul_eq_mul] at hpos
  have hk : placeRate l (0, 0, 1) = -((quadSlope l).1 • placeRate l (1, 0, 0) +
      (quadSlope l).2 • placeRate l (0, 1, 0)) := by
    fin_cases l <;>
      simp [placeRate, baryRate, bary, Fin.sum_univ_four, quad, position, quadSlope] <;> norm_num
  have e₁ := congrArg Prod.fst hk
  have e₂ := congrArg Prod.snd hk
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at e₁ e₂
  simp only [det3, hline, e₁, e₂]
  nlinarith [mul_pos (cross_placeRate_pos l) hpos]

/-! ### The pieces -/

/-- A point of the open tetrahedron **of a piece**, up to its symmetries: away from all faces and
from two at once, or over the middle of one face. -/
def IsPiecePoint (w : ℝ × ℝ × ℝ) : Prop :=
  ((∀ i, 1 / 400 < bary w i) ∧ ∀ i k, i ≠ k → 1 / 11 < bary w i + bary w k) ∨
    ∃ j, 0 < bary w j ∧ bary w j ≤ 1 / 400 ∧ ∀ i ≠ j, bary w i = (1 - bary w j) / 3

/-- A point of a piece is inside. -/
theorem IsPiecePoint.mem_openTetrahedron {w : ℝ × ℝ × ℝ} (h : IsPiecePoint w) :
    w ∈ DualModel.openTetrahedron := fun i => by
  rcases h with ⟨h₁, -⟩ | ⟨j, h₀, hj, h'⟩
  · linarith [h₁ i]
  · rcases eq_or_ne i j with rfl | hi
    · exact h₀
    · rw [h' i hi]; linarith

/-- A point of a leg next to its face is on the straight end of the leg. -/
theorem four_fifths_le_of_bary_leg_le {j : Fin 4} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hj : bary (leg j t) j ≤ 1 / 400) : 4 / 5 ≤ t := by
  by_contra! hlt
  have hz := DualModel.abs_height (j := j) ht.1
  have hr := (DualModel.tenth_le_radius (DualModel.height j t)).2.trans
    (max_le (show (1 / 10 : ℝ) ≤ 7 / 25 by norm_num)
      (show |DualModel.height j t| ≤ 7 / 25 by rw [hz]; linarith))
  have hr0 := DualModel.radius_pos (DualModel.height j t)
  obtain ⟨z₀, z₁⟩ := abs_le.1 (show |DualModel.height j t| ≤ 7 / 25 by rw [hz]; linarith)
  have hc := abs_le.1 (Real.abs_cos_le_one (DualModel.angle (DualModel.height j t)))
  have hs := abs_le.1 (Real.abs_sin_le_one (DualModel.angle (DualModel.height j t)))
  rcases (abs_eq one_pos.le).1 (DualModel.abs_side j) with e | e <;>
    obtain rfl | rfl | rfl | rfl :=
      (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j <;>
    simp [bary, leg, DualModel.turn] at hj e <;> simp [e] at hj <;>
      nlinarith [mul_le_mul_of_nonneg_left hc.2 hr0.le, mul_le_mul_of_nonneg_left hc.1 hr0.le,
        mul_le_mul_of_nonneg_left hs.2 hr0.le, mul_le_mul_of_nonneg_left hs.1 hr0.le]

/-- The pieces consist of such points. -/
theorem isPiecePoint_of_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.square '' unitSquare ∪
    ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) : IsPiecePoint p := by
  rcases hp with ⟨q, hq, rfl⟩ | hp
  · have h := fun i => DualModel.tenth_le_bary_square i hq
    exact Or.inl ⟨fun i => by linarith [h i], fun i k _ => by linarith [h i, h k]⟩
  obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
  have ho := DualModel.leg_mem_openTetrahedron j ht
  have h : ∀ i ≠ j, 1 / 10 ≤ bary (leg j t) i := fun i hi =>
    DualModel.tenth_le_bary_leg hi ⟨ht.1, ht.2.le⟩
  rcases lt_or_ge (1 / 400 : ℝ) (bary (leg j t) j) with hj | hj
  · refine Or.inl ⟨fun i => ?_, fun i k hik => ?_⟩
    · rcases eq_or_ne i j with rfl | hi
      · exact hj
      · linarith [h i hi]
    · rcases eq_or_ne i j with rfl | hi
      · linarith [h k hik.symm, ho i]
      · linarith [h i hi, ho k]
  refine Or.inr ⟨j, ho j, hj, fun i hi => ?_⟩
  have h45 := four_fifths_le_of_bary_leg_le ht hj
  rw [TetraSystem.leg_eq_inward h45, DualModel.bary_inward]
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  fin_cases k <;> simp <;> ring

theorem abs_position_le (a : Fin 5) : |(position a).1| ≤ 4 ∧ |(position a).2| ≤ 4 := by
  fin_cases a <;> norm_num [position]

/-- The depths change at most sixteen times as fast as a point of the plane. -/
theorem abs_depth_sub_le (i : Fin 5) {p q : ℝ × ℝ} {δ : ℝ} (h₁ : |p.1 - q.1| ≤ δ)
    (h₂ : |p.2 - q.2| ≤ δ) : |quadDepth i p - quadDepth i q| ≤ 16 * δ ∧
      |pentagonDepth p - pentagonDepth q| ≤ 16 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h₁
  have key : ∀ a b : Fin 5, |edgeForm (position a) (position b) p -
      edgeForm (position a) (position b) q| ≤ 16 * δ := fun a b => by
    obtain ⟨a₁, a₂⟩ := abs_position_le a
    obtain ⟨b₁, b₂⟩ := abs_position_le b
    rw [show edgeForm (position a) (position b) p - edgeForm (position a) (position b) q =
        ((position b).1 - (position a).1) * (p.2 - q.2) -
          ((position b).2 - (position a).2) * (p.1 - q.1) by simp only [edgeForm]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e₁ := mul_le_mul ((abs_sub (position b).1 (position a).1).trans (add_le_add b₁ a₁)) h₂
      (abs_nonneg _) (by norm_num)
    have e₂ := mul_le_mul ((abs_sub (position b).2 (position a).2).trans (add_le_add b₂ a₂)) h₁
      (abs_nonneg _) (by norm_num)
    linarith
  have hmin : ∀ {a b a' b' : ℝ}, |a - a'| ≤ 16 * δ → |b - b'| ≤ 16 * δ →
      |min a b - min a' b'| ≤ 16 * δ :=
    fun ha hb => (abs_min_sub_min_le_max _ _ _ _).trans (max_le ha hb)
  exact ⟨hmin (hmin (key _ _) (key _ _)) (hmin (key _ _) (key _ _)),
    hmin (hmin (key _ _) (key _ _)) (hmin (key _ _) (hmin (key _ _) (key _ _)))⟩

-- twenty barycentres against twenty-five edges
set_option maxHeartbeats 700000 in
/-- The barycentres of the faces are well inside or outside each quadrilateral. -/
theorem depths_face_centre (l : Fin 5) (j : Fin 4) :
    2 ≤ quadDepth l (∑ i : Fin 3, (1 / 3 : ℝ) • position (quad l (j.succAbove i))) ∧
      2 ≤ pentagonDepth (∑ i : Fin 3, (1 / 3 : ℝ) • position (quad l (j.succAbove i))) ∧
      ∀ i, 2 ≤ quadDepth i (∑ i : Fin 3, (1 / 3 : ℝ) • position (quad l (j.succAbove i))) ∨
        quadDepth i (∑ i : Fin 3, (1 / 3 : ℝ) • position (quad l (j.succAbove i))) ≤ -2 := by
  fin_cases l <;> fin_cases j <;>
    simp [quadDepth, pentagonDepth, sideForm, edgeForm, quad, position, Fin.sum_univ_three,
      Fin.forall_fin_succ, Fin.succAbove, Fin.lt_def] <;> norm_num

/-- The middle of a face is inside the pentagon, over the core of its quadrilateral and well
inside or outside each one, also after a small change. -/
theorem depths_near_face (l : Fin 5) {j : Fin 4} {v : ℝ × ℝ × ℝ} (h₀ : 0 ≤ bary v j)
    (hj : bary v j ≤ 1 / 400) (h : ∀ i ≠ j, |bary v i - 1 / 3| ≤ 1 / 250) :
    1 < quadDepth l (place l v) ∧ 1 < pentagonDepth (place l v) ∧
      ∀ i, 1 < quadDepth i (place l v) ∨ quadDepth i (place l v) < 0 := by
  set c : ℝ × ℝ := ∑ i : Fin 3, (1 / 3 : ℝ) • position (quad l (j.succAbove i))
  have e : place l v - c = bary v j • position (quad l j) +
      ∑ i : Fin 3, (bary v (j.succAbove i) - 1 / 3) • position (quad l (j.succAbove i)) := by
    simp only [c, place, sub_smul, Finset.sum_sub_distrib, Fin.sum_univ_succAbove _ j]
    abel
  have hb : ∀ a : Fin 4, |(position (quad l a)).1| ≤ 4 ∧ |(position (quad l a)).2| ≤ 4 :=
    fun a => abs_position_le _
  have hd : ∀ i : Fin 3, |bary v (j.succAbove i) - 1 / 3| ≤ 1 / 250 :=
    fun i => h _ (Fin.succAbove_ne j i)
  have hj' : |bary v j| ≤ 1 / 400 := by rwa [abs_of_nonneg h₀]
  have hm : ∀ {d x r : ℝ}, |d| ≤ r → |x| ≤ 4 → |d * x| ≤ r * 4 := fun hd hx => by
    rw [abs_mul]
    exact mul_le_mul hd hx (abs_nonneg _) ((abs_nonneg _).trans hd)
  have h₁ : |(place l v).1 - c.1| ≤ 29 / 500 := by
    rw [← Prod.fst_sub, e]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Fin.sum_univ_three]
    have a := abs_le.1 (hm hj' (hb j).1)
    have b := abs_le.1 (hm (hd 0) (hb (j.succAbove 0)).1)
    have c := abs_le.1 (hm (hd 1) (hb (j.succAbove 1)).1)
    have d := abs_le.1 (hm (hd 2) (hb (j.succAbove 2)).1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h₂ : |(place l v).2 - c.2| ≤ 29 / 500 := by
    rw [← Prod.snd_sub, e]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Fin.sum_univ_three]
    have a := abs_le.1 (hm hj' (hb j).2)
    have b := abs_le.1 (hm (hd 0) (hb (j.succAbove 0)).2)
    have c := abs_le.1 (hm (hd 1) (hb (j.succAbove 1)).2)
    have d := abs_le.1 (hm (hd 2) (hb (j.succAbove 2)).2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨q, p, qs⟩ := depths_face_centre l j
  have hq := fun i => abs_le.1 (abs_depth_sub_le i h₁ h₂).1
  have hp := abs_le.1 (abs_depth_sub_le l h₁ h₂).2
  refine ⟨by linarith [hq l], by linarith, fun i => (qs i).imp (fun _ => ?_) fun _ => ?_⟩ <;>
    linarith [hq i]

/-- **The middle of a face has room.** -/
theorem isRoom_near_face (l : Fin 5) {j : Fin 4} {v : ℝ × ℝ × ℝ} (h₀ : 0 < bary v j)
    (hj : bary v j ≤ 1 / 400) (h : ∀ i ≠ j, |bary v i - 1 / 3| ≤ 1 / 250) : IsRoom l v := by
  obtain ⟨hq, hp, hqs⟩ := depths_near_face l h₀.le hj h
  have hb : ∀ i ≠ j, 3 / 10 ≤ bary v i := fun i hi => by linarith [(abs_le.1 (h i hi)).1]
  refine ⟨fun i => ?_, hq, Or.inr ⟨⟨hp, hqs⟩, ?_⟩⟩
  · rcases eq_or_ne i j with rfl | hi
    exacts [h₀, by linarith [hb i hi]]
  rw [lowerDepth_eq, upperDepth_eq]
  have ex : v.1 = bary v 1 - bary v 3 := by simp [bary]
  have ey : v.2.1 = bary v 2 - bary v 0 := by simp [bary]
  rw [ex, ey]
  simp only [band]
  fin_cases j <;> simp at h₀ hj
  · exact Or.inl ⟨fun e => by linarith [hb 2 (by decide)],
      by linarith [le_min (hb 1 (by decide)) (hb 3 (by decide))]⟩
  · exact Or.inr ⟨fun e => by linarith [hb 3 (by decide)],
      by linarith [le_min (hb 0 (by decide)) (hb 2 (by decide))]⟩
  · exact Or.inl ⟨fun e => by linarith [hb 0 (by decide)],
      by linarith [le_min (hb 1 (by decide)) (hb 3 (by decide))]⟩
  · exact Or.inr ⟨fun e => by linarith [hb 1 (by decide)],
      by linarith [le_min (hb 0 (by decide)) (hb 2 (by decide))]⟩

/-- The straightened points of a piece have room. -/
theorem isRoom_straighten (l : Fin 5) {w : ℝ × ℝ × ℝ} (h : IsPiecePoint w) :
    IsRoom l (straighten 1 (quadSlope l) w) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨j, h₀, hj, h⟩
  · have e : straighten 1 (quadSlope l) w = w := straighten_eq_self fun j => by
      by_contra hne
      linarith [(shiftBy_ne_zero (c := 1) ⟨one_pos, le_rfl⟩ hne).1, h₁ j]
    rw [e]
    refine ⟨fun i => by linarith [h₁ i], ?_, Or.inl ⟨?_, ?_⟩⟩
    · have key : ∀ a, 1 < sideForm l a (place l w) := fun a => by
        rw [sideForm_place]
        have hne : a + 2 ≠ a + 3 := by revert a; decide
        have hc : 16 ≤ sideForm l a (position (quad l (a + 2))) ∧
            16 ≤ sideForm l a (position (quad l (a + 3))) := by
          fin_cases l <;> fin_cases a <;>
            simp [sideForm, edgeForm, quad, position] <;> norm_num
        nlinarith [h₂ _ _ hne, h₁ (a + 2), h₁ (a + 3)]
      simp only [quadDepth, lt_min_iff]
      exact ⟨⟨key 0, key 1⟩, key 2, key 3⟩
    all_goals
      simp only [lowerDepth_eq, upperDepth_eq, band]
      rw [← div_lt_iff₀' (by norm_num : (0 : ℝ) < 4)]
      exact lt_min (by linarith [h₁ 0, h₁ 1]) (by linarith [h₁ 2, h₁ 3])
  · have he := isSlope_quadSlope l
    have hb : ∀ i ≠ j, 1 / 800 ≤ bary w i := fun i hi => by rw [h i hi]; linarith
    rw [straighten_eq ⟨one_pos, le_rfl⟩ hb]
    refine isRoom_near_face l (j := j) ?_ ?_ fun i hi => ?_
    · rwa [bary_add_slide he.isScale]
    · rwa [bary_add_slide he.isScale]
    · have := abs_le.1 (abs_bary_shift_le he.isScale i j h₀.le)
      simp only [shiftBound, h i hi] at this
      exact abs_le.2 ⟨by linarith, by linarith⟩

include hτ in
/-- **A tetrahedron is smooth along the pieces.** -/
theorem eventually_contDiffAt_cellMap (l : Fin 5) {w : ℝ × ℝ × ℝ} (h : IsPiecePoint w) :
    ∀ᶠ q in 𝓝 w, ContDiffAt ℝ ∞ (cellMap τ l) q := by
  filter_upwards [(contDiff_straighten 1 _).continuous.continuousAt.eventually
    (isRoom_straighten l h).eventually] with q hq
  exact (contDiffAt_layerMap hτ hq).comp q (contDiff_straighten 1 _).contDiffAt

include hτ in
/-- **A tetrahedron keeps the orientation along the pieces.** -/
theorem det3_cellMap_pos (l : Fin 5) {w : ℝ × ℝ × ℝ} (h : IsPiecePoint w) :
    0 < det3 (fderiv ℝ (cellMap τ l) w (1, 0, 0)) (fderiv ℝ (cellMap τ l) w (0, 1, 0))
      (fderiv ℝ (cellMap τ l) w (0, 0, 1)) := by
  have hr := isRoom_straighten l h
  have hw : w ∈ solid := fun i => (h.mem_openTetrahedron i).le
  rw [show fderiv ℝ (cellMap τ l) w = (fderiv ℝ (layerMap τ l) (straighten 1 (quadSlope l) w)).comp
      (fderiv ℝ (straighten 1 (quadSlope l)) w) from
    fderiv_comp w ((contDiffAt_layerMap hτ hr).differentiableAt (by simp))
      ((contDiff_straighten 1 _).differentiable (by simp) w)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map]
  exact mul_pos (det3_layerMap_pos hτ hr) (det3_straighten_pos (isSlope_quadSlope l).isScale hw)

/-! ### The middles of the faces -/

/-- The point under a point near the middle of the face opposite `j`. -/
def facePlace (l : Fin 5) (j : Fin 4) (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ∑ i, (bary w (j.succAbove i) + bary w j / 3) • position (quad l (j.succAbove i))

/-- The level of the face opposite `j` at its middle. -/
def faceLevel (l : Fin 5) (j : Fin 4) : ℝ :=
  bif DualModel.isUpper j then upperLevel l (place l (leg j 1))
  else lowerLevel l (place l (leg j 1))

/-- The rate of the height at the depth below the face opposite `j`. -/
def faceRate (j : Fin 4) : ℝ :=
  bif DualModel.isUpper j then -rate else rate

/-- **Near the middle of a face a tetrahedron is affine.** -/
theorem eventually_cellMap_face (l : Fin 5) (j : Fin 4) :
    ∀ᶠ w in 𝓝 (leg j 1), w ∈ solid → cellMap τ l w =
      ((facePlace l j w).1, (facePlace l j w).2, faceLevel l j + faceRate j * (4 * bary w j)) := by
  have he := isSlope_quadSlope l
  set c := leg j 1
  have hc : bary c = Fin.insertNth (α := fun _ => ℝ) j 0 (fun _ => 1 / 3) :=
    TetraSystem.bary_leg_one j
  have hcj : bary c j = 0 := by rw [hc, Fin.insertNth_apply_same]
  have hci : ∀ i ≠ j, bary c i = 1 / 3 := fun i hi => by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [hc, Fin.insertNth_apply_succAbove]
  have hst : straighten 1 (quadSlope l) c = c := straighten_boundary hcj
  -- a neighbour inside has room, so the levels are constant at the middle
  obtain ⟨hqc, hPc, hQc⟩ := depths_near_face l (v := c) hcj.ge (by rw [hcj]; norm_num)
    fun i hi => by rw [hci i hi]; norm_num
  have hlev := eventually_levels_eq hPc hQc
  have hplace := ((continuous_place l).comp (contDiff_straighten 1 (quadSlope l)).continuous)
  have hlev' : ∀ᶠ w in 𝓝 c, ∀ i, lowerLevel i (place l (straighten 1 (quadSlope l) w)) =
      lowerLevel i (place l c) ∧ upperLevel i (place l (straighten 1 (quadSlope l) w)) =
      upperLevel i (place l c) :=
    (hplace.tendsto' c (place l c) (by simp [hst])).eventually hlev
  have hbox : ∀ᶠ w in 𝓝 c, bary w j < band / 80 ∧ ∀ i ≠ j, |bary w i - 1 / 3| < 1 / 100 := by
    refine ((continuous_bary j).continuousAt.eventually
      (gt_mem_nhds (show bary c j < band / 80 by rw [hcj]; norm_num [band]))).and (eventually_all.2 fun i => ?_)
    rcases eq_or_ne i j with rfl | hi
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · exact (((continuous_bary i).sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (show |bary c i - 1 / 3| < 1 / 100 by rw [hci i hi]; norm_num))).mono fun _ h _ => h
  filter_upwards [hlev', hbox, hplace.continuousAt.eventually
    ((continuous_quadDepth l).continuousAt.eventually
      (lt_mem_nhds (show 1 < quadDepth l _ by simpa [hst] using hqc)))] with w hl hb hq hw
  obtain ⟨hbj, hbi⟩ := hb
  -- in the coordinates of the face
  set u := bary w (j.succAbove 0) + bary w j / 3 - 1 / 3
  set u' := bary w (j.succAbove 1) + bary w j / 3 - 1 / 3
  set s := 4 * bary w j
  have hs := DualModel.sum_bary w
  rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_three] at hs
  have hin : w = TetraSystem.inward j u u' s := by
    rw [← DualModel.sum_bary_smul_vertex w,
      ← DualModel.sum_bary_smul_vertex (TetraSystem.inward j u u' s), DualModel.bary_inward]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • DualModel.vertex i) ?_
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
    · rw [Fin.insertNth_apply_same]; simp [s]
    · rw [Fin.insertNth_apply_succAbove]
      fin_cases m <;> simp [u, u', s] <;> linarith
  obtain ⟨a₀, a₀'⟩ := abs_lt.1 (hbi _ (Fin.succAbove_ne j 0))
  obtain ⟨a₁, a₁'⟩ := abs_lt.1 (hbi _ (Fin.succAbove_ne j 1))
  have hs0 : 0 ≤ s := mul_nonneg (by norm_num) (hw j)
  have hsle : |s| ≤ shiftBound / 2 := by
    rw [abs_of_nonneg hs0]
    simp only [s, band, shiftBound] at hbj ⊢
    linarith
  have hsb : s ≤ 1 / 1000000 := (le_abs_self s).trans (hsle.trans (by norm_num [shiftBound]))
  set v := straighten 1 (quadSlope l) w with hv
  have hv' : v = along (quadSlope l) (TetraSystem.inward j u u' 0) (s * rise (quadSlope l) j) := by
    rw [hv, hin, straighten_inward (e := quadSlope l) ⟨one_pos, le_rfl⟩ j (by rwa [one_mul])
      (abs_le.2 ⟨by simp only [u]; linarith [hw j], by simp only [u]; linarith⟩)
      (abs_le.2 ⟨by simp only [u']; linarith [hw j], by simp only [u']; linarith⟩)]
    rfl
  have hpl : place l v = facePlace l j w := by
    rw [hv', place_along, place, DualModel.bary_inward, Fin.sum_univ_succAbove _ j,
      Fin.insertNth_apply_same, facePlace]
    simp only [zero_div, sub_zero, zero_smul, zero_add, Fin.insertNth_apply_succAbove]
    refine Finset.sum_congr rfl fun m _ => congrArg (· • position (quad l (j.succAbove m))) ?_
    fin_cases m <;> simp [u, u']
    linarith
  have hsolid : v ∈ solid := straighten_mem he.isScale hw
  have hvj : bary v j = bary w j := by
    rw [hv, straighten_eq (e := quadSlope l) ⟨one_pos, le_rfl⟩ (j := j) fun i hi => ?_,
      bary_add_slide he.isScale]
    linarith [(abs_lt.1 (hbi i hi)).1]
  have hvi : ∀ i ≠ j, 1 / 4 ≤ bary v i := fun i hi => by
    rw [hv, straighten_eq (e := quadSlope l) ⟨one_pos, le_rfl⟩ (j := j)
      fun m hm => by linarith [(abs_lt.1 (hbi m hm)).1]]
    have := abs_le.1 (abs_bary_shift_le he.isScale i j (hw j))
    simp only [shiftBound] at this
    linarith [(abs_lt.1 (hbi i hi)).1]
  obtain ⟨-, -, m₂⟩ := middleLevel_mem (l := l) (p := place l v) hq.le
  refine Prod.ext (congrArg Prod.fst hpl :) (Prod.ext (congrArg Prod.snd hpl :) ?_)
  show fibreHeight τ l v = _
  rw [fibreHeight, faceLevel, faceRate]
  simp only [band] at hbj
  have hj4 := (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
  cases hu : DualModel.isUpper j
  · have hA : lowerDepth v = s := by
      rw [lowerDepth_eq]
      obtain rfl | rfl | rfl | rfl := hj4 <;> simp [DualModel.isUpper] at hu ⊢
      · rw [min_eq_left (by rw [hvj]; linarith [hvi 2 (by decide)]), hvj]
      · rw [min_eq_right (by rw [hvj]; linarith [hvi 0 (by decide)]), hvj]
    have hB : band ≤ upperDepth v := by
      rw [upperDepth_eq]
      simp only [band]
      obtain rfl | rfl | rfl | rfl := hj4 <;> simp [DualModel.isUpper] at hu ⊢ <;>
        linarith [le_min (hvi 1 (by decide)) (hvi 3 (by decide))]
    have hh : lensHeight band v ≤ cuff :=
      (lensHeight_cuffs band_pos hsolid).1 (by simp only [hA, s, band]; linarith) hB
    rw [layerHeight_lower hh, gapRate_eq m₂, hA, (hl l).1]
    simp [s, c]
  · have hB : upperDepth v = s := by
      rw [upperDepth_eq]
      obtain rfl | rfl | rfl | rfl := hj4 <;> simp [DualModel.isUpper] at hu ⊢
      · rw [min_eq_left (by rw [hvj]; linarith [hvi 3 (by decide)]), hvj]
      · rw [min_eq_right (by rw [hvj]; linarith [hvi 1 (by decide)]), hvj]
    have hA : band ≤ lowerDepth v := by
      rw [lowerDepth_eq]
      simp only [band]
      obtain rfl | rfl | rfl | rfl := hj4 <;> simp [DualModel.isUpper] at hu ⊢ <;>
        linarith [le_min (hvi 0 (by decide)) (hvi 2 (by decide))]
    have hh : 1 - cuff ≤ lensHeight band v :=
      (lensHeight_cuffs band_pos hsolid).2 (by simp only [hB, s, band]; linarith) hA
    rw [layerHeight_upper hh, gapRate_eq m₂, hB, (hl l).2]
    simp [s, c]
    ring

end DefectTQFT.MoveBall

end
