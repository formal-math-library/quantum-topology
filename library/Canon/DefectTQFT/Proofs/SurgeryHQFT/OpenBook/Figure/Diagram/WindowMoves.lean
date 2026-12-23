/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.FlipPlan
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpiderLegs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Windows

/-!
# The moves of all spiders at once

The frame of a window reads a direction of the model by the depth, across and height rows of the
corners of its flip.  So where the flip has the rows of the table, four shears take it through
them, with the heights in the units of the window.

If at no flip the end of a leg is as deep as the middle, then with nearly unstraightened legs,
small ranges and small corners the moves of the spiders of all flips keep the straight picture in
their windows.

## Main definitions

* `Cell.windowFrame`, `Cell.windowMove`: the frame of a window and the move of its spider.
* `Cell.IsTabled`: a flip has the rows of a flip of the table.

## Main results

* `Cell.windowFrame_slot`, `Cell.exists_windowGains`: the rows of a window and their shears.
* `Cell.legEnd_im_sub`: the depth of the end of a leg about the middle is read by the depth form.
* `Cell.exists_windowBounds`: the bounds for all windows.
-/

open Set Function RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary vertex)
open MoveBall (solid)

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

/-- **The depth of the end of a leg about the middle of its window** is a third of the depth form
at the direction of the leg. -/
theorem legEnd_im_sub (k : Fin l.length) (j : Fin 4) :
    (legEnd hr k j).im - (place (quadCorner hr k) 0).im =
      -dot3 (depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex))
        (-vertex j) / 3 := by
  set q := position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex
  have hend : legEnd hr k j = ∑ i, bary (DualModel.leg j 1) i • q i := by
    rw [legEnd, place, ← Equiv.sum_comp l[k.1].order fun i => bary (DualModel.leg j 1) i • q i]
    exact Finset.sum_congr rfl fun a _ => by rw [bary_slot]; rfl
  have hmid : place (quadCorner hr k) 0 = (1 / 4 : ℝ) • ∑ i, q i := by
    rw [← Equiv.sum_comp l[k.1].order q, place, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    fin_cases a <;> simp [bary, quadCorner, flipCorner, q]
  have hb : ∀ i, bary (DualModel.leg j 1) i = if i = j then 0 else 1 / 3 := fun i => by
    rw [TetraSystem.bary_leg_one]
    rcases Fin.eq_self_or_eq_succAbove j i with h | ⟨m, h⟩ <;> simp [h, Fin.succAbove_ne]
  rw [hend, hmid, depthForm, show -vertex j = (-1 : ℝ) • vertex j by simp, dot3_vertexForm]
  simp only [hb]
  fin_cases j <;> simp [Fin.sum_univ_four, MoveBall.baryRate, bary, vertex] <;> ring

theorem legEnd_im_ne {k : Fin l.length} {j : Fin 4}
    (h : dot3 (depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex))
      (-vertex j) ≠ 0) :
    (legEnd hr k j).im ≠ (place (quadCorner hr k) 0).im := fun e => h (by
  linarith [legEnd_im_sub hr k j])

/-- The data of the move of the spider of a flip in its window. -/
structure IsWindowMove (k : Fin l.length) (μ : Fin 4 → ℝ) (B : Coordinates.SpiderMove) :
    Prop extends B.IsFit where
  origin_eq : B.origin = toSpace (place (quadCorner hr k) 0) (windowTime l.length k 0)
  frame_apply : ∀ u, Coordinates.screenFrame B.origin
    (toSpace (place (quadCorner hr k) u) (windowTime l.length k u)) = B.frame u
  shift_eq : B.shift = windowShift hr k μ
  height_eq : B.height = MoveBall.rate / (12 * l.length)

/-- **The frame of a window**: its model along the axes of the screen about its middle. -/
def windowFrame (k : Fin l.length) : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  (Coordinates.exists_windowFrame (linearIndependent_quadCorner hr k) k.pos k.1).choose

theorem screenFrame_window (k : Fin l.length) (u : ℝ × ℝ × ℝ) :
    Coordinates.screenFrame (toSpace (place (quadCorner hr k) 0) (windowTime l.length k 0))
      (toSpace (place (quadCorner hr k) u) (windowTime l.length k u)) = windowFrame hr k u :=
  (Coordinates.exists_windowFrame (linearIndependent_quadCorner hr k) k.pos k.1).choose_spec u

/-- The reordered height is minus the height row. -/
theorem slot_snd_snd (σ : Equiv.Perm (Fin 4)) (v : ℝ × ℝ × ℝ) :
    (slot σ v).2.2 = -dot3 (heightForm σ) v := by
  rw [dot3_heightForm σ 0 v, fderiv_slot]
  simp [slot, Fin.sum_univ_four, MoveBall.baryRate, vertex]
  ring

/-- **The frame reads by the rows of the flip**: the depth and the place across of its corners
and its height, in the units of the window. -/
theorem windowFrame_slot (k : Fin l.length) (v : ℝ × ℝ × ℝ) :
    windowFrame hr k (slot l[k.1].order v) =
      ScreenShear.read (depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex))
        (acrossForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex))
        ((MoveBall.rate / (4 * l.length)) • heightForm l[k.1].order) v := by
  set q := position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex
  have hsum : ∀ u, place (quadCorner hr k) (slot l[k.1].order u) = ∑ i, bary u i • q i :=
    fun u => by
    rw [place, ← Equiv.sum_comp l[k.1].order fun i => bary u i • q i]
    exact Finset.sum_congr rfl fun a _ => by rw [bary_slot]; rfl
  have hb : ∀ b, bary (0 : ℝ × ℝ × ℝ) b = 1 / 4 := fun b => by fin_cases b <;> simp [bary]
  have h0 : slot l[k.1].order 0 = 0 :=
    DualModel.bary_injective (funext fun a => by simp only [bary_slot, hb])
  have hd : dot3 ((MoveBall.rate / (4 * (l.length : ℝ))) • heightForm l[k.1].order) v =
      MoveBall.rate / (4 * l.length) * dot3 (heightForm l[k.1].order) v := by
    simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hmid : place (quadCorner hr k) 0 = ∑ i, bary (0 : ℝ × ℝ × ℝ) i • q i := by
    conv_lhs => rw [← h0]
    exact hsum 0
  rw [← screenFrame_window, ScreenShear.read, dot3_depthForm, dot3_acrossForm, hd,
    show dot3 (heightForm l[k.1].order) v = -(slot l[k.1].order v).2.2 by
      rw [slot_snd_snd, neg_neg]]
  simp only [Coordinates.screenFrame, toSpace, windowTime, hsum, hmid]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Fin.sum_univ_four, MoveBall.baryRate, bary] <;> ring

/-- **The move of a spider** with given shifts, shears and parameters. -/
def windowMove (k : Fin l.length) (μ : Fin 4 → ℝ) (g : ℕ → ℝ × ℝ) (P ξ lam κ : ℝ) :
    Coordinates.SpiderMove where
  origin := toSpace (place (quadCorner hr k) 0) (windowTime l.length k 0)
  frame := windowFrame hr k
  forms := g
  ratio := P
  range := ξ
  factor := lam
  shift := windowShift hr k μ
  height := MoveBall.rate / (12 * l.length)
  corner := κ

theorem isWindowMove_windowMove (k : Fin l.length) (μ : Fin 4 → ℝ) (g : ℕ → ℝ × ℝ)
    {P ξ lam κ : ℝ} (hP : 1 ≤ P) (hξ : 0 < ξ) (hlam : lam ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 6) : IsWindowMove hr k μ (windowMove hr k μ g P ξ lam κ) where
  one_le_ratio := hP
  range_pos := hξ
  factor_mem := hlam
  height_pos :=
    div_pos (by norm_num [MoveBall.rate]) (mul_pos (by norm_num) (Nat.cast_pos.2 k.pos))
  corner_pos := hκ
  corner_le := hκ'
  origin_eq := rfl
  frame_apply := screenFrame_window hr k
  shift_eq := rfl
  height_eq := rfl

/-- **The flip has the rows of a flip of the table**: its sign and height, depths that keep the
rows on their sides and vanish along no leg. -/
structure IsTabled (k : Fin l.length) (kk : Fin 9) (back : Bool) : Prop where
  positive_eq : l[k.1].positive = (planFlip kk back).positive
  height_eq : heightForm l[k.1].order = realRow kk back 0
  rowDet_pos : ∀ t < 4, 0 < outward (planFlip kk back).positive * ScreenShear.rowDet
    (depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex)) (realRow kk back) t
  depth_ne : ∀ j, dot3 (depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex))
    (-vertex j) ≠ 0

/-- **The shears of a window**: they give the frame the rows of the table, up to positive
factors. -/
theorem exists_windowGains {k : Fin l.length} {kk : Fin 9} {back : Bool}
    (h : IsTabled hr k kk back) :
    ∃ g : ℕ → ℝ × ℝ, ∃ ν : ℕ → ℝ, (∀ t ≤ 4, 0 < ν t) ∧ ∀ v, ∀ t < 4,
      ScreenShear.kept t (ScreenShear.state g (windowFrame hr k (slot l[k.1].order v)) t) =
        ν t * dot3 (realRow kk back t) v ∧
      ScreenShear.moved t (ScreenShear.state g (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
        ν (t + 1) * dot3 (realRow kk back (t + 1)) v ∧
      ScreenShear.moved (t + 1)
          (ScreenShear.state g (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
        ν t * dot3 (realRow kk back t) v := by
  set q := position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex
  set c := MoveBall.rate / (4 * (l.length : ℝ)) with hcdef
  have hc : 0 < c :=
    div_pos (by norm_num [MoveBall.rate]) (mul_pos (by norm_num) (Nat.cast_pos.2 k.pos))
  set R : ℕ → ℝ × ℝ × ℝ := fun t => if t = 0 then c • realRow kk back 0 else realRow kk back t
  have hD := outward_mul_det3_forms (hr.valid k.isLt) (hr.isStage_end k.isLt.le)
  rw [h.height_eq, h.positive_eq] at hD
  set o := outward (planFlip kk back).positive
  have key : ∀ t < 4, 0 < ScreenShear.rowDet (depthForm q) (realRow kk back) t *
      det3 (depthForm q) (acrossForm q) (realRow kk back 0) := fun t ht =>
    pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos (h.rowDet_pos t ht) hD)
      (by ring : _ = ScreenShear.rowDet (depthForm q) (realRow kk back) t *
        det3 (depthForm q) (acrossForm q) (realRow kk back 0) * (o * o))) (mul_self_nonneg _)
  obtain ⟨g, ν, hν₀, hν, e⟩ := ScreenShear.exists_gains (depthForm q) (acrossForm q) R
      fun t ht => by
    have hlin : det3 (depthForm q) (acrossForm q) (R 0) =
        c * det3 (depthForm q) (acrossForm q) (realRow kk back 0) := by
      simp [R, det3]
      ring
    have hrow : ScreenShear.rowDet (depthForm q) R t = (if t = 0 then c else 1) *
        ScreenShear.rowDet (depthForm q) (realRow kk back) t := by
      rcases eq_or_ne t 0 with rfl | h0
      · simp [R, ScreenShear.rowDet, det3]
        ring
      · simp [R, h0, ScreenShear.rowDet]
    rw [hlin, hrow]
    have := mul_pos (mul_pos hc (show (0 : ℝ) < if t = 0 then c else 1 by
      split_ifs <;> linarith)) (key t ht)
    linarith
  refine ⟨g, update ν 0 c, fun t ht => ?_, fun v t ht => ?_⟩
  · rcases eq_or_ne t 0 with rfl | h0
    · simpa using hc
    · simpa [h0] using hν t ht
  have hv : windowFrame hr k (slot l[k.1].order v) =
      ScreenShear.read (depthForm q) (acrossForm q) (R 0) v := by
    simp only [R, if_pos]
    rw [← h.height_eq]
    exact windowFrame_slot hr k v
  rw [hv]
  obtain ⟨e₁, e₂, e₃⟩ := e v t ht
  rw [e₁, e₂, e₃]
  rcases eq_or_ne t 0 with rfl | h0
  · simp [R, hν₀, dot3]
    ring
  · simp [R, h0]

/-- **The lines of the legs**: by the rays, the frame reads the middle of the face opposite the
corner of each ray. -/
theorem windowFrame_leg (k : Fin l.length) (i : Fin 4) :
    windowFrame hr k (DualModel.leg i 1) =
      ScreenShear.read (depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex))
        (acrossForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex))
        ((MoveBall.rate / (4 * l.length)) • heightForm l[k.1].order)
        (DualModel.leg (l[k.1].order i) 1) := by
  rw [← windowFrame_slot, slot_leg_one, Equiv.symm_apply_apply]

/-- The end of a leg in the frame, at the time of the end of its ray. -/
theorem screenFrame_legEnd (k : Fin l.length) (i : Fin 4) :
    Coordinates.screenFrame (toSpace (place (quadCorner hr k) 0) (windowTime l.length k 0))
        (toSpace (legEnd hr k (l[k.1].order i)) (windowTime l.length k (DualModel.leg i 1))) =
      windowFrame hr k (DualModel.leg i 1) := by
  rw [legEnd, slot_leg_one, Equiv.symm_apply_apply]
  exact screenFrame_window hr k _

/-- The sheared lines have the values of the table. -/
theorem dot3_realRow_leg (kk : Fin 9) (back : Bool) (t : ℕ) (j : Fin 4) :
    dot3 (realRow kk back t) (DualModel.leg j 1) = planValue kk back t j / 3 := by
  rw [← dot3_realRow, MoveBall.leg_one_eq]
  simp only [dot3, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
  ring

variable {μ : Fin l.length → Fin 4 → ℝ}

/-- **The bounds for all windows.** -/
theorem exists_windowBounds (hμ : ∀ k j, μ k j ≤ 1 / 2) (hsum : ∀ k, ∑ j, μ k j = 1)
    (hdepth : ∀ k j, (legEnd hr k j).im ≠ (place (quadCorner hr k) 0).im) :
    ∃ η > 0, ∃ ε > 0, ∀ S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ j, ∀ w ∈ solid, S j w ∈ solid) → (∀ j, ∀ w ∈ solid, ‖S j w - w‖ ≤ η) → ∀ k,
        windowPart hr S k ⊆ windowRoom hr k (1 / 10) ∧
        ∀ B : Coordinates.SpiderMove, IsWindowMove hr k (μ k) B → B.range < ε → B.corner < ε →
          ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ windowPart hr S k,
            B.apply r p ∈ windowRoom hr k (1 / 20) ∨ p ∈ B.still := by
  choose η hη ε hε hbound using fun k =>
    exists_windowBound hr k (hμ k) (hsum k) (hdepth k) (screenFrame_window hr k)
  obtain ⟨η', hη', hηle⟩ : ∃ x > 0, ∀ k, x ≤ η k := by
    obtain ⟨x, hx⟩ := Finite.exists_le (fun k => (η k)⁻¹)
    refine ⟨(max 1 x)⁻¹, by positivity, fun k => ?_⟩
    rw [inv_le_comm₀ (by positivity) (hη k)]
    exact (hx k).trans (le_max_right _ _)
  obtain ⟨ε', hε', hεle⟩ : ∃ x > 0, ∀ k, x ≤ ε k := by
    obtain ⟨x, hx⟩ := Finite.exists_le (fun k => (ε k)⁻¹)
    refine ⟨(max 1 x)⁻¹, by positivity, fun k => ?_⟩
    rw [inv_le_comm₀ (by positivity) (hε k)]
    exact (hx k).trans (le_max_right _ _)
  refine ⟨η', hη', ε', hε', fun S hmem hclose k => ?_⟩
  obtain ⟨hsub, hmove⟩ := hbound k S hmem fun w hw => (hclose k w hw).trans (hηle k)
  refine ⟨hsub, fun B hB h₁ h₂ => hmove B hB.toIsFit hB.origin_eq ?_ hB.shift_eq hB.height_eq
    (h₁.trans_le (hεle k)) (h₂.trans_le (hεle k))⟩
  ext1
  funext u
  rw [← hB.frame_apply u, hB.origin_eq, screenFrame_window]

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
