/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimPattern
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.LowerSheet
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.NearHalf
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Weight

/-!
# The degrees of the sides of the triangles on the boxes

On the viewer's side both copies of the rectangle of a coupon run in the upper halves of the boxes,
so the side from the bottom of a coupon to the left end of a slit has the degree of the curves in
these halves to the base point of the arc.  The side over a slit and the side under it go round the
middle of the arc on its two sides, so they differ by its meridian.

## Main results

* `FieldTheoryResults.CutExterior.cellSide_gap`: the cut below a slit is a side of the triangle under it.
* `FurtherProofs.HQFTComparison.deg_legSide`: to the left end of a slit.
* `FurtherProofs.HQFTComparison.deg_upperHole`: over the slit.
-/

open Set Complex FieldTheoryResults.SurgeryHQFT
open DefectTQFT DefectTQFT.TetraSystem
open DefectTQFT.SurgeryHQFT.OpenBook hiding box
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.PinchCollar (Segment)
open scoped unitInterval

universe w'

noncomputable section

namespace FieldTheoryResults.CutExterior

/-! ### Middles and sides on the rectangle -/

/-- The middles of the sides at the first corner are those of the opposite corners. -/
theorem edgeMiddle_eq_map_succAbove :
    edgeMiddle (0 : Fin 3) 1 = stdSimplex.map (2 : Fin 3).succAbove stdSimplex.barycenter ∧
    edgeMiddle (0 : Fin 3) 2 = stdSimplex.map (1 : Fin 3).succAbove stdSimplex.barycenter := by
  refine ⟨?_, ?_⟩ <;>
    exact congrArg (fun g => stdSimplex.map g stdSimplex.barycenter)
      (funext fun i => by fin_cases i <;> rfl)

/-- The point of a side of a slit at a part of the way from its left end. -/
theorem stdFace_edgeCurve_slit {r : ℕ} (hr : 0 < r) (j : Fin r) (s : I) (κ : Bool) :
    (stdFace hr (cellTriangle j (bif κ then 1 else 2))
      (edgeCurve (bif κ then 0 else 1) (bif κ then 1 else 2) s) : ℂ) =
        (j : ℕ) + slitOffset κ (stdSimplexHomeomorphUnitInterval.symm s) := by
  cases κ
  · exact (congrArg (fun q => (stdFace hr (cellTriangle j 2) q : ℂ))
      (congrArg (fun g => stdSimplex.map g (stdSimplexHomeomorphUnitInterval.symm s))
        (funext fun i => by fin_cases i <;> rfl))).trans
      (coe_stdFace_slit hr j false _ rfl _)
  · exact (congrArg (fun q => (stdFace hr (cellTriangle j 1) q : ℂ))
      (congrArg (fun g => stdSimplex.map g (stdSimplexHomeomorphUnitInterval.symm s))
        (funext fun i => by fin_cases i <;> rfl))).trans
      (coe_stdFace_slit hr j true _ rfl _)

/-- The offsets over a slit are over it or left of it, those under it under it or right of it. -/
theorem slitOffset_side (κ : Bool) (u : stdSimplex ℝ (Fin 2)) :
    bif κ then 0 < (slitOffset κ u).im ∨ (slitOffset κ u).re < 0
    else (slitOffset κ u).im < 0 ∨ 0 < (slitOffset κ u).re := by
  have hn := norm_slitOffset κ u
  set x := (u 1 - u 0) / 20 with hx
  have hy : 0 ≤ Model.chord x := Real.sqrt_nonneg _
  have e : (slitOffset κ u).re * 10001 = 9999 * x -
        200 * (bif κ then Model.chord x else -Model.chord x) ∧
      (slitOffset κ u).im * 10001 = 200 * x +
        9999 * (bif κ then Model.chord x else -Model.chord x) := by
    constructor <;>
      simp only [slitOffset, ← hx, Model.slitDir, Complex.mul_re, Complex.mul_im] <;> ring
  cases κ <;> simp only [cond_true, cond_false] at e ⊢
  · rcases lt_or_ge (slitOffset false u).im 0 with h | h
    · exact Or.inl h
    refine Or.inr ?_
    by_contra hre
    push Not at hre
    have : (slitOffset false u).re = 0 := by linarith
    have : (slitOffset false u).im = 0 := by linarith
    rw [Complex.norm_def, Complex.normSq_apply] at hn
    simp [*] at hn
  · rcases lt_or_ge 0 (slitOffset true u).im with h | h
    · exact Or.inl h
    refine Or.inr ?_
    by_contra hre
    push Not at hre
    have : (slitOffset true u).re = 0 := by linarith
    have : (slitOffset true u).im = 0 := by linarith
    rw [Complex.norm_def, Complex.normSq_apply] at hn
    simp [*] at hn

/-- **The side from the bottom to the left end of a slit is on the viewer's side.** -/
theorem im_stdFace_leg {r : ℕ} (hr : 0 < r) (j : Fin r) (s : I) :
    (stdFace hr (cellTriangle j 2) (edgeCurve 0 1 s) : ℂ).im < 0 := by
  set S := wholeSegment hr
  set y : page r := (turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
    (cellTriangle j 2 : Fin (4 * (r + 1))) (edgeCurve 0 1 s)
  have hy : (y : ℂ).im < 0 := by
    have e : y = (bookSchedule ([] : List (Fin (r - 1) × Bool))).tri 0
        (number r (.inl (j, false))) (edgeCurve 0 1 s) :=
      congrFun (congrArg DFunLike.coe (turnedLayering_of_notGap _ fun g c e => by
        have := (number r).injective e
        cases c <;> simp [cellIndex] at this).1) _
    rw [e]
    exact im_rowPath_leg ([] : List (Fin (r - 1) × Bool)) j s
  have hf : (Model.flatten r y).im < 0 := by
    by_contra h
    push Not at h
    obtain ⟨c, e, hc⟩ := exists_im_straighten (n := r) (Model.flatten r y)
    rw [Model.straighten_flatten] at e
    rcases h.eq_or_lt with h | h
    · rw [← h, mul_zero] at e
      linarith
    · nlinarith [hc h.ne']
  obtain ⟨h₀, h₁⟩ := S.core_mem
  have hfac := (PinchCollar.radialFactor_mem S.isSize_rect S.isSize_gauge
    (fun _ => S.gauge_lt_rect) h₀ h₁ (S.coord y) (s := 1) ⟨zero_le_one, le_rfl⟩).1
  obtain ⟨c, e, hc⟩ := exists_im_straighten (n := r) ((S.centre : ℂ) +
    PinchCollar.radialPush S.core S.rect S.gauge 1 (S.coord y))
  have key : ((S.centre : ℂ) +
      PinchCollar.radialPush S.core S.rect S.gauge 1 (S.coord y)).im < 0 := by
    simp only [PinchCollar.radialPush, Segment.coord, Complex.add_im, Complex.ofReal_im, zero_add,
      Complex.smul_im, smul_eq_mul, Complex.sub_im, sub_zero]
    exact mul_neg_of_pos_of_neg hfac hf
  show (Model.straighten r _).im < 0
  rw [e]
  exact mul_neg_of_pos_of_neg (hc key.ne) key

/-! ### Middles on the boxes -/

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- **The cut below a slit is the side from the bottom to the right end of the triangle under
it.** -/
theorem cellSide_gap (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.size c)) :
    cellSide Γ c b j 3 0 1 = cellSide Γ c b j 2 0 2 := by
  obtain ⟨e₀₁, e₀₂⟩ := edgeMiddle_eq_map_succAbove
  have key := sheetPoint_edge Γ ((⟨c, (j, .inr true), b⟩ : SheetCell Γ), (2 : Fin 3))
    stdSimplex.barycenter
  rw [sheetMate_of_some Γ (x := ⟨c, (j, .inr true), b⟩) (p := 2)
    (y := (((j, .inl false), b), 1)) (by simp [Segment.glueEdge])] at key
  have e : ∀ m q, (stdFace (Γ.size_pos c) (cellTriangle j m) q : ℂ) =
      sheetPlace Γ ⟨c, (j, cellKind m), b⟩ q := fun m q =>
    congrArg (fun i => (stdFace (Γ.size_pos c) i q : ℂ))
      (cellStd_cellKind (Γ.size_pos c) j m).symm
  show rimPoint Γ c b _ = rimPoint Γ c b _
  rw [e, e, e₀₁, e₀₂]
  exact key

end FieldTheoryResults.CutExterior

namespace FurtherProofs.HQFTComparison

open FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT.SurgeryHQFT (PathDegree)

/-! ### The viewer's half of a rectangle -/

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- **The sheets over the viewer's half are off the graph.** -/
theorem sheet_mem_supportCompl (c : Fin Γ.coupons) (b : Bool) {z : ℂ}
    (hz : z ∈ nearHalf (Γ.size c)) : rimPoint Γ c b z ∈ Γ.supportᶜ := by
  by_cases h : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖
  · obtain ⟨p, hp, e⟩ := rimPoint_mem_couponUpper Γ c (b := b) hz.1 hz.2 h
    exact e ▸ coupon_upperBox_notMem Γ c hp
  · push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨p, hp, e⟩ := rimPoint_mem_arcUpper Γ c (b := b) j hz.1 hz.2 hj.le
    exact e ▸ arc_upperBox_notMem Γ _ hp

variable {G : Type w'} [Group G] (ν : PathDegree (↥Γ.supportᶜ) G)

/-- **From the bottom of a coupon to the left end of a slit**, on either sheet: curves in the
upper halves of the boxes to the crossing of the port and on to the base point of the arc. -/
theorem deg_legSide (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.size c)) {u e i : ↥Γ.supportᶜ}
    (q : Path u e) (hu : u = Γ.couponBase c)
    (he : (e : W.W) = rimVertex Γ (.inr (sideArc Γ c b j, false)))
    (hq : ∀ s, (q s : W.W) = rimSheet Γ c b
      (stdFace (Γ.size_pos c) (cellTriangle j 2) (edgeCurve 0 1 s)))
    (hi : (i : W.W) = Γ.arc (sideArc Γ c b j) (1 / 2, 1 / 2 + sheetSign b / 2, 1))
    (l : Path (Γ.couponBase c) i) (hl : ∀ t, (l t : W.W) ∈ Γ.coupon c '' upperBox)
    (m : Path i (Γ.arcBase (sideArc Γ c b j)))
    (hm : ∀ t, (m t : W.W) ∈ Γ.arc (sideArc Γ c b j) '' upperBox) :
    ν.deg q * ν.deg (rimCurve Γ (.inr (sideArc Γ c b j, false))) = ν.deg l * ν.deg m := by
  subst hu
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  let F : C(nearHalf (Γ.size c), ↥Γ.supportᶜ) :=
    ⟨fun z => ⟨rimPoint Γ c b z, sheet_mem_supportCompl Γ c b z.2⟩,
    ((continuousOn_rimPoint Γ c b).comp_continuous continuous_subtype_val fun z => z.2.1
      ).subtype_mk _⟩
  let γ : C(I, nearHalf (Γ.size c)) := ⟨fun s => ⟨_, (stdFace (Γ.size_pos c) (cellTriangle j 2)
      (edgeCurve 0 1 s)).2, im_stdFace_leg (Γ.size_pos c) j s⟩, Continuous.subtype_mk
      (continuous_subtype_val.comp ((stdFace (Γ.size_pos c) (cellTriangle j 2)).continuous.comp
        (edgeCurve (0 : Fin 3) 1).continuous)) _⟩
  obtain ⟨⟨U, -, hU, hs, hi₁, -⟩, U', -, hU', hs', hi₂, -⟩ :=
    And.intro (Γ.isBoxEmbedding_coupon c) (Γ.isBoxEmbedding_arc (sideArc Γ c b j))
  rw [← ν.deg_eq_of_apply_eq ((rimCurve Γ (.inr (sideArc Γ c b j, false))).cast
    (Subtype.ext he) rfl) (rimCurve Γ (.inr (sideArc Γ c b j, false))) fun _ => rfl]
  refine deg_nearHalf ν j (F := F) (hs.continuousOn.mono hU) (hi₁.mono hU)
    (fun _ => coupon_upperBox_notMem Γ c) (hs'.continuousOn.mono hU') (hi₂.mono hU')
    (fun _ => arc_upperBox_notMem Γ _) (fun z => rimPoint_mem_couponUpper Γ c z.2.1 z.2.2)
    (fun z => rimPoint_mem_arcUpper Γ c j z.2.1 z.2.2) γ ?_ ?_ q (fun s => Subtype.ext (hq s))
    (fun z hz => Subtype.ext ?_) l hl m hm _ fun t => ?_
  · exact (congrArg (fun y => (stdFace (Γ.size_pos c) (cellTriangle j 2) y : ℂ))
      (Path.source _)).trans (coe_stdFace_vertex (Γ.size_pos c) j 2 0)
  · exact (congrArg (fun y => (stdFace (Γ.size_pos c) (cellTriangle j 2) y : ℂ))
      (Path.target _)).trans (coe_stdFace_vertex (Γ.size_pos c) j 2 1)
  · have hn : ‖((-(9 / 160) : ℝ) : ℂ) * Complex.I‖ = 9 / 160 := by simp
    have hsq : squared (((-(9 / 160) : ℝ) : ℂ) * Complex.I) = ⟨0, -(1 / 8)⟩ := by
      apply Complex.ext <;> norm_num [squared]
    show rimPoint Γ c b z = _
    rw [hz, rimPoint_of_tube Γ c b (j := j) (by rw [add_sub_cancel_left, hn, hw]; norm_num),
      add_sub_cancel_left, tubeBox, hsq, hn, hi]
    refine congrArg (Γ.arc (sideArc Γ c b j)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> norm_num [hw]
    ring
  · exact mem_image_of_mem _ (boxMix_mem_upperBox ⟨endBox_mem false, by norm_num [endBox]⟩
      (q := (1 / 2, 1, 1)) ⟨⟨by norm_num, by norm_num, by norm_num⟩, one_pos⟩ t)

/-! ### Round the middle of an arc -/

/-- **The halves of a slit are on the two sides of the middle** of the box of the arc. -/
theorem slit_mem_sidedBox (b d : Bool) (u : stdSimplex ℝ (Fin 2)) {T : Set ℝ} {t : ℝ} (ht : t ∈ T)
    (ht' : t ∈ Icc (0 : ℝ) 1) : ((tubeBox b (slitOffset d u)).1, t,
      (tubeBox b (slitOffset d u)).2.2) ∈ sidedBox T (!d) := by
  set o := slitOffset d u
  have hn : ‖o‖ = 1 / 20 := norm_slitOffset d u
  have hb := tubeBox_mem b hn.ge (by rw [hn]; norm_num [stripWidth])
  have hpos : 0 < 1 / (8 * max |o.re| |o.im|) := by
    have := maxPart_pos (o := o) fun e => by simp [e] at hn
    positivity
  refine ⟨⟨hb.1, ht', hb.2.2⟩, ?_⟩
  have hside : bif d then 0 < o.im ∨ o.re < 0 else o.im < 0 ∨ 0 < o.re := slitOffset_side d u
  simp only [tubeBox, squared, smul_re, smul_im, smul_eq_mul]
  cases d
  · refine hside.imp (fun h => ?_) fun h => ⟨?_, ht⟩
    · linarith [mul_neg_of_pos_of_neg hpos h]
    · show _ < _
      linarith [mul_pos hpos h]
  · refine hside.imp (fun h => ?_) fun h => ⟨?_, ht⟩
    · linarith [mul_pos hpos h]
    · show _ < _
      linarith [mul_neg_of_pos_of_neg hpos h]

/-- **Over the slit and back under it is the meridian**, seen from the base point of the arc. -/
theorem deg_upperHole (a : Γ.Arc) {u v u' v' m : ↥Γ.supportᶜ} (q : Path u v) (q' : Path u' v')
    (hu : (u : W.W) = rimVertex Γ (.inr (a, false))) (hu' : u' = u)
    (hv : (v : W.W) = rimVertex Γ (.inr (a, true))) (hv' : v' = v)
    (hq : ∀ t, (q t : W.W) ∈ Γ.arc a '' sidedBox (Ioo 0 1) false)
    (hq' : ∀ t, (q' t : W.W) ∈ Γ.arc a '' sidedBox (Ioo 0 1) true)
    (p : Path (Γ.arcBase a) m) (hp : ∀ s : I, (p s : W.W) = Γ.arc a (1 / 2, 1 - s / 2, 1))
    (l : Path m m) (hl : ∀ s : I, (l s : W.W) = Γ.arc a (meridianLoop s)) :
    ν.deg q = ν.deg (rimCurve Γ (.inr (a, false))) * (ν.deg p * ν.deg l * (ν.deg p)⁻¹) *
      (ν.deg (rimCurve Γ (.inr (a, false))))⁻¹ * ν.deg q' := by
  subst u' v'
  obtain ⟨U, -, hU, hs, hi, -⟩ := Γ.isBoxEmbedding_arc a
  let c : Path u (Γ.arcBase a) := (rimCurve Γ (.inr (a, false))).cast (Subtype.ext hu) rfl
  have key := deg_over_slit ν (hs.continuousOn.mono hU) (hi.mono hU) (T := Ioo 0 1)
    ((convex_Ioo 0 1).starConvex ⟨by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num⟩
    (fun _ _ => arc_sidedBox_notMem Γ a) q q' hq hq' (endBox_mem true) (by norm_num [endBox]) hv
    (c.trans p) (fun t => ?_) l hl
  · rw [key, ν.deg_trans, ν.deg_eq_of_apply_eq c (rimCurve Γ (.inr (a, false))) fun _ => rfl]
    group
  · rw [Path.trans_apply]
    split_ifs
    · exact (fun τ => mem_image_of_mem _ (boxMix_mem_upperBox ⟨endBox_mem false,
        by norm_num [endBox]⟩ (q := (1 / 2, 1, 1)) ⟨⟨by norm_num, by norm_num, by norm_num⟩,
          one_pos⟩ τ) : ∀ τ : I, (c τ : W.W) ∈ Γ.arc a '' upperBox) _
    · refine (fun τ : I => ?_ : ∀ τ : I, (p τ : W.W) ∈ Γ.arc a '' upperBox) _
      exact ⟨_, ⟨⟨by norm_num, ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩, by norm_num⟩,
        one_pos⟩, (hp τ).symm⟩

end FurtherProofs.HQFTComparison

end
