/-
The way from the screen at the seam back to the page.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SlotDiagram
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SeamInverse

/-!
# The path from the seam to the page

The screen reads a straight point at the seam after a slant, a move in depth and a move across.
Each of the three is undone in a proportion of its own: for all proportions the place stays
injective with positive area on the hexagon's screen, the slots stay at their places and near
them only the slant is seen.  So every path of proportions from one to zero leads from the seam
to the page.

## Main definitions

* `FieldTheoryResults.Orbifold.seamPath E a b c`: the place with the proportions `a`, `b`, `c` of the move
  across, the move in depth and the slant.

## Main results

* `FieldTheoryResults.Orbifold.seamPath_one`, `seamPath_zero`: the two ends.
* `FieldTheoryResults.Orbifold.seamPath_injective`, `area_seamPath_pos`, `seamPath_mem_openSquare`.
* `FieldTheoryResults.Orbifold.seamPath_slot`, `eventually_seamPath_slot`: the slots.
-/

open Set Filter Function Topology Real RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPoint seamPlace seamSlope plateauSum
  straightPos straightScale straightScale_pos slant)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} (E : BookScene C)

/-- The depths of the strands at the seam, spread over the rooms about them. -/
def seamDepth (v : ℝ) : ℝ :=
  plateauSum (fun i => seamPoint n (.inl i)) (fun i => (seamPoint n (.inl i)).im) E.seamRoom v

/-- The slopes of the strands at the seam, spread over the rooms about them. -/
def seamTurn (v : ℝ) : ℝ :=
  plateauSum (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamRoom v

/-- The place across of the upright point of `z`, slanted in the proportion `c`. -/
def seamAcross (n : ℕ) (c : ℝ) (z : ℂ) : ℝ :=
  (straightPos n z).re + c / 20 * (straightPos n z).im

/-- The depth of the upright point of `z`, moved in the proportion `b`. -/
def seamHeightAt (b c : ℝ) (z : ℂ) : ℝ :=
  (straightPos n z).im - b * seamDepth E (seamAcross n c z)

/-- **The place of the screen on the way from the seam to the page.** -/
def seamPath (a b c : ℝ) (z : ℂ) : ℝ × ℝ :=
  (1 / 2 - seamHeightAt E b c z,
    4 / 3 * (seamAcross n c z - a * seamTurn E (seamAcross n c z) *
      smoothSaturation E.saturation (seamHeightAt E b c z) - mid n) + 1 / 2)

/-- At the proportions zero it is the page. -/
theorem seamPath_zero (z : ℂ) : seamPath E 0 0 0 z = pagePlace n z := by
  simp [seamPath, seamHeightAt, seamAcross, pagePlace_eq]

/-- At the proportions one it is the seam. -/
theorem seamPath_one (z : ℂ) : seamPath E 1 1 1 z = seamRead E z := by
  have hs := E.seamTime_pos
  have hq := E.seamTime_le_quarter
  have hd : ∀ x, Coordinates.columnDepth C.point
      (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration 0 x = 0 :=
    fun x => (E.depth_le 0 x).2 ⟨0, by simpa using mul_pos two_pos hs⟩
  have h₀ : |(0 : ℝ)| ≤ E.seamTime := by simpa using hs.le
  have h₁ : |(0 : ℝ)| ≤ E.seamTime / 2 := by simpa using (half_pos hs).le
  simp only [seamPath, seamHeightAt, seamAcross, seamDepth, seamTurn, seamRead,
    Coordinates.flatPage, Coordinates.columnShift, hd, Coordinates.seamShift,
    Coordinates.seamBump_eq_one hs hq h₀,
    Coordinates.seamBump_eq_one (half_pos hs) (by linarith) h₁, slant]
  simp
  ring_nf
  simp

/-- The spread depths are smooth. -/
theorem contDiff_seamDepth : ContDiff ℝ ∞ (seamDepth E) :=
  Coordinates.contDiff_plateauSum _ _ _

/-- The spread slopes are smooth. -/
theorem contDiff_seamTurn : ContDiff ℝ ∞ (seamTurn E) :=
  Coordinates.contDiff_plateauSum _ _ _

/-- The place depends smoothly on the proportions and the point. -/
theorem contDiff_seamPath : ContDiff ℝ ∞ fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
    seamPath E p.1.1 p.1.2.1 p.1.2.2 ⟨p.2.1, p.2.2⟩ := by
  have hz : ContDiff ℝ ∞ fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => straightPos n ⟨p.2.1, p.2.2⟩ :=
    (Coordinates.contDiff_straightPos n).comp
      (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_snd)
  have hre := Complex.reCLM.contDiff.comp hz
  have him := Complex.imCLM.contDiff.comp hz
  have hv : ContDiff ℝ ∞ fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => seamAcross n p.1.2.2 ⟨p.2.1, p.2.2⟩ :=
    hre.add (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).div_const _).mul him)
  have hh : ContDiff ℝ ∞ fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
      seamHeightAt E p.1.2.1 p.1.2.2 ⟨p.2.1, p.2.2⟩ :=
    him.sub ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
      ((contDiff_seamDepth E).comp hv))
  exact (contDiff_const.sub hh).prodMk ((contDiff_const.mul ((hv.sub
    (((contDiff_fst.comp contDiff_fst).mul ((contDiff_seamTurn E).comp hv)).mul
      ((smoothSaturation.contDiff _).comp hh))).sub contDiff_const)).add contDiff_const)

/-- **The area of the place.** -/
theorem area_seamPath (a b c : ℝ) (q : ℝ × ℝ) :
    CGP.GluingExists.area
        (fderiv ℝ (fun q : ℝ × ℝ => seamPath E a b c ⟨q.1, q.2⟩) q (1, 0))
        (fderiv ℝ (fun q : ℝ × ℝ => seamPath E a b c ⟨q.1, q.2⟩) q (0, 1)) =
      4 / 3 * straightScale n ^ 2 * (1 - a * deriv (seamTurn E) (seamAcross n c ⟨q.1, q.2⟩) *
        smoothSaturation E.saturation (seamHeightAt E b c ⟨q.1, q.2⟩)) := by
  set σ := straightScale n with hσ
  have ev : ∀ p : ℝ × ℝ, seamAcross n c ⟨p.1, p.2⟩ =
      σ * p.1 + c / 20 * σ * p.2 + mid n * (1 - σ) := fun p => by
    simp [seamAcross, Coordinates.straightPos_eq, Complex.real_smul, hσ]
    ring
  have eh : ∀ p : ℝ × ℝ, seamHeightAt E b c ⟨p.1, p.2⟩ =
      σ * p.2 - b * seamDepth E (seamAcross n c ⟨p.1, p.2⟩) := fun p => by
    simp [seamHeightAt, Coordinates.straightPos_eq, Complex.real_smul, hσ]
  let Lv : ℝ × ℝ →L[ℝ] ℝ :=
    σ • ContinuousLinearMap.fst ℝ ℝ ℝ + (c / 20 * σ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hv : HasFDerivAt (fun p : ℝ × ℝ => seamAcross n c ⟨p.1, p.2⟩) Lv q := by
    simp only [ev]
    exact ((hasFDerivAt_fst.const_mul σ).add (hasFDerivAt_snd.const_mul _)).add_const _
  have hP := ((contDiff_seamDepth E).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q hv
  have hD := ((contDiff_seamTurn E).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q hv
  have hh : HasFDerivAt (fun p : ℝ × ℝ => seamHeightAt E b c ⟨p.1, p.2⟩) _ q :=
    ((hasFDerivAt_snd.const_mul σ).sub (hP.const_mul b)).congr_of_eventuallyEq
      (Eventually.of_forall eh)
  have hS := (smoothSaturation.hasDerivAt E.saturation _).comp_hasFDerivAt q hh
  have hF : HasFDerivAt (fun p : ℝ × ℝ => seamPath E a b c ⟨p.1, p.2⟩) _ q :=
    (hh.const_sub (1 / 2)).prodMk ((((hv.sub ((hD.const_mul a).mul hS)).sub_const (mid n)).const_mul
      (4 / 3)).add_const (1 / 2))
  rw [hF.fderiv]
  simp [CGP.GluingExists.area, Lv]
  ring

/-- Every place across and depth is read at some straight point. -/
theorem exists_seamAcross_eq (v h : ℝ) :
    ∃ z, seamAcross n 1 z = v ∧ seamHeightAt E 1 1 z = h := by
  have hs := (straightScale_pos n).ne'
  refine ⟨⟨mid n + (v - (h + seamDepth E v) / 20 - mid n) / straightScale n,
    (h + seamDepth E v) / straightScale n⟩, ?_⟩
  have e : seamAcross n 1 ⟨mid n + (v - (h + seamDepth E v) / 20 - mid n) / straightScale n,
      (h + seamDepth E v) / straightScale n⟩ = v := by
    simp [seamAcross, Coordinates.straightPos_eq, Complex.real_smul]
    field_simp
    ring
  refine ⟨e, ?_⟩
  simp only [seamHeightAt, e, one_mul]
  simp [Coordinates.straightPos_eq, Complex.real_smul]
  field_simp
  ring

/-- **The move across is small and increasing**, at every place and depth. -/
theorem seamTurn_bounds (v h : ℝ) :
    |4 / 3 * (seamTurn E v * smoothSaturation E.saturation h)| < 1 / 10 ∧
      deriv (seamTurn E) v * smoothSaturation E.saturation h < 1 := by
  obtain ⟨z, rfl, rfl⟩ := exists_seamAcross_eq E v h
  refine ⟨?_, ?_⟩
  · have hn : |(correctedScreen E (z.re, z.im, 0)).2.1 -
        (Coordinates.screen n E.margin (z.re, z.im, 0)).2.1| < 1 / 10 :=
      E.correct_near _
    have e : (correctedScreen E (z.re, z.im, 0)).2.1 = (seamPath E 1 1 1 z).2 := by
      rw [seamPath_one, show z = ⟨z.re, z.im⟩ from rfl,
        seamRead_eq_correctedScreen E (z.re, z.im)]
    have e' : (Coordinates.screen n E.margin (z.re, z.im, 0)).2.1 =
        4 / 3 * (seamAcross n 1 z - mid n) + 1 / 2 := by
      simp [Coordinates.screen, seamAcross, slant, straightPoint]
      ring
    rw [e, e', ← abs_neg] at hn
    refine lt_of_eq_of_lt (congrArg abs ?_) hn
    simp only [seamPath]
    ring
  · have hA := area_seamRead_pos E (z.re, z.im)
    have e : (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) =
        fun q : ℝ × ℝ => seamPath E 1 1 1 ⟨q.1, q.2⟩ := funext fun q => (seamPath_one E _).symm
    rw [e, area_seamPath, one_mul] at hA
    have := pos_of_mul_pos_right hA (by positivity)
    linarith

/-- A proportion of a number below one stays below one. -/
theorem one_sub_mul_pos {a x : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hx : x < 1) : 0 < 1 - a * x := by
  rcases ha.2.eq_or_lt with rfl | h
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left hx.le ha.1]

/-- **The area stays positive.** -/
theorem area_seamPath_pos {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (b c : ℝ) (q : ℝ × ℝ) :
    0 < CGP.GluingExists.area
        (fderiv ℝ (fun q : ℝ × ℝ => seamPath E a b c ⟨q.1, q.2⟩) q (1, 0))
        (fderiv ℝ (fun q : ℝ × ℝ => seamPath E a b c ⟨q.1, q.2⟩) q (0, 1)) := by
  rw [area_seamPath]
  refine mul_pos (by have := straightScale_pos n; positivity) ?_
  rw [mul_assoc]
  exact one_sub_mul_pos ha
    (seamTurn_bounds E (seamAcross n c ⟨q.1, q.2⟩) (seamHeightAt E b c ⟨q.1, q.2⟩)).2

/-- **Distinct points keep distinct places.** -/
theorem seamPath_injective {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (b c : ℝ) :
    Injective (seamPath E a b c) := fun z z' e => by
  simp only [seamPath, Prod.mk.injEq, sub_right_inj, add_left_inj,
    mul_eq_mul_left_iff, sub_left_inj] at e
  obtain ⟨hh, hw⟩ := e
  have hw' := hw.resolve_right (by norm_num)
  rw [← hh] at hw'
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v => v - a * seamTurn E v * smoothSaturation E.saturation (seamHeightAt E b c z))
      (1 - a * deriv (seamTurn E) v * smoothSaturation E.saturation (seamHeightAt E b c z)) v :=
    fun v => (hasDerivAt_id v).sub ((((contDiff_seamTurn E).differentiable (by simp) v).hasDerivAt
      |>.const_mul a).mul_const _)
  have hm : StrictMono fun v =>
      v - a * seamTurn E v * smoothSaturation E.saturation (seamHeightAt E b c z) :=
    strictMono_of_deriv_pos fun v => by
      rw [(hd v).deriv, mul_assoc]
      exact one_sub_mul_pos ha (seamTurn_bounds E v (seamHeightAt E b c z)).2
  have hv := hm.injective hw'
  simp only [seamHeightAt, hv, sub_left_inj] at hh
  have hre : (straightPos n z).re = (straightPos n z').re := by
    simp only [seamAcross, hh] at hv
    linarith
  have hs := (straightScale_pos n).ne'
  have := Complex.ext hre hh
  simpa [straightPos, hs] using this

/-- Near the place across of a slot the spreads vanish. -/
theorem seamDepth_eq_zero_near_slot (k : Fin n) {v : ℝ}
    (hv : |v - (seamPoint n (.inr k)).re| ≤ E.seamRoom) : seamDepth E v = 0 ∧ seamTurn E v = 0 := by
  have key : ∀ i, Coordinates.plateau E.seamRoom (v - (seamPoint n (.inl i)).re) = 0 := fun i => by
    refine Coordinates.plateau_eq_zero E.seamRoom_pos ?_
    have h := E.seam_apart (i := .inr k) (j := .inl i) (by simp)
    linarith [abs_sub_le (seamPoint n (.inr k)).re v (seamPoint n (.inl i)).re,
      abs_sub_comm (seamPoint n (.inr k)).re v]
  constructor <;> simp [seamDepth, seamTurn, plateauSum, key]

/-- The slots stand across at their seam points. -/
theorem seamAcross_slot (c : ℝ) (k : Fin n) :
    seamAcross n c (k.val : ℂ) = (seamPoint n (.inr k)).re := by
  have h0 : (straightPos n (k.val : ℂ)).im = 0 := by simp [Coordinates.straightPos_eq]
  simp [seamAcross, h0, seamPoint, Stages.restPath, Stages.slots, slant]

/-- **Near a slot only the slant is seen.** -/
theorem eventually_seamPath_slot (a b c : ℝ) (k : Fin n) :
    ∀ᶠ z in 𝓝 (k.val : ℂ), seamPath E a b c z = seamPath E 0 0 c z := by
  have hc : Continuous fun z : ℂ => seamAcross n c z := by
    unfold seamAcross straightPos
    fun_prop
  filter_upwards [((hc.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
    (show |seamAcross n c (k.val : ℂ) - (seamPoint n (.inr k)).re| < E.seamRoom by
      rw [seamAcross_slot, sub_self, abs_zero]
      exact E.seamRoom_pos))] with z hz
  obtain ⟨hP, hD⟩ := seamDepth_eq_zero_near_slot E k (v := seamAcross n c z) hz.le
  simp [seamPath, seamHeightAt, hP, hD]

/-- **The slots stay.** -/
theorem seamPath_slot (a b c : ℝ) (k : Fin n) :
    seamPath E a b c (k.val : ℂ) = seamPlace n (.inr k) := by
  rw [(eventually_seamPath_slot E a b c k).self_of_nhds]
  have h0 : (straightPos n (k.val : ℂ)).im = 0 := by simp [Coordinates.straightPos_eq]
  simp [seamPath, seamHeightAt, seamAcross_slot, h0, seamPlace]

/-- **The hexagon stays in the square.** -/
theorem seamPath_mem_openSquare {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Coordinates.openHexagon n) :
    seamPath E a b c z ∈ openSquare := by
  obtain ⟨u₀, u₁⟩ := abs_le.1 (Coordinates.abs_slanted_le hz hc).1
  obtain ⟨i₀, i₁⟩ := abs_lt.1 (Coordinates.abs_im_straightPos_lt hz)
  set v := seamAcross n c z with hv
  set h := seamHeightAt E b c z with hh
  have hP : |b * seamDepth E v| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans (abs_plateauSum_le E.seamRoom_pos
      (fun i j h => E.seam_apart (Sum.inl_injective.ne h)) (by norm_num)
      (fun i => Coordinates.abs_seamPoint_im_le (.inl i)) v)
  obtain ⟨p₀, p₁⟩ := abs_le.1 hP
  have hT : |4 / 3 * (a * (seamTurn E v * smoothSaturation E.saturation h))| < 1 / 10 := by
    rw [mul_left_comm, abs_mul, abs_of_nonneg ha.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ha.2) (seamTurn_bounds E v h).1
  obtain ⟨t₀, t₁⟩ := abs_lt.1 hT
  have e : h = (straightPos n z).im - b * seamDepth E v := rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [seamPath, ← hh, ← hv] <;>
    simp only [seamAcross] at hv <;> linarith

end FieldTheoryResults.Orbifold

end
