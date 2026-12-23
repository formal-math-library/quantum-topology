/-
A standard plumbed disc about the row of a self pair.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Chart
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Thicken

/-!
# The plumbed disc about a row

The thin disc about the row of a self pair is a standard self-plumbed disc: its two ends are the
places about the preimages of the double point at the small scale, its middle lies over the place
where the frame of the corner has turned half way, and in the chart of the pair it consists of
two halves.

## Main definitions

* `DiscEmbedding.CapModel.rowCoord`: the coordinate along the row.
* `DiscEmbedding.CapModel.rowTwist`: the full turn which undoes the reflection of the half turn.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.rowPlumbing`: the plumbed disc.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.rowChart`: its places in the chart.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.quadrant_rowChart`: it is read by the chart.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.isPlumbed_rowPlumbing`: it is standard.
-/

open Set Metric Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

open StageHandle

namespace CapModel

/-- The coordinate along a row of length `L`: at scale `e` near the two ends, and in the middle
linear across the place `19 / 16 * t`. -/
def rowCoord (t L e y : ℝ) : ℝ :=
  e * (y + 4) + (18 * t / 16 - 11 * e / 3) * clampUnit (6 * (y + 5 / 2) / 13) +
    (t / 8 - 2 * e / 3) * clampUnit (3 * (y + 1 / 3) / 2) +
    (L - 20 * t / 16 - 11 * e / 3) * clampUnit (6 * (y - 1 / 3) / 13)

variable {t L e y : ℝ}

theorem clampUnit_mono : Monotone clampUnit := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem continuous_rowCoord : Continuous (rowCoord t L e) := by
  unfold rowCoord clampUnit
  fun_prop

theorem rowCoord_of_le (h : y ≤ -(5 / 2)) : rowCoord t L e y = e * (y + 4) := by
  rw [rowCoord, clampUnit_of_le (by linarith), clampUnit_of_le (by linarith),
    clampUnit_of_le (by linarith)]
  ring

theorem rowCoord_of_ge (h : 5 / 2 ≤ y) : rowCoord t L e y = L + e * (y - 4) := by
  rw [rowCoord, clampUnit_of_ge (by linarith), clampUnit_of_ge (by linarith),
    clampUnit_of_ge (by linarith)]
  ring

theorem rowCoord_middle (h : |y| ≤ 1 / 3) :
    rowCoord t L e y = 19 / 16 * t + 3 / 16 * t * y := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [rowCoord, clampUnit_of_ge (by linarith), clampUnit_of_le (x := 6 * (y - 1 / 3) / 13)
    (by linarith), clampUnit_of_mem ⟨by linarith, by linarith⟩]
  ring

theorem rowCoord_zero : rowCoord t L e 0 = 19 / 16 * t := by
  rw [rowCoord_middle (by norm_num)]
  ring

theorem strictMono_rowCoord (he : 0 < e) (h : 6 * e ≤ t) (hL : 16 * t ≤ L) :
    StrictMono (rowCoord t L e) := fun a b hab => by
  simp only [rowCoord]
  have m : ∀ {c : ℝ} {u v : ℝ}, 0 ≤ c → u ≤ v → c * clampUnit u ≤ c * clampUnit v :=
    fun hc huv => mul_le_mul_of_nonneg_left (clampUnit_mono huv) hc
  have := m (c := 18 * t / 16 - 11 * e / 3) (by linarith)
    (show 6 * (a + 5 / 2) / 13 ≤ 6 * (b + 5 / 2) / 13 by linarith)
  have := m (c := t / 8 - 2 * e / 3) (by linarith)
    (show 3 * (a + 1 / 3) / 2 ≤ 3 * (b + 1 / 3) / 2 by linarith)
  have := m (c := L - 20 * t / 16 - 11 * e / 3) (by linarith)
    (show 6 * (a - 1 / 3) / 13 ≤ 6 * (b - 1 / 3) / 13 by linarith)
  have := mul_lt_mul_of_pos_left hab he
  linarith

/-- The sense of the kink of a pair, when the fibre is read with the reflection of `r`. -/
def rowSense (b r : Bool) : ℤ := if b == r then -1 else 1

theorem rowSense_eq (b r : Bool) : rowSense b r = 1 ∨ rowSense b r = -1 := by
  cases b <;> cases r <;> simp [rowSense]

/-- A reflected fibre makes one full turn along the middle of the row, so that its half turn goes
the way the frame of the corner does. -/
def rowTwist (r : Bool) (τ : ℝ) : ℂ := if r then 1 else turnPhase τ ^ 2

theorem norm_rowTwist (r : Bool) (τ : ℝ) : ‖rowTwist r τ‖ = 1 := by
  cases r <;> simp [rowTwist, norm_turnPhase]

theorem rowTwist_ne_zero (r : Bool) (τ : ℝ) : rowTwist r τ ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_rowTwist]; exact one_ne_zero)

theorem rowTwist_of_le (r : Bool) {τ : ℝ} (h : τ ≤ 9 / 8) : rowTwist r τ = 1 := by
  cases r <;> simp [rowTwist, turnPhase_of_le h]

theorem rowTwist_of_ge (r : Bool) {τ : ℝ} (h : 5 / 4 ≤ τ) : rowTwist r τ = 1 := by
  cases r <;> simp [rowTwist, turnPhase_of_ge h]

theorem continuous_rowTwist (r : Bool) : Continuous (rowTwist r) := by
  cases r
  · exact (continuous_turnPhase.pow 2).congr fun τ => by simp [rowTwist]
  · exact (continuous_const (y := (1 : ℂ))).congr fun τ => by simp [rowTwist]

end CapModel

open CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {R e : ℝ}

/-- The plumbed disc about the row, at scale `e` and with the fibre reflected by `r` and
turned. -/
def rowPlumbing (pq : (ι × ℂ) × (ι × ℂ)) (e : ℝ) (r : Bool) (z : ℂ × ℂ) : M :=
  C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + ((rowCoord P.scale P.len e z.1.re : ℂ) +
    ((e * z.1.im : ℝ) : ℂ) * I)),
    e • (rowTwist r (rowCoord P.scale P.len e z.1.re / P.scale) * sheetFlip r z.2))

/-- The fibre turned back. -/
def rowFibre (e : ℝ) (r : Bool) (z : ℂ × ℂ) : ℂ :=
  (turnPhase (rowCoord P.scale P.len e z.1.re / P.scale))⁻¹ *
    (e • (rowTwist r (rowCoord P.scale P.len e z.1.re / P.scale) * sheetFlip r z.2))

/-- The place in the chart. -/
def rowChart (pq : (ι × ℂ) × (ι × ℂ)) (e : ℝ) (r : Bool) (z : ℂ × ℂ) : (ℝ × ℝ) × ℂ :=
  if z.1.re ≤ 0 then
    ((rowCoord P.scale P.len e z.1.re, -(P.rowFibre e r z).re),
      ⟨e * z.1.im, (P.rowFibre e r z).im⟩)
  else ((-(P.rowFibre e r z).re, P.len - rowCoord P.scale P.len e z.1.re),
    ⟨-(signValue (C.sign pq) * (P.rowFibre e r z).im), signValue (C.sign pq) * (e * z.1.im)⟩)

theorem norm_rowFibre (he : 0 < e) (r : Bool) {z : ℂ × ℂ} (hz : ‖z.2‖ ≤ 1) :
    |(P.rowFibre e r z).re| ≤ e ∧ |(P.rowFibre e r z).im| ≤ e := by
  have h : ‖P.rowFibre e r z‖ ≤ e := by
    rw [rowFibre, norm_mul, norm_inv, norm_turnPhase, inv_one, one_mul, norm_smul,
      Real.norm_of_nonneg he.le, norm_mul, norm_rowTwist, one_mul, norm_sheetFlip]
    exact mul_le_of_le_one_right he.le hz
  exact ⟨(abs_re_le_norm _).trans h, (abs_im_le_norm _).trans h⟩

theorem rowCoord_mem (he : 0 < e) (h6 : 6 * e ≤ P.scale) {x : ℂ} (hx : ‖x‖ ≤ 6) :
    rowCoord P.scale P.len e x.re ∈ Icc (-2 * e) (P.len + 2 * e) ∧
      (x.re ≤ 0 → rowCoord P.scale P.len e x.re ≤ P.middle) ∧
      (0 < x.re → P.middle < rowCoord P.scale P.len e x.re) := by
  have hm := strictMono_rowCoord he h6 P.scale_pos.2.2.le
  obtain ⟨h1, h2⟩ := abs_le.1 ((abs_re_le_norm x).trans hx)
  have g1 := hm.monotone h1
  have g2 := hm.monotone h2
  rw [rowCoord_of_le (by norm_num)] at g1
  rw [rowCoord_of_ge (y := 6) (by norm_num)] at g2
  refine ⟨⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_⟩ <;>
    rw [middle, ← rowCoord_zero (t := P.scale) (L := P.len) (e := e)]
  exacts [hm.monotone h, hm h]

theorem rowChart_mem (he : 0 < e) (h6 : 6 * e ≤ R) (hR : R ≤ P.scale) (r : Bool) {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1) :
    P.rowChart pq e r z ∈ P.quadrantDom R := by
  obtain ⟨hx, hv⟩ := hz
  rw [mem_closedBall_zero_iff] at hx hv
  obtain ⟨⟨c1, c2⟩, cl, cr⟩ := P.rowCoord_mem he (h6.trans hR) hx
  obtain ⟨f1, f2⟩ := P.norm_rowFibre he r hv
  obtain ⟨ht, -, hlen⟩ := P.scale_pos
  have f1' := abs_le.1 f1
  have hy : |e * z.1.im| ≤ R := by
    rw [abs_mul, abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans hx) he.le).trans (by linarith)
  have hm : P.middle = 19 / 16 * P.scale := rfl
  rw [rowChart]
  split_ifs with h <;>
    refine ⟨?_, ?_, ?_, ?_, fun hq => ?_, ?_, ?_⟩ <;> dsimp only at * <;>
    simp only [abs_neg, abs_mul, abs_signValue, one_mul, abs_of_pos he] at *
  all_goals first
    | linarith [cl h]
    | linarith [cr (not_le.1 h)]

/-- **The plumbed disc is read by the chart.** -/
theorem quadrant_rowChart (he : 0 < e) (h6 : 6 * e ≤ P.scale) (r : Bool) (h : pq ∈ C.pairs)
    {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1) :
    P.quadrant pq (P.rowChart pq e r z) = P.rowPlumbing pq e r z := by
  obtain ⟨hx, hv⟩ := hz
  rw [mem_closedBall_zero_iff] at hx hv
  obtain ⟨⟨c1, c2⟩, cl, cr⟩ := P.rowCoord_mem he h6 hx
  obtain ⟨f1, f2⟩ := P.norm_rowFibre he r hv
  obtain ⟨ht, htr, hlen⟩ := P.scale_pos
  have f1' := abs_le.1 f1
  have hy : |e * z.1.im| ≤ P.scale := by
    rw [abs_mul, abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans hx) he.le).trans (by linarith)
  set c := rowCoord P.scale P.len e z.1.re with hc
  have hw : turnPhase (c / P.scale) * P.rowFibre e r z =
      e • (rowTwist r (c / P.scale) * sheetFlip r z.2) := by
    rw [rowFibre, ← hc, ← mul_assoc, mul_inv_cancel₀ (turnPhase_ne_zero _), one_mul]
  rw [rowChart, rowPlumbing, ← hc]
  split_ifs with hs
  · have hm := cl hs
    simp only [middle] at hm
    rw [quadrant, if_pos (by dsimp only; linarith)]
    dsimp only
    rw [P.move_fst pq h _ ((norm_add_mul_I_le _ _).trans_lt (by
      linarith [abs_le.2 (⟨by linarith, hm⟩ : -(19 / 16 * P.scale) ≤ c ∧ c ≤ 19 / 16 * P.scale)])),
      Prod.mk_add_mk, zero_add, ofReal_neg, neg_neg, Complex.re_add_im, hw]
  · have hm := cr (not_le.1 hs)
    simp only [middle] at hm
    have hsv := signValue_mul_self (C.sign pq)
    rw [quadrant]
    dsimp only
    rw [sub_sub_cancel]
    split_ifs with hq
    · have hT : turnPhase (c / P.scale) = -1 :=
        turnPhase_of_ge ((le_div_iff₀ ht).2 (by linarith))
      rw [hT, neg_one_mul] at hw
      have hz2 : ‖((c - P.len : ℝ) : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I‖ < 8 * P.scale :=
        (norm_add_mul_I_le _ _).trans_lt (by
          linarith [abs_le.2 (⟨by linarith, by linarith⟩ :
            -(4 * P.scale) ≤ c - P.len ∧ c - P.len ≤ 4 * P.scale)])
      have e1 : P.start pq + ((c : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I) =
          P.start pq + P.len + (((c - P.len : ℝ) : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [turnPhase_of_le ((div_le_iff₀ ht).2 (by linarith)), one_mul, e1,
        P.move_snd pq h _ hz2, ← hw, ← ofReal_neg, neg_sub]
      rw [toFun_box_eq_snd h
        ((norm_add_mul_I_le _ _).trans_lt (by
          rw [abs_neg, abs_neg, abs_mul, abs_signValue, one_mul]; linarith))
        ((norm_add_mul_I_le _ _).trans_lt (by
          rw [abs_mul, abs_signValue, one_mul]
          linarith [abs_le.2 (⟨by linarith, by linarith⟩ :
            -(4 * P.scale) ≤ c - P.len ∧ c - P.len ≤ 4 * P.scale)])),
        sheetFlip_add_mul_I, sheetFlip_add_mul_I, ← P.self pq h]
      refine congrArg (C.toFun pq.1.1) (Prod.ext ?_ ?_)
      · rw [← mul_assoc, hsv, one_mul]
      · dsimp only
        apply Complex.ext <;> simp [← mul_assoc, hsv]
    · refine congrArg (C.toFun pq.1.1) (Prod.ext ?_ ?_)
      · rw [← mul_assoc, hsv, one_mul]
      · dsimp only
        rw [← hw]
        congr 1
        apply Complex.ext <;> simp [← mul_assoc, hsv]

theorem rowFibre_left (he : 0 < e) (r : Bool) {z : ℂ × ℂ} (h6 : 6 * e ≤ P.scale)
    (h : z.1.re ≤ -3) : P.rowFibre e r z = e • sheetFlip r z.2 := by
  have ht := P.scale_pos.1
  have hτ : e * (z.1.re + 4) / P.scale ≤ 9 / 8 := (div_le_iff₀ ht).2 (by nlinarith)
  rw [rowFibre, rowCoord_of_le (by linarith), turnPhase_of_le hτ, rowTwist_of_le r hτ, inv_one,
    one_mul, one_mul]

theorem rowFibre_right (he : 0 < e) (r : Bool) {z : ℂ × ℂ} (h6 : 6 * e ≤ P.scale)
    (h : 3 ≤ z.1.re) : P.rowFibre e r z = -(e • sheetFlip r z.2) := by
  obtain ⟨ht, -, hlen⟩ := P.scale_pos
  have hτ : 5 / 4 ≤ (P.len + e * (z.1.re - 4)) / P.scale := (le_div_iff₀ ht).2 (by nlinarith)
  rw [rowFibre, rowCoord_of_ge (by linarith), turnPhase_of_ge hτ, rowTwist_of_ge r hτ]
  norm_num

/-- The chart of the left end is that of its plumbed point. -/
theorem rowChart_plumbMate (he : 0 < e) (h6 : 6 * e ≤ P.scale) (r : Bool) {a : ℂ × ℂ}
    (a1 : ‖a.1‖ ≤ 1) (a2 : ‖a.2‖ ≤ 1) :
    P.rowChart pq e r (plumbMate (rowSense (C.sign pq) r) a) =
      P.rowChart pq e r (boxPlace a) := by
  obtain ⟨l1, l2⟩ := abs_le.1 ((abs_re_le_norm a.1).trans a1)
  obtain ⟨r1, r2⟩ := abs_le.1 ((abs_re_le_norm a.2).trans a2)
  set m := decide (rowSense (C.sign pq) r = -1)
  have hre : (sheetFlip m a.2).re = a.2.re := by cases m <;> simp [sheetFlip]
  have hl : (boxPlace a).1.re ≤ -3 := by
    simp only [boxPlace, add_re, neg_re, re_ofNat]; linarith
  have hr : 3 ≤ (plumbMate (rowSense (C.sign pq) r) a).1.re := by
    simp only [plumbMate, add_re, re_ofNat]
    linarith
  rw [rowChart, rowChart, if_neg (by linarith), if_pos (by linarith),
    P.rowFibre_left he r h6 hl, P.rowFibre_right he r h6 hr,
    rowCoord_of_le (y := (boxPlace a).1.re) (by linarith),
    rowCoord_of_ge (y := (plumbMate _ a).1.re) (by linarith)]
  simp only [boxPlace, plumbMate, rowSense, sheetFlip, signValue]
  cases C.sign pq <;> cases r <;> simp

/-- **The disc about the row is a standard plumbed disc.** -/
theorem isPlumbed_rowPlumbing (he : 0 < e) (h6 : 6 * e ≤ R) (hR : R ≤ P.scale)
    (hrow : P.RowsIn R) (h : pq ∈ C.pairs) (r : Bool) :
    IsPlumbed (rowSense (C.sign pq) r) (P.rowPlumbing pq e r) where
  continuousOn := by
    have hdom : MapsTo (P.rowChart pq e r) (closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1)
        (P.quadrantDom R) := fun z hz => P.rowChart_mem he h6 hR r hz
    obtain ⟨ht, htr, hlen⟩ := P.scale_pos
    unfold rowPlumbing
    have hmove : Continuous (P.move pq.1.1) := (P.contDiff pq.1.1).continuous
    have := continuous_rowCoord (t := P.scale) (L := P.len) (e := e)
    have := continuous_rowTwist r
    have hflip : Continuous (sheetFlip r) := by
      cases r
      · exact Complex.continuous_conj.congr fun z => by simp [sheetFlip]
      · exact continuous_id.congr fun z => by simp [sheetFlip]
    refine (C.contMDiffOn pq.1.1).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun z hz => ⟨?_, ?_⟩
    · obtain ⟨hx, hv⟩ := hz
      rw [mem_closedBall_zero_iff] at hx
      obtain ⟨⟨c1, c2⟩, -, -⟩ := P.rowCoord_mem he (h6.trans hR) hx
      have hy : |e * z.1.im| ≤ R := by
        rw [abs_mul, abs_of_pos he]
        exact (mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans hx) he.le).trans (by linarith)
      set c := rowCoord P.scale P.len e z.1.re
      refine mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ one_lt_two)
      by_cases hc : c ∈ Icc 0 P.len
      · exact hrow pq h c hc _ hy
      · simp only [mem_Icc, not_and_or, not_le] at hc
        rcases hc with hc | hc
        · have hs : ‖(c : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I‖ < 8 * P.scale :=
            (norm_add_mul_I_le _ _).trans_lt (by rw [abs_of_neg hc]; linarith)
          rw [P.move_fst pq h _ hs]
          exact mem_closedBall_zero_iff.1 (add_mem_closedBall_fst h (hs.trans_le htr))
        · have hs : ‖((c - P.len : ℝ) : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I‖ < 8 * P.scale :=
            (norm_add_mul_I_le _ _).trans_lt (by rw [abs_of_pos (by linarith)]; linarith)
          rw [show P.start pq + ((c : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I) = P.start pq + P.len +
            (((c - P.len : ℝ) : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I) by push_cast; ring,
            P.move_snd pq h _ hs]
          exact mem_closedBall_zero_iff.1 (add_mem_closedBall_snd h (hs.trans_le htr))
    · obtain ⟨-, hv⟩ := hz
      rw [mem_closedBall_zero_iff] at hv
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg he.le, norm_mul, norm_rowTwist,
        one_mul, norm_sheetFlip]
      nlinarith
  plumbed a a1 a2 := by
    rw [show ((-4 : ℂ) + a.1, a.2) = boxPlace a from rfl,
      ← P.quadrant_rowChart he (h6.trans hR) r h (mem_domain_boxPlace a1 a2),
      ← P.rowChart_plumbMate he (h6.trans hR) r a1 a2,
      P.quadrant_rowChart he (h6.trans hR) r h (CapModel.mem_domain_plumbMate _ a1 a2)]
  eq_imp z hz w hw hzw := by
    rw [← P.quadrant_rowChart he (h6.trans hR) r h hz,
      ← P.quadrant_rowChart he (h6.trans hR) r h hw] at hzw
    obtain ⟨ht, -, hlen⟩ := P.scale_pos
    have hmono := strictMono_rowCoord he (h6.trans hR) hlen.le
    obtain ⟨-, hcase⟩ := P.quadrant_eq_cases hR hrow h h (P.rowChart_mem he h6 hR r hz)
      (P.rowChart_mem he h6 hR r hw) hzw
    have noglue : ∀ {z w : ℂ × ℂ}, z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 →
        w ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 →
        ¬P.QuadrantGlue pq (P.rowChart pq e r z) (P.rowChart pq e r w) := fun {z w} hz hw hg => by
      obtain ⟨hzx, hzv⟩ := hz
      obtain ⟨hwx, hwv⟩ := hw
      rw [mem_closedBall_zero_iff] at hzx hzv hwx hwv
      obtain ⟨g1, g2, -, -⟩ := hg
      have fz := abs_le.1 (P.norm_rowFibre he r hzv).1
      have fw := abs_le.1 (P.norm_rowFibre he r hwv).1
      have cw := (P.rowCoord_mem he (h6.trans hR) hwx).2.2
      have hm : P.middle = 19 / 16 * P.scale := rfl
      simp only [rowChart] at g1 g2
      split_ifs at g1 g2 <;> dsimp only at g1 g2
      all_goals first
        | linarith
        | linarith [cw (not_le.1 ‹_›)]
    rcases hcase with heq | hg | hg
    · -- equal places of the chart
      wlog hord : z.1.re ≤ w.1.re generalizing z w
      · rcases this w hw z hz hzw.symm heq.symm (le_of_not_ge hord) with rfl | ⟨a, a1, a2, ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, a1, a2, ha.symm⟩
      have hflip : Function.Injective (sheetFlip r) :=
        (Function.LeftInverse.injective (sheetFlip_sheetFlip r))
      simp only [rowChart] at heq
      split_ifs at heq with hs1 hs2 hs2
      · simp only [Prod.mk.injEq, Complex.ext_iff] at heq
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := heq
        have ex : z.1 = w.1 := Complex.ext (hmono.injective h1) (mul_left_cancel₀ he.ne' h3)
        have ev : P.rowFibre e r z = P.rowFibre e r w := Complex.ext (by linarith) h4
        simp only [rowFibre, ex] at ev
        exact Or.inl (Prod.ext ex (hflip (mul_left_cancel₀ (rowTwist_ne_zero _ _)
          (smul_right_injective ℂ he.ne'
            (mul_left_cancel₀ (inv_ne_zero (turnPhase_ne_zero _)) ev)))))
      · -- the two ends
        simp only [Prod.mk.injEq, Complex.ext_iff] at heq
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := heq
        obtain ⟨hzx, hzv⟩ := hz
        obtain ⟨hwx, hwv⟩ := hw
        rw [mem_closedBall_zero_iff] at hzx hzv hwx hwv
        have fz := abs_le.1 (P.norm_rowFibre he r hzv).1
        have fw := abs_le.1 (P.norm_rowFibre he r hwv).1
        have zl : z.1.re ≤ -3 := hmono.le_iff_le.1 (by
          rw [rowCoord_of_le (y := -3) (by norm_num)]
          linarith)
        have wr : 3 ≤ w.1.re := hmono.le_iff_le.1 (by
          rw [rowCoord_of_ge (y := 3) (by norm_num)]
          linarith)
        rw [P.rowFibre_right he r (h6.trans hR) wr, rowCoord_of_le (by linarith)] at h1
        rw [P.rowFibre_left he r (h6.trans hR) zl, rowCoord_of_ge (by linarith)] at h2
        rw [P.rowFibre_right he r (h6.trans hR) wr] at h3
        rw [P.rowFibre_left he r (h6.trans hR) zl] at h4
        simp only [Complex.neg_re, Complex.neg_im, neg_neg, Complex.smul_re, Complex.smul_im,
          smul_eq_mul] at h1 h2 h3 h4
        have k1 : z.1.re + 4 = (sheetFlip r w.2).re := mul_left_cancel₀ he.ne' h1
        have k3 : z.1.im = signValue (C.sign pq) * (sheetFlip r w.2).im :=
          mul_left_cancel₀ he.ne' (by linarith)
        have k2 : w.1.re - 4 = (sheetFlip r z.2).re := mul_left_cancel₀ he.ne' (by linarith)
        have k4 : (sheetFlip r z.2).im = signValue (C.sign pq) * w.1.im :=
          mul_left_cancel₀ he.ne' (by linarith)
        have ea : z.1 + 4 = sheetFlip (C.sign pq) (sheetFlip r w.2) := by
          cases hb : C.sign pq <;> cases r <;>
            simp [sheetFlip, signValue, hb, Complex.ext_iff] at k1 k3 ⊢ <;>
            exact ⟨k1, k3⟩
        refine Or.inr ⟨(z.1 + 4, z.2), ?_, hzv, Or.inl ⟨Prod.ext (by ring) rfl, ?_⟩⟩
        · show ‖z.1 + 4‖ ≤ 1
          rw [ea, norm_sheetFlip, norm_sheetFlip]
          exact hwv
        · cases hb : C.sign pq <;> cases r <;>
            simp [plumbMate, rowSense, sheetFlip, signValue, hb, Prod.ext_iff, Complex.ext_iff]
              at ea k2 k4 ⊢ <;>
            obtain ⟨e1, e2⟩ := ea <;>
            refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · linarith
      · simp only [Prod.mk.injEq, Complex.ext_iff] at heq
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := heq
        have hs : signValue (C.sign pq) ≠ 0 := by
          cases C.sign pq <;> simp [signValue]
        have ex : z.1 = w.1 := Complex.ext (hmono.injective (by linarith))
          (mul_left_cancel₀ he.ne' (mul_left_cancel₀ hs h4))
        have ev : P.rowFibre e r z = P.rowFibre e r w :=
          Complex.ext (neg_injective h1) (mul_left_cancel₀ hs (neg_injective h3))
        simp only [rowFibre, ex] at ev
        exact Or.inl (Prod.ext ex (hflip (mul_left_cancel₀ (rowTwist_ne_zero _ _)
          (smul_right_injective ℂ he.ne'
            (mul_left_cancel₀ (inv_ne_zero (turnPhase_ne_zero _)) ev)))))
    · exact absurd hg (noglue hz hw)
    · exact absurd hg (noglue hw hz)

end PlumbedDiscs.CornerPlan

end DiscEmbedding
