/-
A chart round the loop of a self pair.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Loop
import Mathlib.Analysis.Complex.Exponential

/-!
# The quadrant chart of a self pair

The row of a pair and the box of its double point make one chart: two real coordinates of the
quadrant between the sheets, continued along the two halves of the row, and the two imaginary
ones.  The halves are glued at the place where the frame of the corner has turned half way, and
nothing else is identified.

## Main definitions

* `DiscEmbedding.PlumbedDiscs.CornerPlan.quadrant`: the chart.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.QuadrantGlue`: the gluing.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.quadrant_eq_cases`: only the two ends are glued.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.continuousOn_quadrant`: the chart is continuous.
-/

open Set Metric Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The turn of the frame of a corner as a phase. -/
def turnPhase (τ : ℝ) : ℂ := exp ((-cornerTurn τ : ℝ) * I)

theorem norm_turnPhase (τ : ℝ) : ‖turnPhase τ‖ = 1 := norm_exp_ofReal_mul_I _

theorem turnPhase_ne_zero (τ : ℝ) : turnPhase τ ≠ 0 := exp_ne_zero _

theorem turnPhase_of_le {τ : ℝ} (h : τ ≤ 9 / 8) : turnPhase τ = 1 := by
  simp [turnPhase, cornerTurn_of_le h]

theorem turnPhase_of_ge {τ : ℝ} (h : 5 / 4 ≤ τ) : turnPhase τ = -1 := by
  rw [turnPhase, cornerTurn_of_ge h, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one]

theorem continuous_turnPhase : Continuous turnPhase := by
  have := contDiff_cornerTurn.continuous
  unfold turnPhase
  fun_prop

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq pq' : (ι × ℂ) × (ι × ℂ)} {R : ℝ}

/-- The rows thickened by `R` stay in the discs. -/
def RowsIn (R : ℝ) : Prop :=
  ∀ pq ∈ C.pairs, ∀ σ ∈ Icc (0 : ℝ) P.len, ∀ y : ℝ, |y| ≤ R →
    ‖P.move pq.1.1 (P.start pq + ((σ : ℂ) + (y : ℂ) * I))‖ ≤ 1

/-- The place of the gluing. -/
def middle : ℝ := 19 / 16 * P.scale

/-- The chart at a place `(p, q)` of the quadrant and the two imaginary coordinates `A`. -/
def quadrant (pq : (ι × ℂ) × (ι × ℂ)) (x : (ℝ × ℝ) × ℂ) : M :=
  if x.1.2 ≤ 4 * P.scale then
    C.toFun pq.1.1 ((pq.1.2, 0) + ((x.1.1 : ℂ) + (x.2.re : ℂ) * I,
      turnPhase (x.1.1 / P.scale) * (-(x.1.2 : ℂ) + (x.2.im : ℂ) * I)))
  else C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + (((P.len - x.1.2 : ℝ) : ℂ) +
      ((signValue (C.sign pq) * x.2.im : ℝ) : ℂ) * I)),
    turnPhase ((P.len - x.1.2) / P.scale) *
      (-(x.1.1 : ℂ) + ((-(signValue (C.sign pq) * x.2.re) : ℝ) : ℂ) * I))

/-- Where the chart is used. -/
def quadrantDom (R : ℝ) : Set ((ℝ × ℝ) × ℂ) :=
  {x | -P.scale < x.1.1 ∧ x.1.1 ≤ P.middle ∧ -P.scale < x.1.2 ∧ x.1.2 ≤ P.len - P.middle ∧
    (2 * P.scale ≤ x.1.2 → x.1.1 < P.scale) ∧ |x.2.re| ≤ R ∧ |x.2.im| ≤ R}

/-- The gluing of the two ends. -/
def QuadrantGlue (pq : (ι × ℂ) × (ι × ℂ)) (x y : (ℝ × ℝ) × ℂ) : Prop :=
  x.1.1 = P.middle ∧ y.1.2 = P.len - P.middle ∧ y.1.1 = x.1.2 ∧
    y.2 = ⟨-(signValue (C.sign pq) * x.2.im), signValue (C.sign pq) * x.2.re⟩

theorem sheetFlip_add_mul_I (b : Bool) (p y : ℝ) :
    sheetFlip b ((p : ℂ) + (y : ℂ) * I) = (p : ℂ) + ((signValue b * y : ℝ) : ℂ) * I := by
  cases b <;> simp [sheetFlip, signValue]

theorem signValue_mul_self (b : Bool) : signValue b * signValue b = 1 := by
  cases b <;> simp [signValue]

theorem abs_signValue (b : Bool) : |signValue b| = 1 := by
  cases b <;> simp [signValue]

theorem norm_add_mul_I_le (p y : ℝ) : ‖(p : ℂ) + (y : ℂ) * I‖ ≤ |p| + |y| := by
  refine (norm_add_le _ _).trans ?_
  simp

/-- The bounds of the box half of the chart. -/
theorem box_bounds (hR : R ≤ P.scale) {x : (ℝ × ℝ) × ℂ} (hx : x ∈ P.quadrantDom R)
    (hq : x.1.2 ≤ 4 * P.scale) :
    ‖(x.1.1 : ℂ) + (x.2.re : ℂ) * I‖ < 3 * P.scale ∧
      ‖turnPhase (x.1.1 / P.scale) * (-(x.1.2 : ℂ) + (x.2.im : ℂ) * I)‖ < 6 * P.scale := by
  obtain ⟨h1, h2, h3, -, -, h4, h5⟩ := hx
  have ht := P.scale_pos.1
  simp only [middle] at h2
  refine ⟨(norm_add_mul_I_le _ _).trans_lt ?_, ?_⟩
  · rcases abs_cases x.1.1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · rw [norm_mul, norm_turnPhase, one_mul, ← ofReal_neg]
    refine (norm_add_mul_I_le _ _).trans_lt ?_
    rcases abs_cases (-x.1.2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- The bounds of the row half of the chart. -/
theorem row_bounds (hR : R ≤ P.scale) {x : (ℝ × ℝ) × ℂ} (hx : x ∈ P.quadrantDom R)
    (hq : 4 * P.scale < x.1.2) (b : Bool) :
    |signValue b * x.2.im| ≤ R ∧ P.len - x.1.2 ∈ Ico P.middle (P.len - 4 * P.scale) ∧
      ‖turnPhase ((P.len - x.1.2) / P.scale) *
        (-(x.1.1 : ℂ) + ((-(signValue b * x.2.re) : ℝ) : ℂ) * I)‖ < 2 * P.scale := by
  obtain ⟨h1, -, -, h3, hpq, h4, h5⟩ := hx
  have hp := hpq (by linarith [P.scale_pos.1])
  refine ⟨by rwa [abs_mul, abs_signValue, one_mul], ⟨by linarith, by linarith⟩, ?_⟩
  rw [norm_mul, norm_turnPhase, one_mul, ← ofReal_neg]
  refine (norm_add_mul_I_le _ _).trans_lt ?_
  rw [abs_neg, abs_neg, abs_mul, abs_signValue, one_mul]
  rcases abs_cases x.1.1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

theorem row_mem (hrow : P.RowsIn R) (h : pq ∈ C.pairs) {σ y : ℝ}
    (hσ : σ ∈ Ico P.middle (P.len - 4 * P.scale)) (hy : |y| ≤ R) :
    P.move pq.1.1 (P.start pq + ((σ : ℂ) + (y : ℂ) * I)) ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (hrow pq h σ ⟨by
    have := hσ.1
    simp only [middle] at this
    linarith [P.scale_pos.1], by linarith [hσ.2, P.scale_pos.1]⟩ y hy)

/-- Thickened rows are apart. -/
theorem eq_of_row_eq_row (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs) (hi : pq.1.1 = pq'.1.1)
    {z z' : ℂ} (hz : z.re ∈ Ioo (-(8 * P.scale)) (P.len + 8 * P.scale))
    (hz' : z'.re ∈ Ioo (-(8 * P.scale)) (P.len + 8 * P.scale))
    (he : P.move pq.1.1 (P.start pq + z) = P.move pq.1.1 (P.start pq' + z')) :
    pq = pq' ∧ z = z' := by
  have h1 := P.injective _ he
  have hpq : pq = pq' := by
    by_contra hne
    have h2 := P.rows pq h pq' h' hi hne
    have h3 := congrArg Complex.re h1
    simp only [add_re] at h3
    rw [sub_re, show (P.start pq).re - (P.start pq').re = z'.re - z.re by linarith] at h2
    linarith [abs_lt.2 (⟨by linarith [hz.2, hz'.1], by linarith [hz.1, hz'.2]⟩ :
      -(P.len + 16 * P.scale) < z'.re - z.re ∧ z'.re - z.re < P.len + 16 * P.scale)]
  subst hpq
  exact ⟨rfl, add_left_cancel h1⟩

/-- A small place about the start of a row has its real part over the row. -/
theorem re_mem_of_norm_lt {a : ℂ} (ha : ‖a‖ < 8 * P.scale) :
    a.re ∈ Ioo (-(8 * P.scale)) (P.len + 8 * P.scale) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((abs_re_le_norm a).trans_lt ha)
  exact ⟨h1, by linarith [P.scale_pos.1, P.scale_pos.2.2]⟩

/-- A small place about the end of a row has its real part over the row. -/
theorem len_add_re_mem {a : ℂ} (ha : ‖a‖ < 8 * P.scale) :
    ((P.len : ℂ) + a).re ∈ Ioo (-(8 * P.scale)) (P.len + 8 * P.scale) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((abs_re_le_norm a).trans_lt ha)
  rw [add_re, ofReal_re]
  exact ⟨by linarith [P.scale_pos.1, P.scale_pos.2.2], by linarith⟩

/-- A place of the middle part has its real part over the row. -/
theorem middle_re_mem {σ y : ℝ} (hσ : σ ∈ Ico P.middle (P.len - 4 * P.scale)) :
    ((σ : ℂ) + (y : ℂ) * I).re ∈ Ioo (-(8 * P.scale)) (P.len + 8 * P.scale) := by
  obtain ⟨h1, h2⟩ := hσ
  simp only [middle] at h1
  simp
  exact ⟨by linarith [P.scale_pos.1], by linarith [P.scale_pos.1]⟩

/-- A box reaches a thickened row only in the box of its own pair. -/
theorem box_eq_thickRow (hrow : P.RowsIn R) (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs)
    {a b v : ℂ} {σ y : ℝ} (ha : ‖a‖ < 8 * P.scale) (hb : ‖b‖ < 8 * P.scale)
    (hσ : σ ∈ Ico P.middle (P.len - 4 * P.scale)) (hy : |y| ≤ R) (hv : ‖v‖ < 2 * P.scale)
    (he : C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) =
      C.toFun pq'.1.1 (P.move pq'.1.1 (P.start pq' + ((σ : ℂ) + (y : ℂ) * I)), v)) :
    pq = pq' ∧ ((a = (σ : ℂ) + (y : ℂ) * I ∧ b = v) ∨
      (sheetFlip (C.sign pq) b).re = σ - P.len) := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  rw [Prod.mk_add_mk, zero_add] at he
  rcases C.eq_imp _ _ _ (add_mem_closedBall_fst h (by linarith)) _ (P.row_mem hrow h' hσ hy) b v
      (by linarith) (by linarith) he with
    ⟨e1, e2, e3⟩ | ⟨p'', h'', ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩
  · rw [← P.move_fst pq h a ha, ← e1] at e2
    obtain ⟨rfl, e⟩ := P.eq_of_row_eq_row h h' e1 (P.re_mem_of_norm_lt ha) (P.middle_re_mem hσ) e2
    exact ⟨rfl, Or.inl ⟨e, e3⟩⟩
  · obtain rfl : pq = p'' := eq_of_norm_sub_lt h h'' e1.symm (x := pq.1.2 + a)
      (by simpa using ha.trans_le htr) e3
    have hp := toFun_box_eq_snd h (a := a) (b := b) (by linarith) (by linarith)
    rw [Prod.mk_add_mk, zero_add] at hp
    rw [hp] at he
    rcases C.eq_imp _ _ _ (add_mem_closedBall_snd h (by rw [norm_sheetFlip]; linarith)) _
        (P.row_mem hrow h' hσ hy) _ v (by rw [norm_sheetFlip]; linarith) (by linarith) he with
      ⟨f1, f2, -⟩ | ⟨p''', h''', ⟨f1, -, f3, -⟩ | ⟨f1, f2, f3, f4⟩⟩
    · have hz : ‖sheetFlip (C.sign pq) b‖ < 8 * P.scale := by rwa [norm_sheetFlip]
      rw [← P.move_snd pq h _ hz, ← f1, ← P.self pq h, add_assoc] at f2
      obtain ⟨rfl, e⟩ := P.eq_of_row_eq_row h h' ((P.self pq h).trans f1)
        (P.len_add_re_mem hz) (P.middle_re_mem hσ) f2
      refine ⟨rfl, Or.inr ?_⟩
      have := congrArg Complex.re e
      simp at this
      linarith
    · exact (false_of_norm_sub_lt h''' h f1 f3
        (by simpa [norm_sheetFlip] using hb.trans_le htr)).elim
    · obtain rfl : p''' = pq := by
        by_contra hne
        have hs := (C.separated p''' h''' pq h).2.1 f1 hne
        have := norm_sub_le_norm_sub_add_norm_sub p'''.2.2
          (pq.2.2 + sheetFlip (C.sign pq) b) pq.2.2
        rw [norm_sub_rev p'''.2.2 (pq.2.2 + _), add_sub_cancel_left, norm_sheetFlip] at this
        linarith
      exact (false_of_norm_sub_lt h h (by rw [e2, f2]) (x := P.move pq'.1.1 _) f4 e4).elim
  · exact (false_of_norm_sub_lt h h'' e1.symm (x := pq.1.2 + a)
      (by simpa using ha.trans_le htr) e3).elim

/-- Thickened rows meet only themselves. -/
theorem row_eq_row (hrow : P.RowsIn R) (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs)
    {v v' : ℂ} {σ y σ' y' : ℝ} (hσ : σ ∈ Ico P.middle (P.len - 4 * P.scale)) (hy : |y| ≤ R)
    (hv : ‖v‖ < 2 * P.scale) (hσ' : σ' ∈ Ico P.middle (P.len - 4 * P.scale)) (hy' : |y'| ≤ R)
    (hv' : ‖v'‖ < 2 * P.scale)
    (he : C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + ((σ : ℂ) + (y : ℂ) * I)), v) =
      C.toFun pq'.1.1 (P.move pq'.1.1 (P.start pq' + ((σ' : ℂ) + (y' : ℂ) * I)), v')) :
    pq = pq' ∧ σ = σ' ∧ y = y' ∧ v = v' := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  -- no such point is within `2 t` of a second preimage
  have hfar : ∀ p'' ∈ C.pairs, ∀ p₀ ∈ C.pairs, ∀ {σ y : ℝ} {v : ℂ},
      σ ∈ Ico P.middle (P.len - 4 * P.scale) → |y| ≤ R → ‖v‖ < 2 * P.scale → p''.2.1 = p₀.1.1 →
      P.move p₀.1.1 (P.start p₀ + ((σ : ℂ) + (y : ℂ) * I)) ≠
        p''.2.2 + sheetFlip (C.sign p'') v := by
    intro p'' h'' p₀ h₀ σ y v hσ hy hv hi e
    have hz : ‖sheetFlip (C.sign p'') v‖ < 8 * P.scale := by rw [norm_sheetFlip]; linarith
    rw [← P.move_snd p'' h'' _ hz, ← hi, ← P.self p'' h'', add_assoc] at e
    obtain ⟨-, e'⟩ := P.eq_of_row_eq_row h'' h₀ ((P.self p'' h'').trans hi)
      (P.len_add_re_mem hz) (P.middle_re_mem hσ) e.symm
    have := congrArg Complex.re e'
    simp at this
    have := abs_le.1 ((abs_re_le_norm _).trans (norm_sheetFlip (C.sign p'') v).le)
    linarith [hσ.2]
  rcases C.eq_imp _ _ _ (P.row_mem hrow h hσ hy) _ (P.row_mem hrow h' hσ' hy') v v'
      (by linarith) (by linarith) he with
    ⟨e1, e2, e3⟩ | ⟨p'', h'', ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩
  · rw [← e1] at e2
    obtain ⟨rfl, e⟩ := P.eq_of_row_eq_row h h' e1 (P.middle_re_mem hσ) (P.middle_re_mem hσ') e2
    have e' := Complex.ext_iff.1 e
    simp at e'
    exact ⟨rfl, e'.1, e'.2, e3⟩
  · exfalso
    have hy4 : ‖sheetFlip (C.sign p'') v‖ < C.radius := by rw [norm_sheetFlip]; linarith
    have hpl := C.plumbed p'' h'' (P.move pq.1.1 (P.start pq + ((σ : ℂ) + (y : ℂ) * I)) - p''.1.2) v
      e3 (by linarith)
    rw [add_sub_cancel, e1, he] at hpl
    rcases C.eq_imp _ _ _ (P.row_mem hrow h' hσ' hy') _ (add_mem_closedBall_snd h'' hy4) v'
        (sheetFlip (C.sign p'') (P.move pq.1.1 (P.start pq + ((σ : ℂ) + (y : ℂ) * I)) - p''.1.2))
        (by linarith) (by rw [norm_sheetFlip]; exact e3) hpl with
      ⟨-, f2, -⟩ | ⟨p3, h3, ⟨f1, -, f3, -⟩ | ⟨-, f2, -, f4⟩⟩
    · exact hfar p'' h'' pq' h' hσ' hy' (v := v) hv e2 f2
    · exact false_of_norm_sub_lt h3 h'' (f1.trans e2.symm) f3 e4
    · exact false_of_norm_sub_lt h3 h'' f2 (x := p''.2.2 + sheetFlip (C.sign p'') v) f4
        (by simpa [norm_sheetFlip] using hv.trans_le (by linarith))
  · exfalso
    have hy4 : ‖sheetFlip (C.sign p'') v'‖ < C.radius := by rw [norm_sheetFlip]; linarith
    have hpl := C.plumbed p'' h'' (P.move pq'.1.1 (P.start pq' + ((σ' : ℂ) + (y' : ℂ) * I)) -
      p''.1.2) v' e4 (by linarith)
    rw [add_sub_cancel, e2, ← he] at hpl
    rcases C.eq_imp _ _ _ (P.row_mem hrow h hσ hy) _ (add_mem_closedBall_snd h'' hy4) v
        (sheetFlip (C.sign p'') (P.move pq'.1.1 (P.start pq' + ((σ' : ℂ) + (y' : ℂ) * I)) -
          p''.1.2))
        (by linarith) (by rw [norm_sheetFlip]; exact e4) hpl with
      ⟨-, f2, -⟩ | ⟨p3, h3, ⟨f1, -, f3, -⟩ | ⟨-, f2, -, f4⟩⟩
    · exact hfar p'' h'' pq h hσ hy (v := v') hv' e1 f2
    · exact false_of_norm_sub_lt h3 h'' (f1.trans e1.symm) f3 e3
    · exact false_of_norm_sub_lt h3 h'' f2 (x := p''.2.2 + sheetFlip (C.sign p'') v') f4
        (by simpa [norm_sheetFlip] using hv'.trans_le (by linarith))

/-- **Only the ends of the chart are glued.** -/
theorem quadrant_eq_cases (hR : R ≤ P.scale) (hrow : P.RowsIn R) (h : pq ∈ C.pairs)
    (h' : pq' ∈ C.pairs) {x y : (ℝ × ℝ) × ℂ} (hx : x ∈ P.quadrantDom R) (hy : y ∈ P.quadrantDom R)
    (he : P.quadrant pq x = P.quadrant pq' y) :
    pq = pq' ∧ (x = y ∨ P.QuadrantGlue pq x y ∨ P.QuadrantGlue pq y x) := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have cancel : ∀ (τ a a' c c' : ℝ),
      turnPhase τ * (-(a : ℂ) + (c : ℂ) * I) = turnPhase τ * (-(a' : ℂ) + (c' : ℂ) * I) →
        a = a' ∧ c = c' := fun τ a a' c c' e => by
    have := Complex.ext_iff.1 (mul_left_cancel₀ (turnPhase_ne_zero τ) e)
    simpa using this
  -- the box end of one chart against the row end of another
  have mixed : ∀ pq ∈ C.pairs, ∀ pq' ∈ C.pairs, ∀ x ∈ P.quadrantDom R, ∀ y ∈ P.quadrantDom R,
      x.1.2 ≤ 4 * P.scale → 4 * P.scale < y.1.2 → P.quadrant pq x = P.quadrant pq' y →
        pq = pq' ∧ P.QuadrantGlue pq x y := by
    intro pq h pq' h' x hx y hy hqx hqy he
    obtain ⟨b1, b2⟩ := P.box_bounds hR hx hqx
    obtain ⟨r1, r2, r3⟩ := P.row_bounds hR hy hqy (C.sign pq')
    simp only [quadrant, if_pos hqx, if_neg (not_le.2 hqy)] at he
    obtain ⟨rfl, ⟨ea, eb⟩ | hre⟩ := P.box_eq_thickRow hrow h h' (by linarith) (by linarith) r2 r1 r3 he
    · have e' := Complex.ext_iff.1 ea
      simp at e'
      obtain ⟨ep, e1⟩ := e'
      have hm : x.1.1 = P.middle := le_antisymm hx.2.1 (ep ▸ r2.1)
      rw [← ep] at eb
      obtain ⟨eq, e2⟩ := cancel _ _ _ _ _ eb
      refine ⟨rfl, hm, by linarith, eq.symm, ?_⟩
      have hs := signValue_mul_self (C.sign pq)
      apply Complex.ext <;> dsimp only
      · rw [e2]
        linear_combination (-y.2.re) * hs
      · rw [e1]
        linear_combination (-y.2.im) * hs
    · exfalso
      rcases lt_or_ge x.1.2 (2 * P.scale) with hq2 | hq2
      · have hq' : |x.1.2| ≤ 2 * P.scale := abs_le.2 ⟨by linarith [hx.2.2.1], hq2.le⟩
        have hb : ‖sheetFlip (C.sign pq) (turnPhase (x.1.1 / P.scale) *
            (-(x.1.2 : ℂ) + (x.2.im : ℂ) * I))‖ ≤ 3 * P.scale := by
          rw [norm_sheetFlip, norm_mul, norm_turnPhase, one_mul, ← ofReal_neg]
          refine (norm_add_mul_I_le _ _).trans ?_
          rw [abs_neg]
          linarith [hx.2.2.2.2.2.2]
        linarith [abs_le.1 ((abs_re_le_norm _).trans hb)]
      · rw [turnPhase_of_le ((div_le_iff₀ ht).2 (by linarith [hx.2.2.2.2.1 hq2])), one_mul,
          ← ofReal_neg, sheetFlip_add_mul_I] at hre
        simp at hre
        linarith [r2.2]
  rcases le_or_gt x.1.2 (4 * P.scale) with hqx | hqx <;>
    rcases le_or_gt y.1.2 (4 * P.scale) with hqy | hqy
  · obtain ⟨a1, a2⟩ := P.box_bounds hR hx hqx
    obtain ⟨b1, b2⟩ := P.box_bounds hR hy hqy
    simp only [quadrant, if_pos hqx, if_pos hqy] at he
    obtain rfl : pq = pq' := by
      by_contra hne
      simp only [Prod.mk_add_mk, zero_add] at he
      exact box_ne_box h h' hne (by linarith) (by linarith) (by linarith) (by linarith) he
    have := injOn_box h
      (x₁ := (pq.1.2, (0 : ℂ)) + ((x.1.1 : ℂ) + (x.2.re : ℂ) * I,
        turnPhase (x.1.1 / P.scale) * (-(x.1.2 : ℂ) + (x.2.im : ℂ) * I)))
      (x₂ := (pq.1.2, (0 : ℂ)) + ((y.1.1 : ℂ) + (y.2.re : ℂ) * I,
        turnPhase (y.1.1 / P.scale) * (-(y.1.2 : ℂ) + (y.2.im : ℂ) * I)))
      (by rw [Prod.mk_add_mk, zero_add]
          exact ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith,
            mem_ball_zero_iff.2 (by linarith)⟩)
      (by rw [Prod.mk_add_mk, zero_add]
          exact ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith,
            mem_ball_zero_iff.2 (by linarith)⟩) he
    obtain ⟨ea, eb⟩ := Prod.ext_iff.1 (add_left_cancel this)
    have e' := Complex.ext_iff.1 ea
    simp at e'
    obtain ⟨e1, e2⟩ := e'
    simp only [e1] at eb
    obtain ⟨e3, e4⟩ := cancel _ _ _ _ _ eb
    exact ⟨rfl, Or.inl (Prod.ext (Prod.ext e1 e3) (Complex.ext e2 e4))⟩
  · obtain ⟨rfl, hg⟩ := mixed pq h pq' h' x hx y hy hqx hqy he
    exact ⟨rfl, Or.inr (Or.inl hg)⟩
  · obtain ⟨rfl, hg⟩ := mixed pq' h' pq h y hy x hx hqy hqx he.symm
    exact ⟨rfl, Or.inr (Or.inr hg)⟩
  · obtain ⟨a1, a2, a3⟩ := P.row_bounds hR hx hqx (C.sign pq)
    obtain ⟨b1, b2, b3⟩ := P.row_bounds hR hy hqy (C.sign pq')
    simp only [quadrant, if_neg (not_le.2 hqx), if_neg (not_le.2 hqy)] at he
    obtain ⟨rfl, e1, e2, e3⟩ := P.row_eq_row hrow h h' a2 a1 a3 b2 b1 b3 he
    rw [e1] at e3
    obtain ⟨e4, e5⟩ := cancel _ _ _ _ _ e3
    have hs : signValue (C.sign pq) ≠ 0 := fun e => by
      have := abs_signValue (C.sign pq); rw [e, abs_zero] at this; exact zero_ne_one this
    exact ⟨rfl, Or.inl (Prod.ext (Prod.ext e4 (by linarith))
      (Complex.ext (mul_left_cancel₀ hs (neg_injective e5)) (mul_left_cancel₀ hs e2)))⟩

/-- The glued ends are the same points. -/
theorem quadrant_glue {x y : (ℝ × ℝ) × ℂ} (hx : x.1.2 ≤ 4 * P.scale) (h : pq ∈ C.pairs)
    (hA : |x.2.re| ≤ P.scale) (hg : P.QuadrantGlue pq x y) :
    P.quadrant pq x = P.quadrant pq y := by
  obtain ⟨e1, e2, e3, e4⟩ := hg
  obtain ⟨ht, -, hlen⟩ := P.scale_pos
  have hq : ¬y.1.2 ≤ 4 * P.scale := by
    rw [e2, middle]
    linarith
  have hs := signValue_mul_self (C.sign pq)
  rw [quadrant, quadrant, if_pos hx, if_neg hq]
  simp only [e2, sub_sub_cancel, e3, e4, e1]
  rw [show signValue (C.sign pq) * (signValue (C.sign pq) * x.2.re) = x.2.re by
      rw [← mul_assoc, hs, one_mul],
    show -(signValue (C.sign pq) * -(signValue (C.sign pq) * x.2.im)) = x.2.im by
      rw [mul_neg, neg_neg, ← mul_assoc, hs, one_mul],
    P.move_fst pq h _ ((norm_add_mul_I_le _ _).trans_lt (by
      rw [middle, abs_of_pos (by linarith : 0 < 19 / 16 * P.scale)]
      linarith))]
  simp

/-- **The chart is continuous.** -/
theorem continuousOn_quadrant (hR : R ≤ P.scale) (hrow : P.RowsIn R) (h : pq ∈ C.pairs) :
    ContinuousOn (P.quadrant pq) (P.quadrantDom R) := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have hC := (C.contMDiffOn pq.1.1).continuousOn
  have := continuous_turnPhase
  have hmove : Continuous (P.move pq.1.1) := (P.contDiff pq.1.1).continuous
  have h1 : ContinuousOn (fun x : (ℝ × ℝ) × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) +
      ((x.1.1 : ℂ) + (x.2.re : ℂ) * I,
        turnPhase (x.1.1 / P.scale) * (-(x.1.2 : ℂ) + (x.2.im : ℂ) * I))))
      (P.quadrantDom R ∩ {x | x.1.2 ≤ 4 * P.scale}) := by
    refine hC.comp (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    obtain ⟨b1, b2⟩ := P.box_bounds hR hx.1 hx.2
    rw [Prod.mk_add_mk, zero_add]
    exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1
      (add_mem_closedBall_fst h (by linarith))).trans_lt one_lt_two),
      mem_ball_zero_iff.2 (by linarith)⟩
  have h2 : ContinuousOn (fun x : (ℝ × ℝ) × ℂ => C.toFun pq.1.1
      (P.move pq.1.1 (P.start pq + (((P.len - x.1.2 : ℝ) : ℂ) +
        ((signValue (C.sign pq) * x.2.im : ℝ) : ℂ) * I)),
      turnPhase ((P.len - x.1.2) / P.scale) *
        (-(x.1.1 : ℂ) + ((-(signValue (C.sign pq) * x.2.re) : ℝ) : ℂ) * I)))
      (P.quadrantDom R ∩ {x | 4 * P.scale ≤ x.1.2}) := by
    refine hC.comp (Continuous.continuousOn (by fun_prop)) fun x ⟨hx, hq⟩ => ⟨?_, ?_⟩
    · obtain ⟨-, -, -, h4, -, -, h6⟩ := hx
      refine mem_ball_zero_iff.2 ((hrow pq h _ ⟨?_, ?_⟩ _ ?_).trans_lt one_lt_two)
      · simp only [middle] at h4; linarith
      · linarith [show 4 * P.scale ≤ x.1.2 from hq]
      · rwa [abs_mul, abs_signValue, one_mul]
    · obtain ⟨h1, -, -, -, hpq, h5, -⟩ := hx
      have hp := hpq (by linarith [show 4 * P.scale ≤ x.1.2 from hq])
      rw [mem_ball_zero_iff, norm_mul, norm_turnPhase, one_mul, ← ofReal_neg]
      refine (norm_add_mul_I_le _ _).trans_lt ?_
      rw [abs_neg, abs_neg, abs_mul, abs_signValue, one_mul]
      rcases abs_cases x.1.1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have agree : ∀ x ∈ P.quadrantDom R, x.1.2 = 4 * P.scale →
      C.toFun pq.1.1 ((pq.1.2, 0) + ((x.1.1 : ℂ) + (x.2.re : ℂ) * I,
        turnPhase (x.1.1 / P.scale) * (-(x.1.2 : ℂ) + (x.2.im : ℂ) * I))) =
      C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + (((P.len - x.1.2 : ℝ) : ℂ) +
        ((signValue (C.sign pq) * x.2.im : ℝ) : ℂ) * I)),
      turnPhase ((P.len - x.1.2) / P.scale) *
        (-(x.1.1 : ℂ) + ((-(signValue (C.sign pq) * x.2.re) : ℝ) : ℂ) * I)) := by
    intro x hx e
    obtain ⟨b1, b2⟩ := P.box_bounds hR hx e.le
    have hp := hx.2.2.2.2.1 (by linarith)
    have hlen := P.scale_pos.2.2
    rw [toFun_box_eq_snd h (by linarith) (by linarith),
      turnPhase_of_le ((div_le_iff₀ ht).2 (by linarith)), one_mul, ← ofReal_neg,
      sheetFlip_add_mul_I, sheetFlip_add_mul_I,
      turnPhase_of_ge ((le_div_iff₀ ht).2 (by linarith)), ← P.self pq h,
      ← P.move_snd pq h (((-x.1.2 : ℝ) : ℂ) + ((signValue (C.sign pq) * x.2.im : ℝ) : ℂ) * I) ?_]
    · congr 2
      · congr 1
        push_cast
        ring
      · push_cast
        ring
    · refine (norm_add_mul_I_le _ _).trans_lt ?_
      rw [abs_neg, abs_mul, abs_signValue, one_mul, abs_of_pos (by linarith : 0 < x.1.2)]
      linarith [hx.2.2.2.2.2.2]
  intro x hx
  have hsplit : P.quadrantDom R = (P.quadrantDom R ∩ {x | x.1.2 ≤ 4 * P.scale}) ∪
      (P.quadrantDom R ∩ {x | 4 * P.scale ≤ x.1.2}) := by
    ext z
    exact ⟨fun hz => (le_total z.1.2 (4 * P.scale)).imp (fun e => ⟨hz, e⟩) fun e => ⟨hz, e⟩,
      fun hz => hz.elim And.left And.left⟩
  have c1 : ContinuousOn (P.quadrant pq) (P.quadrantDom R ∩ {x | x.1.2 ≤ 4 * P.scale}) :=
    h1.congr fun z hz => by rw [quadrant, if_pos (show z.1.2 ≤ 4 * P.scale from hz.2)]
  have c2 : ContinuousOn (P.quadrant pq) (P.quadrantDom R ∩ {x | 4 * P.scale ≤ x.1.2}) :=
    h2.congr fun z hz => by
      rw [quadrant]
      split_ifs with hq
      · exact agree z hz.1 (le_antisymm hq hz.2)
      · rfl
  rw [ContinuousWithinAt, hsplit, nhdsWithin_union, Filter.tendsto_sup]
  refine ⟨?_, ?_⟩
  · by_cases hq : x.1.2 ≤ 4 * P.scale
    · exact c1 x ⟨hx, hq⟩
    · have : nhdsWithin x (P.quadrantDom R ∩ {x | x.1.2 ≤ 4 * P.scale}) = ⊥ :=
        notMem_closure_iff_nhdsWithin_eq_bot.1 fun hc => hq ((closure_minimal inter_subset_right
          (isClosed_le continuous_fst.snd continuous_const)) hc)
      rw [this]
      exact Filter.tendsto_bot
  · by_cases hq : 4 * P.scale ≤ x.1.2
    · exact c2 x ⟨hx, hq⟩
    · have : nhdsWithin x (P.quadrantDom R ∩ {x | 4 * P.scale ≤ x.1.2}) = ⊥ :=
        notMem_closure_iff_nhdsWithin_eq_bot.1 fun hc => hq ((closure_minimal inter_subset_right
          (isClosed_le continuous_const continuous_fst.snd)) hc)
      rw [this]
      exact Filter.tendsto_bot

end PlumbedDiscs.CornerPlan

end DiscEmbedding
