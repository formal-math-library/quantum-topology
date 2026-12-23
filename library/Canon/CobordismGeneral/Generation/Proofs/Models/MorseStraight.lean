import Canon.CobordismGeneral.Generation.Proofs.Models.MorseMargin
import Mathlib.Topology.UnitInterval

/-!
# Morse data deform to the standard model

Morse data go to the standard model over their framings in five steps, each linear: the window of
the last time shrinks about the centre by the margin, the rows go to those of the framings, the
form to the standard one, the lower intervals, the centre and the labels to the standard ones, and
the window to the standard one.  All stages are Morse data for the same framings, so they read the
same.

## Main definitions

* `CobordismGeneral.Generation.stepPhase i`: the parameter of a step.
* `CobordismGeneral.Generation.QuadraticData.IsMorseData.toStandard`: the path.

## Main results

* `QuadraticData.IsMorseData.isMorseData_toStandard`: all stages are Morse data.
* `QuadraticData.IsMorseData.sameAt_toStandard`, `sameAt_toStandard_zero`,
  `sameAt_toStandard_one`: naturality and ends.
-/

open Set Matrix Canon Canon.Bordism CobordismLow
open scoped Matrix unitInterval

noncomputable section

-- The forms are valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

/-- The parameter of the step `i` of five on the unit interval. -/
def stepPhase (i : ℕ) : C(I, ℝ) :=
  ⟨fun t ↦ projIcc (0 : ℝ) 1 zero_le_one (5 * (t : ℝ) - i), by fun_prop⟩

/-- A phase lies between zero and one. -/
theorem stepPhase_mem (i : ℕ) (t : I) : stepPhase i t ∈ Icc (0 : ℝ) 1 :=
  Subtype.prop (projIcc (0 : ℝ) 1 zero_le_one (5 * (t : ℝ) - i))

/-- No step has started at the start. -/
@[simp]
theorem stepPhase_zero (i : ℕ) : stepPhase i 0 = 0 :=
  congrArg Subtype.val (projIcc_of_le_left zero_le_one (x := 5 * ((0 : I) : ℝ) - i) (by simp))

/-- The five steps are over at the end. -/
theorem stepPhase_one {i : ℕ} (hi : i ≤ 4) : stepPhase i 1 = 1 := by
  have h : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  refine congrArg Subtype.val (projIcc_of_right_le zero_le_one (x := 5 * ((1 : I) : ℝ) - i) ?_)
  simp only [Icc.coe_one]
  linarith

/-- A step starts when those before it are over. -/
theorem stepPhase_eq_one_or {i j : ℕ} (hij : i < j) (t : I) :
    stepPhase i t = 1 ∨ stepPhase j t = 0 := by
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rcases le_or_gt ((i : ℝ) + 1) (5 * (t : ℝ)) with h5 | h5
  · exact Or.inl (congrArg Subtype.val (projIcc_of_right_le zero_le_one (by linarith)))
  · exact Or.inr (congrArg Subtype.val (projIcc_of_le_left zero_le_one (by linarith)))

/-- The parameter by which the intervals of a direction go to the standard ones. -/
def intervalPhase {n : ℕ} (r : Fin (n + 1)) : C(I, ℝ) :=
  if r = Fin.last n then stepPhase 4 else stepPhase 3

/-- The phases of the intervals lie between zero and one. -/
theorem intervalPhase_mem {n : ℕ} (r : Fin (n + 1)) (t : I) :
    intervalPhase r t ∈ Icc (0 : ℝ) 1 := by
  unfold intervalPhase
  split_ifs <;> exact stepPhase_mem _ _

namespace QuadraticData.IsMorseData

variable {n c : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (n + 1) → ℕ}
  {θ : ∀ r, Fin (k r + 1) →o Fin 2} {X : QuadraticData n P k}
  {B : C(P, FramingSpace c (n + 1))} (h : X.IsMorseData B θ)
include h

/-- The scale of the intervals of a direction: the window shrinks by the margin. -/
def intervalScale (r : Fin (n + 1)) : C(P × I, ℝ) :=
  if r = Fin.last n then ⟨fun q ↦ 1 - stepPhase 0 q.2 + stepPhase 0 q.2 * h.margin q.1, by fun_prop⟩
  else 1

/-- An end of an interval on the path. -/
def pathEnd (r : Fin (n + 1)) (e : C(P, ℝ)) (e₁ : ℝ) : C(P × I, ℝ) :=
  ⟨fun q ↦ (1 - stepPhase 3 q.2) * X.centre q.1 r +
    ((1 - intervalPhase r q.2) * (h.intervalScale r q * (e q.1 - X.centre q.1 r)) +
      intervalPhase r q.2 * e₁), by fun_prop⟩

/-- The scales are positive. -/
theorem intervalScale_pos (r : Fin (n + 1)) (q : P × I) : 0 < h.intervalScale r q := by
  unfold intervalScale
  split_ifs with hr
  · obtain ⟨h₀, h₁⟩ := stepPhase_mem 0 q.2
    rcases h₀.lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h0 (h.margin_pos q.1))
    · simp [← h0]
  · exact one_pos

/-- Ends in order stay in order. -/
theorem pathEnd_lt {r : Fin (n + 1)} {e e' : C(P, ℝ)} {e₁ e₁' : ℝ} {q : P × I}
    (he : e q.1 < e' q.1) (he₁ : e₁ < e₁') : h.pathEnd r e e₁ q < h.pathEnd r e' e₁' q := by
  obtain ⟨h₀, h₁⟩ := intervalPhase_mem r q.2
  refine (add_lt_add_iff_left _).2 ?_
  rcases h₀.lt_or_eq with h0 | h0
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) (h.intervalScale_pos r q).le) (by linarith))
      (mul_lt_mul_of_pos_left he₁ h0)
  · rw [← h0]
    simpa using mul_lt_mul_of_pos_left (sub_lt_sub_right he (X.centre q.1 r))
      (h.intervalScale_pos r q)

/-- Ends weakly in order stay so. -/
theorem pathEnd_le {r : Fin (n + 1)} {e e' : C(P, ℝ)} {e₁ e₁' : ℝ} {q : P × I}
    (he : e q.1 ≤ e' q.1) (he₁ : e₁ ≤ e₁') : h.pathEnd r e e₁ q ≤ h.pathEnd r e' e₁' q := by
  obtain ⟨h₀, h₁⟩ := intervalPhase_mem r q.2
  exact (add_le_add_iff_left _).2 (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith) (h.intervalScale_pos r q).le) (by linarith))
    (mul_le_mul_of_nonneg_left he₁ h₀))

/-- The path to the standard model. -/
def toStandard : QuadraticData n (P × I) k where
  grid :=
    { lo := fun r j ↦ h.pathEnd r (X.grid.lo r j) (slotLo θ r j)
      hi := fun r j ↦ h.pathEnd r (X.grid.hi r j) (slotHi θ r j)
      lo_lt_hi := fun r j q ↦ h.pathEnd_lt (X.grid.lo_lt_hi r j q.1) (slotLo_lt_slotHi θ r j)
      monotone_lo := fun r q _ _ hij ↦
        h.pathEnd_le (X.grid.monotone_lo r q.1 hij) (monotone_slot_ite θ (by norm_num) r hij)
      monotone_hi := fun r q _ _ hij ↦
        h.pathEnd_le (X.grid.monotone_hi r q.1 hij) (monotone_slot_ite θ (by norm_num) r hij) }
  centre := ⟨fun q ↦ (1 - stepPhase 3 q.2) • X.centre q.1, by fun_prop⟩
  rows := ⟨fun q ↦ (1 - stepPhase 1 q.2) • X.rows q.1 + stepPhase 1 q.2 • standardRows B q.1,
    by fun_prop⟩
  form := ⟨fun q ↦ (1 - stepPhase 2 q.2) • X.form q.1 + stepPhase 2 q.2 • modelForm B c q.1,
    by fun_prop⟩
  label := ⟨fun q ↦ (1 - stepPhase 3 q.2) • X.label q.1 +
    stepPhase 3 q.2 • (standardMorse θ B).label q.1, by fun_prop⟩

/-- The slots stay. -/
theorem hasSlots_toStandard : h.toStandard.HasSlots θ where
  slot_ends := h.admissible.slot_ends
  hi_lt q r j e := by
    refine (?_ : _ < (1 - stepPhase 3 q.2) * X.centre q.1 r).trans_eq rfl
    obtain ⟨h₀, h₁⟩ := intervalPhase_mem r q.2
    change (1 - stepPhase 3 q.2) * X.centre q.1 r + _ < _
    refine add_lt_of_neg_right _ ?_
    have hs := mul_neg_of_pos_of_neg (h.intervalScale_pos r q)
      (sub_neg.2 (h.admissible.hi_lt q.1 r j e))
    simp only [slotHi, e, ↓reduceIte]
    rcases h₀.lt_or_eq with h0 | h0
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hs.le)
        (by linarith)
    · simpa [← h0] using hs
  lt_lo q r j e := by
    obtain ⟨h₀, h₁⟩ := intervalPhase_mem r q.2
    change (1 - stepPhase 3 q.2) * X.centre q.1 r < (1 - stepPhase 3 q.2) * X.centre q.1 r + _
    refine lt_add_of_pos_right _ ?_
    have hs := mul_pos (h.intervalScale_pos r q) (sub_pos.2 (h.admissible.lt_lo q.1 r j e))
    simp only [slotLo, e, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    rcases h₀.lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hs.le) (by linarith)
    · simpa [← h0] using hs

/-- The rows of the framings suit the form. -/
theorem shape_standardRows (p : P) : IsMorseShape (B p) (morseRow (B p)) (X.form p) where
  orth := (h.shape p).orth
  neg := (h.shape p).neg
  pos := (h.shape p).pos
  slope hk u hu hH := by
    rw [morseRow, if_pos hk]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _) fun e ↦ ?_
    have hB : framingRows (B p).1 u = 0 :=
      funext fun i ↦ dotProduct_eq_zero_of_timedRow (B p) hk (dotProduct_self_eq_zero.1 e.symm) i
    exact ((h.shape p).pos u (frameProjection_eq_zero_of_rows hB) hu).not_ge hH
  untimed := morseRow_untimed (B p)

/-- The shape stays. -/
theorem shape_toStandard (q : P × I) :
    IsMorseShape (B q.1) (h.toStandard.rows q) (h.toStandard.form q) := by
  obtain ⟨p, t⟩ := q
  change IsMorseShape (B p) ((1 - stepPhase 1 t) • X.rows p + stepPhase 1 t • standardRows B p)
    ((1 - stepPhase 2 t) • X.form p + stepPhase 2 t • modelForm B c p)
  rw [standardRows_apply, modelForm_self_apply]
  rcases stepPhase_eq_one_or (show 1 < 2 by norm_num) t with e | e
  · rw [e, sub_self, zero_smul, zero_add, one_smul]
    exact (h.shape_standardRows p).convex_form (isMorseShape_standard (B p)) (stepPhase_mem 2 t)
  · rw [e, sub_zero, one_smul, zero_smul, add_zero]
    exact (h.shape p).convex_rows (h.shape_standardRows p) (stepPhase_mem 1 t)

/-- On the path the gaps of the lower directions stay at least their bound. -/
theorem gapBound_le_gap_toStandard (p : P) (t : I) (i : Fin n) (j : Fin (k i.castSucc + 1)) :
    X.gapBound p ≤ h.toStandard.gap (p, t) i.castSucc j := by
  obtain ⟨h₃, h₃'⟩ := stepPhase_mem 3 t
  have hG := h.admissible.gapBound_le p i.castSucc j
  have hG1 := h.admissible.gapBound_le_one p
  have key : ∀ x y : ℝ, X.gapBound p ≤ x ^ 2 → 4 ≤ y ^ 2 → 0 < x * y →
      X.gapBound p ≤ ((1 - stepPhase 3 t) * x + stepPhase 3 t * y) ^ 2 := by
    intro x y hx hy hxy
    have hG0 := (h.admissible.gapBound_pos p).le
    have hy' : X.gapBound p ≤ y ^ 2 := hG1.trans (le_trans (by norm_num) hy)
    have hmul : X.gapBound p ≤ x * y := by nlinarith [mul_le_mul hx hy' hG0 (sq_nonneg x)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h₃') h₃) (sub_nonneg.2 hmul),
      mul_nonneg (sq_nonneg (1 - stepPhase 3 t)) (sub_nonneg.2 hx),
      mul_nonneg (sq_nonneg (stepPhase 3 t)) (sub_nonneg.2 hy')]
  simp only [QuadraticData.gap] at hG ⊢
  simp [toStandard, pathEnd, intervalPhase, intervalScale, Fin.castSucc_ne_last, slotLo, slotHi]
  rcases Fin.exists_fin_two.1 ⟨θ i.castSucc j, rfl⟩ with e | e
  · have hx := h.admissible.hi_lt p _ j e
    have hx' := (X.grid.lo_lt_hi i.castSucc j p).trans hx
    simp only [e, ↓reduceIte]
    exact ⟨(key _ (-4) (hG.trans (min_le_left _ _)) (by norm_num) (mul_pos_of_neg_of_neg
        (sub_neg.2 hx') (by norm_num))).trans_eq (by ring),
      (key _ (-2) (hG.trans (min_le_right _ _)) (by norm_num) (mul_pos_of_neg_of_neg
        (sub_neg.2 hx) (by norm_num))).trans_eq (by ring)⟩
  · have hx := h.admissible.lt_lo p _ j e
    have hx' := hx.trans (X.grid.lo_lt_hi i.castSucc j p)
    simp only [e, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    exact ⟨key _ _ (hG.trans (min_le_left _ _)) (by norm_num)
        (mul_pos (sub_pos.2 hx) (by norm_num)),
      key _ _ (hG.trans (min_le_right _ _)) (by norm_num)
        (mul_pos (sub_pos.2 hx') (by norm_num))⟩

/-- Once the window has shrunk it is narrow. -/
theorem separatesAt_toStandard {p : P} {t : I} (ht : stepPhase 0 t = 1) :
    h.toStandard.SeparatesAt (B.comp ContinuousMap.fst) (p, t) := by
  intro a ha i j _
  replace ha : frameProjection (B p).1 a = a := ha
  have hdepth : h.toStandard.centre (p, t) (Fin.last n) -
      h.toStandard.grid.lo (Fin.last n) 0 (p, t) =
      (1 - stepPhase 4 t) * (h.margin p * X.depth p) + stepPhase 4 t * 4 := by
    simp [toStandard, pathEnd, intervalPhase, intervalScale, QuadraticData.depth, slotLo,
      (h.admissible.slot_ends (Fin.last n)).1, ht]
    ring
  obtain ⟨h₁, h₁'⟩ := stepPhase_mem 1 t
  obtain ⟨h₂, h₂'⟩ := stepPhase_mem 2 t
  obtain ⟨h₄, h₄'⟩ := stepPhase_mem 4 t
  set T := X.rows p a with hT
  set M := standardRows B p a with hM
  have hrow : h.toStandard.rows (p, t) a i ^ 2 ≤
      (1 - stepPhase 1 t) * T i ^ 2 + stepPhase 1 t * M i ^ 2 := by
    change ((1 - stepPhase 1 t) * T i + stepPhase 1 t * M i) ^ 2 ≤ _
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h₁') h₁) (sq_nonneg (T i - M i))]
  have hform : -h.toStandard.form (p, t) a a =
      (1 - stepPhase 2 t) * -X.form p a a + stepPhase 2 t * -framingForm (B p).1 a a := by
    change -((1 - stepPhase 2 t) * X.form p a a + stepPhase 2 t * modelForm B c p a a) = _
    rw [modelForm_self_apply]
    ring
  rw [hdepth, hform]
  rcases stepPhase_eq_one_or (show 3 < 4 by norm_num) t with e₃ | e₄
  · -- standard rows, form and gaps
    have e₁ : stepPhase 1 t = 1 :=
      (stepPhase_eq_one_or (show 1 < 3 by norm_num) t).resolve_right (by simp [e₃])
    have e₂ : stepPhase 2 t = 1 :=
      (stepPhase_eq_one_or (show 2 < 3 by norm_num) t).resolve_right (by simp [e₃])
    simp only [e₁, e₂, sub_self, zero_mul, one_mul, zero_add] at hrow ⊢
    have hgap : (4 : ℝ) ≤ h.toStandard.gap (p, t) i.castSucc j := by
      simp [QuadraticData.gap, toStandard, pathEnd, intervalPhase, Fin.castSucc_ne_last, e₃, slotLo,
        slotHi]
      split_ifs <;> norm_num
    have hd : (1 - stepPhase 4 t) * (h.margin p * X.depth p) + stepPhase 4 t * 4 ≤ 4 := by
      nlinarith [(h.margin_mul_depth_le p).trans (h.admissible.gapBound_le_one p)]
    have hMi : M i ^ 2 ≤ -framingForm (B p).1 a a := by
      rw [hM, standardRows_apply]
      exact morseRow_sq_le ha i
    calc _ ≤ 4 * M i ^ 2 := mul_le_mul hd hrow (sq_nonneg _) (by norm_num)
      _ ≤ -framingForm (B p).1 a a * h.toStandard.gap (p, t) i.castSucc j := by
        rw [mul_comm]
        exact mul_le_mul hMi hgap (by norm_num) ((sq_nonneg _).trans hMi)
  · -- the gaps are at least their bound
    simp only [e₄, sub_zero, one_mul, zero_mul, add_zero]
    have hgap := h.gapBound_le_gap_toStandard p t i j
    have hsq : ∀ v : Fin n → ℝ, v i ^ 2 ≤ ‖v‖ ^ 2 := fun v ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
    have hrow' : h.toStandard.rows (p, t) a i ^ 2 ≤ ‖T‖ ^ 2 + ‖M‖ ^ 2 := hrow.trans (add_le_add
      ((mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans (hsq T))
      ((mul_le_of_le_one_left (sq_nonneg _) h₁').trans (hsq M)))
    have hmin : 0 ≤ min (-X.form p a a) (-framingForm (B p).1 a a) := by
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · exact (lt_min (neg_pos.2 ((h.shape p).neg_of_mem ha ha0))
          (neg_pos.2 ((isMorseShape_standard (B p)).neg_of_mem ha ha0))).le
    calc _ ≤ h.margin p * X.depth p * (‖T‖ ^ 2 + ‖M‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrow'
            (mul_nonneg (h.margin_pos p).le (h.admissible.depth_pos p).le)
      _ ≤ X.gapBound p * min (-X.form p a a) (-framingForm (B p).1 a a) := h.margin_mul_le p ha
      _ ≤ _ := by
        rw [mul_comm]
        refine mul_le_mul ?_ hgap (h.admissible.gapBound_pos p).le ?_
        · nlinarith [min_le_left (-X.form p a a) (-framingForm (B p).1 a a),
            min_le_right (-X.form p a a) (-framingForm (B p).1 a a)]
        · nlinarith [min_le_left (-X.form p a a) (-framingForm (B p).1 a a),
            min_le_right (-X.form p a a) (-framingForm (B p).1 a a)]

/-- While only the window shrinks, the lower cuts stay regular. -/
theorem regular_toStandard {p : P} {t : I} (ht : stepPhase 1 t = 0) {w : Coord (n + 1)}
    (hq : h.toStandard.times (w, p, t) ∈ h.toStandard.grid.span (p, t)) (i : Fin n)
    (j : Fin (k i.castSucc + 1))
    (hj : h.toStandard.times (w, p, t) i.castSucc ∈
      Icc (h.toStandard.grid.lo i.castSucc j (p, t)) (h.toStandard.grid.hi i.castSucc j (p, t)))
    (target : Coord (n + 1)) :
    ∃ v, ∀ r, i.castSucc ≤ r →
      profileDeriv h.toStandard.rows 0 h.toStandard.form (w, p, t) v r = target r := by
  have hz : ∀ j : ℕ, 1 < j → stepPhase j t = 0 := fun j hj ↦
    (stepPhase_eq_one_or hj t).resolve_left (by simp [ht])
  have hrows : h.toStandard.rows (p, t) = X.rows p := by simp [toStandard, ht]
  have hform : h.toStandard.form (p, t) = X.form p := by simp [toStandard, hz 2 (by norm_num)]
  have htimes : h.toStandard.times (w, p, t) = X.times (w, p) := funext fun r ↦ by
    have hcentre : h.toStandard.centre (p, t) = X.centre p := by
      simp [toStandard, hz 3 (by norm_num)]
    induction r using Fin.lastCases with
    | last => simp [times_last, hcentre, hform]
    | cast i => simp [times_castSucc, hcentre, hrows]
  have hend : ∀ r (e : C(P, ℝ)) (e₁ : ℝ), h.pathEnd r e e₁ (p, t) =
      X.centre p r + h.intervalScale r (p, t) * (e p - X.centre p r) := fun r e e₁ ↦ by
    simp [pathEnd, intervalPhase, apply_ite (fun f : C(I, ℝ) ↦ f t), hz 3 (by norm_num),
      hz 4 (by norm_num)]
  have hle : ∀ r, h.intervalScale r (p, t) ≤ 1 := fun r ↦ by
    unfold intervalScale
    split_ifs
    · have := mul_le_mul_of_nonneg_left (h.margin_le_one p) (stepPhase_mem 0 t).1
      change 1 - stepPhase 0 t + stepPhase 0 t * h.margin p ≤ 1
      linarith
    · rfl
  have hspan : X.times (w, p) ∈ X.grid.span p := fun r ↦ by
    obtain ⟨hl, hr⟩ := hq r
    rw [htimes] at hl hr
    simp only [toStandard, hend] at hl hr
    have h₁ := (X.grid.lo_lt_hi r _ p).trans (h.admissible.hi_lt p r 0 (h.admissible.slot_ends r).1)
    have h₂ := (h.admissible.lt_lo p r _ (h.admissible.slot_ends r).2).trans
      (X.grid.lo_lt_hi r _ p)
    constructor <;> nlinarith [hle r, h.intervalScale_pos r (p, t)]
  have hj' : X.times (w, p) i.castSucc ∈
      Icc (X.grid.lo i.castSucc j p) (X.grid.hi i.castSucc j p) := by
    rw [htimes] at hj
    simpa [toStandard, hend, intervalScale, Fin.castSucc_ne_last] using hj
  obtain ⟨v, hv⟩ := h.admissible.regular (w, p) hspan i j hj' target
  refine ⟨v, fun r hr ↦ (?_ : _ = profileDeriv X.rows 0 X.form (w, p) v r).trans (hv r hr)⟩
  induction r using Fin.lastCases with
  | last => simp only [profileDeriv_zero_last, hform]
  | cast i => simp only [profileDeriv_castSucc, hrows]

/-- **All stages are Morse data.** -/
theorem isMorseData_toStandard : h.toStandard.IsMorseData (B.comp ContinuousMap.fst) θ where
  admissible :=
    { toHasSlots := h.hasSlots_toStandard
      nondeg := fun q _ hu hf ↦ (h.shape_toStandard q).nondeg hu hf
      nondegenerate := fun q _ hu ↦ (h.shape_toStandard q).nondegenerate hu
      regular := by
        rintro ⟨w, p, t⟩ hq i j hj target
        rcases stepPhase_eq_one_or (show 0 < 1 by norm_num) t with e | e
        · exact (h.separatesAt_toStandard e).regular h.hasSlots_toStandard
            (h.shape_toStandard (p, t)) hq i j hj target
        · exact h.regular_toStandard e hq i j hj target }
  shape := h.shape_toStandard
  label := fun ⟨p, t⟩ i ↦ by
    change frameProjection (B p).1 ((1 - stepPhase 3 t) • X.label p (i.castLE (B p).le) +
      stepPhase 3 t • (standardMorse θ B).label p (i.castLE (B p).le)) = (B p).1 i
    rw [map_add, map_smul, map_smul, h.label p i, standardMorse_label,
      frameProjection_framing (B p).2, ← add_smul, sub_add_cancel, one_smul]

/-- The path starts at the data. -/
theorem sameAt_toStandard_zero (p : P) : h.toStandard.SameAt (p, 0) X p where
  lo_eq r j := by
    by_cases hr : r = Fin.last n <;> simp [toStandard, pathEnd, intervalPhase, intervalScale, hr]
  hi_eq r j := by
    by_cases hr : r = Fin.last n <;> simp [toStandard, pathEnd, intervalPhase, intervalScale, hr]
  centre_eq := by simp [toStandard]
  rows_eq := by simp [toStandard]
  form_eq := by simp [toStandard]
  label_eq := by simp [toStandard]

/-- The path ends at the standard model of the framings. -/
theorem sameAt_toStandard_one {Q : Type} [TopologicalSpace Q] {B' : C(Q, FramingSpace c (n + 1))}
    {p : P} {q : Q} (eB : B p = B' q) :
    h.toStandard.SameAt (p, 1) (standardMorse θ B') q where
  lo_eq r j := by
    by_cases hr : r = Fin.last n <;> simp [toStandard, pathEnd, intervalPhase, standardMorse,
      slotGrid, hr, stepPhase_one (show 3 ≤ 4 by norm_num), stepPhase_one (le_refl 4)]
  hi_eq r j := by
    by_cases hr : r = Fin.last n <;> simp [toStandard, pathEnd, intervalPhase, standardMorse,
      slotGrid, hr, stepPhase_one (show 3 ≤ 4 by norm_num), stepPhase_one (le_refl 4)]
  centre_eq := by simp [toStandard, standardMorse, stepPhase_one (show 3 ≤ 4 by norm_num)]
  rows_eq := by
    simp [toStandard, standardMorse, stepPhase_one (show 1 ≤ 4 by norm_num), standardRows_apply, eB]
  form_eq := by
    simp [toStandard, standardMorse, stepPhase_one (show 2 ≤ 4 by norm_num), eB]
  label_eq := by
    simp [toStandard, standardMorse, stepPhase_one (show 3 ≤ 4 by norm_num), framingLabel, eB]

/-- The paths are natural. -/
theorem sameAt_toStandard {Q : Type} [TopologicalSpace Q] {Y : QuadraticData n Q k}
    {B' : C(Q, FramingSpace c (n + 1))} (h' : Y.IsMorseData B' θ) {p : P} {q : Q}
    (e : X.SameAt p Y q) (eB : B p = B' q) (t : I) :
    h.toStandard.SameAt (p, t) h'.toStandard (q, t) := by
  have em := h.margin_congr h' e eB
  refine ⟨fun r j ↦ ?_, fun r j ↦ ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hr : r = Fin.last n <;>
      simp [toStandard, pathEnd, intervalPhase, intervalScale, hr, e.lo_eq, e.centre_eq, em]
  · by_cases hr : r = Fin.last n <;>
      simp [toStandard, pathEnd, intervalPhase, intervalScale, hr, e.hi_eq, e.centre_eq, em]
  · simp [toStandard, e.centre_eq]
  · simp [toStandard, e.rows_eq, standardRows_apply, eB]
  · simp [toStandard, e.form_eq, eB]
  · simp [toStandard, e.label_eq, standardMorse, framingLabel, eB]

end QuadraticData.IsMorseData

end CobordismGeneral.Generation
