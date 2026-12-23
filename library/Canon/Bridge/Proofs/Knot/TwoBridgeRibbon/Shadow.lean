import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.RibbonArc

/-!
# The shadow of a symmetric union

Seen from the front the two halves of the turned arc lie over one another only in the middles of
the letters, where each half repeats the crossing of the word, and in the middles of the two
minima, where the two halves pass one another on the line of height `0`.

## Main definitions

* `Canon.TwoBridgeRibbon.halfShadow`: the shadow of a half.
* `Canon.TwoBridgeRibbon.sheetPoint`: the point of a strand in the upper or lower half plane.
* `Canon.TwoBridgeRibbon.IsSpecial`: the times of the double points.

## Main results

* `Canon.TwoBridgeRibbon.isSpecial_of_halfShadow_eq`: there are no other double points.
* `Canon.TwoBridgeRibbon.exists_hasDerivAt_halfShadow`: the shadow is immersed.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Canon.TwoBridgeRibbon

open BraidWord SurgeryDiagram

variable {w : BraidWord 6} {j : Fin 6 → Fin 6} {b₁ b₃ e : Bool} {t u : ℝ}

/-- Whether a run is not turned over: the two middle runs are turned by half a turn. -/
def runSide (i : Fin 6) : Bool := ![true, true, false, false, true, true] i

/-- Whether the knot goes upwards along a run, in either half plane. -/
def runUp (i : Fin 6) : Bool := decide (Even (i : ℕ)) == runSide i

/-- The time on a run at a time along the braid. -/
def runTime (D : ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  i * (D + 1) + 2 + if Even i then D - u else u

/-- The shadow of the half `e` at a time. -/
def halfShadow (w : BraidWord 6) (j : Fin 6 → Fin 6) (b₁ b₃ e : Bool) (t : ℝ) : ℝ × ℝ :=
  ((place w j t).1, handed e * (cos (turning w b₁ b₃ t) * height (depthLength w) t))

/-- The point of the strand from the place `p` at a time along the braid, in the upper half plane
for `σ` true and in the lower one otherwise. -/
def sheetPoint (w : BraidWord 6) (σ : Bool) (p : Fin 6) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[drawnX w p u, handed σ * (2 + depthLength w - u), drawnZ stepWindow w p u]

/-- The times of the double points: the middles of the minima and those of a strand of a letter
in the middle of this letter. -/
def IsSpecial (w : BraidWord 6) (j : Fin 6 → Fin 6) (t : ℝ) : Prop :=
  (∃ i : Fin 5, ¬ Even (i : ℕ) ∧ t = turnTime (depthLength w) i + 1 / 2) ∨
    ∃ (k : Fin w.length) (i : Fin 6), t = runTime (depthLength w) i ((k : ℝ) + 1 / 2) ∧
      (placeBefore w k (j i) = BraidGroup.left (w.get k).1 ∨
        placeBefore w k (j i) = BraidGroup.right (w.get k).1)

/-- The sign of an equality of signs. -/
theorem handed_beq (a b : Bool) : handed (a == b) = handed a * handed b := by
  cases a <;> cases b <;> simp [handed]

/-- The middle of a letter is a time along the braid. -/
theorem letter_mem (k : Fin w.length) : (k : ℝ) + 1 / 2 ∈ Icc 0 (depthLength w) := by
  have : ((k : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast k.2
  exact ⟨by positivity, by unfold depthLength; linarith⟩

/-- The time on a run is on it, and is that of its time along the braid. -/
theorem runTime_spec (w : BraidWord 6) (i : Fin 6) (hu : u ∈ Icc 0 (depthLength w)) :
    runTime (depthLength w) i u ∈ Icc (runStart (depthLength w) i) (runEnd (depthLength w) i) ∧
      braidTime w (runTime (depthLength w) i u) = u := by
  have hD := depthLength_nonneg w
  obtain ⟨h₀, h₁⟩ := hu
  have hm : runTime (depthLength w) i u ∈
      Icc (runStart (depthLength w) i) (runEnd (depthLength w) i) := by
    fin_cases i <;> simp [runTime, runStart, runEnd, turnTime, totalTime, parity_simps] <;>
      constructor <;> linarith
  refine ⟨hm, ?_⟩
  rw [braidTime, height_run hD (by omega) hm]
  fin_cases i <;>
    simp [runTime, runLine, turnTime, totalTime, parity_simps] <;>
    (try simp (disch := (refine le_of_not_gt fun hh => ?_; linarith)) only [foot_of_one_le]) <;>
    ring

/-- A time of a run within the levels of the braid is that of its time along the braid. -/
theorem eq_runTime {i : Fin 6}
    (ht : t ∈ Icc (runStart (depthLength w) i) (runEnd (depthLength w) i))
    (hu : braidTime w t ∈ Icc 0 (depthLength w)) :
    t = runTime (depthLength w) i (braidTime w t) := by
  obtain ⟨hm, he⟩ := runTime_spec w i hu
  refine height_injOn_run (depthLength_nonneg w) (by omega) ht hm ?_
  simp only [braidTime] at he ⊢
  linarith

/-- On a run the turn is by a multiple of half a turn. -/
theorem turning_run (b₁ b₃ : Bool) {i : Fin 6}
    (ht : t ∈ Icc (runStart (depthLength w) i) (runEnd (depthLength w) i)) :
    sin (turning w b₁ b₃ t) = 0 ∧ cos (turning w b₁ b₃ t) = handed (runSide i) := by
  have hD := depthLength_nonneg w
  obtain ⟨h₀, h₁⟩ := ht
  fin_cases i <;>
    simp [runStart, runEnd, turnTime, totalTime] at h₀ h₁ <;>
    simp only [turning, turnTime] <;> norm_num <;>
    simp (disch := (refine le_of_not_gt fun hh => ?_; linarith)) only
      [smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le] <;>
    cases b₁ <;> cases b₃ <;> simp [handed, runSide] <;> norm_num [mul_comm π]

/-- On a run the half `e` follows the strand in one half plane. -/
theorem halfPoint_runTime (i : Fin 6) (hu : u ∈ Icc 0 (depthLength w)) :
    halfPoint w j b₁ b₃ (handed e) (runTime (depthLength w) i u) =
      sheetPoint w (e == runSide i) (j i) u := by
  obtain ⟨hm, hb⟩ := runTime_spec w i hu
  obtain ⟨hs, hc⟩ := turning_run b₁ b₃ hm
  have hh : height (depthLength w) (runTime (depthLength w) i u) = 2 + depthLength w - u := by
    rw [braidTime] at hb
    linarith
  simp only [halfPoint, sheetPoint, place_run w j i hm, strandAt, hb, hs, hc, hh, handed_beq]
  ring_nf

/-- A special time is below or within the braid, off the whole numbers. -/
theorem IsSpecial.braidTime (h : IsSpecial w j t) :
    depthLength w < TwoBridgeRibbon.braidTime w t ∨
      ∃ k : ℕ, TwoBridgeRibbon.braidTime w t = (k : ℝ) + 1 / 2 := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨k, i, rfl, -⟩
  · left
    have := low_or_high (w := w) (i := i) (t := turnTime (depthLength w) i + 1 / 2)
      (by constructor <;> norm_num)
    rwa [if_neg hi] at this
  · exact .inr ⟨k, (runTime_spec w i (letter_mem k)).2⟩

/-- A special time of a run is in the middle of a letter of its strand. -/
theorem IsSpecial.of_runTime {i : Fin 6}
    (hu : u ∈ Icc 0 (depthLength w)) (h : IsSpecial w j (runTime (depthLength w) i u)) :
    ∃ k : Fin w.length, u = (k : ℝ) + 1 / 2 ∧
      (placeBefore w k (j i) = BraidGroup.left (w.get k).1 ∨
        placeBefore w k (j i) = BraidGroup.right (w.get k).1) := by
  obtain ⟨hm, hb⟩ := runTime_spec w i hu
  rcases h with ⟨l, hl, e'⟩ | ⟨k, i', e', hk⟩
  · have := low_or_high (w := w) (i := l) (t := turnTime (depthLength w) l + 1 / 2)
      (by constructor <;> norm_num)
    rw [if_neg hl, ← e', hb] at this
    linarith [hu.2]
  · obtain ⟨hm', hb'⟩ := runTime_spec w i' (letter_mem k)
    rw [e'] at hb hm
    refine ⟨k, hb.symm.trans hb', ?_⟩
    have hD := depthLength_nonneg w
    obtain rfl : i = i' := by
      by_contra hne
      obtain ⟨a₀, a₁⟩ := hm
      obtain ⟨c₀, c₁⟩ := hm'
      fin_cases i <;> fin_cases i' <;>
        first
          | exact hne rfl
          | (simp [runStart, runEnd, turnTime, totalTime] at a₀ a₁ c₀ c₁; linarith)
    exact hk

/-- Where the arc is turned by a quarter of a turn it is in the middle of a minimum. -/
theorem eq_middle_of_cos {i : Fin 5} (hi : ¬ Even (i : ℕ))
    (ht : t - turnTime (depthLength w) i ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hc : cos (turning w b₁ b₃ t) = 0) : t = turnTime (depthLength w) i + 1 / 2 := by
  have hD := depthLength_nonneg w
  obtain ⟨h₀, h₁⟩ := ht
  set v := 2 * (t - turnTime (depthLength w) i) - 1 / 2 with hv
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have key : cos (π * smoothTransition v) = 0 := by
    fin_cases i <;> simp [parity_simps] at hi
    · have hz : smoothTransition (2 * (t - turnTime (depthLength w) 3) - 1 / 2) = 0 :=
        smoothTransition.zero_of_nonpos (by simp [turnTime] at h₁ ⊢; linarith)
      rw [turning, hz] at hc
      cases b₁ <;> simpa [handed, hv] using hc
    · have hz : smoothTransition (2 * (t - turnTime (depthLength w) 1) - 1 / 2) = 1 :=
        smoothTransition.one_of_one_le (by simp [turnTime] at h₀ ⊢; linarith)
      rw [turning, hz] at hc
      cases b₁ <;> cases b₃ <;> simpa [handed, hv, mul_add, cos_add] using hc
  have hS : smoothTransition v = 1 / 2 := by
    have hs := smoothTransition.nonneg v
    have hs' := smoothTransition.le_one v
    have := injOn_cos (x₁ := π * smoothTransition v) (x₂ := π / 2)
      ⟨by positivity, mul_le_of_le_one_right pi_pos.le hs'⟩
      ⟨by positivity, by linarith [pi_pos]⟩ (key.trans cos_pi_div_two.symm)
    field_simp at this
    linarith
  have := smoothTransition_strictMonoOn.injOn (Ioo_subset_Icc_self hv')
    (x₂ := 1 / 2) (by norm_num) (hS.trans smoothTransition_half.symm)
  linarith

/-- The height is positive or the time is one of the two ends. -/
theorem height_pos_or_end (ht : t ∈ Icc 0 (totalTime (depthLength w))) :
    0 < height (depthLength w) t ∨ t = 0 ∨ t = totalTime (depthLength w) := by
  rcases ht.1.eq_or_lt with h | h
  · exact .inr (.inl h.symm)
  rcases ht.2.eq_or_lt with h' | h'
  · exact .inr (.inr h')
  exact .inl (height_pos (depthLength_nonneg w) ⟨h, h'⟩)

/-- **Two parameters with one shadow** are one parameter or are special. -/
theorem isSpecial_of_halfShadow_eq (ho : IsPathOrder w j) {e' : Bool} {t' : ℝ}
    (ht : t ∈ Icc 0 (totalTime (depthLength w))) (ht' : t' ∈ Icc 0 (totalTime (depthLength w)))
    (h : halfShadow w j b₁ b₃ e t = halfShadow w j b₁ b₃ e' t')
    (hne : ¬ (t = t' ∧ (e = e' ∨ t = 0 ∨ t = totalTime (depthLength w)))) :
    IsSpecial w j t := by
  have hD := depthLength_nonneg w
  obtain ⟨hx, hy⟩ := Prod.ext_iff.1 h
  change (place w j t).1 = (place w j t').1 at hx
  change handed e * (cos _ * _) = handed e' * (cos _ * _) at hy
  have h0 : ∀ {s}, s ∈ Icc 0 (totalTime (depthLength w)) → 0 ≤ height (depthLength w) s := by
    intro s hs
    rcases height_pos_or_end hs with h | rfl | rfl
    exacts [h.le, (height_zero hD).ge, (height_totalTime hD).ge]
  have habs : |cos (turning w b₁ b₃ t)| * height (depthLength w) t =
      |cos (turning w b₁ b₃ t')| * height (depthLength w) t' := by
    have := congrArg abs hy
    simpa [abs_mul, handed, apply_ite abs, abs_of_nonneg (h0 ht), abs_of_nonneg (h0 ht')] using this
  -- at equal times and opposite halves the turn is a quarter
  have same : t = t' → ∀ {i : Fin 5}, ¬ Even (i : ℕ) →
      t - turnTime (depthLength w) i ∈ Ioo (1 / 4 : ℝ) (3 / 4) → IsSpecial w j t := by
    intro hh i hi hw
    subst hh
    have hee : e ≠ e' := fun he => hne ⟨rfl, .inl he⟩
    have hpos : 0 < height (depthLength w) t := by
      have := height_turn hD (i := i) (t := t) (by omega) ⟨by linarith [hw.1], by linarith [hw.2]⟩
      rw [if_neg hi] at this
      have hr := turnReach_nonneg (v := t - turnTime (depthLength w) i) (by linarith [hw.1])
        (by linarith [hw.2])
      rcases height_pos_or_end ht with h | h | h
      · exact h
      all_goals
        exfalso
        rw [h] at hw
        obtain ⟨a, b⟩ := hw
        fin_cases i <;> simp [turnTime, totalTime] at a b hi ⊢ <;> linarith
    refine .inl ⟨i, hi, eq_middle_of_cos (b₁ := b₁) (b₃ := b₃) hi hw ?_⟩
    have : handed e' = - handed e := by cases e <;> cases e' <;> simp_all [handed]
    rw [this] at hy
    have hcz : handed e * (cos (turning w b₁ b₃ t) * height (depthLength w) t) = 0 := by linarith
    cases e <;> simpa [handed, hpos.ne'] using hcz
  by_cases hs : sin (turning w b₁ b₃ t) = 0
  · have hc1 : |cos (turning w b₁ b₃ t)| = 1 := by
      rcases sin_eq_zero_iff_cos_eq.1 hs with h | h <;> simp [h]
    by_cases hs' : sin (turning w b₁ b₃ t') = 0
    · have hc1' : |cos (turning w b₁ b₃ t')| = 1 := by
        rcases sin_eq_zero_iff_cos_eq.1 hs' with h | h <;> simp [h]
      rw [hc1, hc1', one_mul, one_mul] at habs
      rcases arc_meet ho ht ht' habs hx with rfl | ⟨i, i', k, hi, -, -, hk, hlr⟩
      · rcases height_pos_or_end ht with hpos | hend
        · refine absurd ⟨rfl, .inl ?_⟩ hne
          have hcn : cos (turning w b₁ b₃ t) ≠ 0 := fun h => by simp [h] at hc1
          have := mul_right_cancel₀ (mul_ne_zero hcn hpos.ne') hy
          cases e <;> cases e' <;> first | rfl | norm_num [handed] at this
        · exact absurd ⟨rfl, .inr hend⟩ hne
      · refine .inr ⟨k, i, ?_, hlr⟩
        rw [← hk]
        exact eq_runTime hi (hk ▸ letter_mem k)
    · obtain ⟨i, hi, hw⟩ := exists_window hs'
      have hle : height (depthLength w) t ≤ height (depthLength w) t' := by
        rw [hc1, one_mul] at habs
        rw [habs]
        exact mul_le_of_le_one_left (h0 ht') (abs_cos_le_one _)
      have := window_separated ho hi ⟨by linarith [hw.1], by linarith [hw.2]⟩ ht hx.symm hle
      exact absurd (this ▸ hs) hs'
  · obtain ⟨i, hi, hw⟩ := exists_window hs
    rcases le_total (height (depthLength w) t') (height (depthLength w) t) with hle | hle
    · exact same (window_separated ho hi ⟨by linarith [hw.1], by linarith [hw.2]⟩ ht' hx hle) hi hw
    · by_cases hs' : sin (turning w b₁ b₃ t') = 0
      · have hc1' : |cos (turning w b₁ b₃ t')| = 1 := by
          rcases sin_eq_zero_iff_cos_eq.1 hs' with h | h <;> simp [h]
        have hle' : height (depthLength w) t' ≤ height (depthLength w) t := by
          rw [hc1', one_mul] at habs
          rw [← habs]
          exact mul_le_of_le_one_left (h0 ht) (abs_cos_le_one _)
        exact same (window_separated ho hi ⟨by linarith [hw.1], by linarith [hw.2]⟩ ht' hx hle') hi
          hw
      · obtain ⟨i', hi', hw'⟩ := exists_window hs'
        exact same (window_separated ho hi' ⟨by linarith [hw'.1], by linarith [hw'.2]⟩ ht hx.symm
          hle).symm hi hw

/-- In a turn the place moves as its step does. -/
theorem hasDerivAt_place_turn {i : Fin 5} {σ : Bool}
    (hσ : ∀ t, t - turnTime (depthLength w) i ∈ Icc (0 : ℝ) 1 →
      place w j t = ((2 * turnPair w j i + 1 : ℝ) + if σ then turnStep w i t
        else 1 - turnStep w i t, 0))
    (ht : t - turnTime (depthLength w) i ∈ Ioo 0 1) :
    HasDerivAt (fun s => (place w j s).1)
      (handed σ * deriv smoothTransition (t - turnTime (depthLength w) i)) t := by
  have hT : HasDerivAt (fun s => turnStep w i s)
      (deriv smoothTransition (t - turnTime (depthLength w) i)) t :=
    (hasDerivAt_smoothTransition _).comp_sub_const t _
  have hev : ∀ᶠ s in 𝓝 t, (place w j s).1 = (2 * turnPair w j i + 1 : ℝ) +
      if σ then turnStep w i s else 1 - turnStep w i s := by
    filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually
      (Ioo_mem_nhds ht.1 ht.2)] with s hs
    simp [hσ s (Ioo_subset_Icc_self hs)]
  cases σ
  · refine ((((hT.const_sub 1).const_add (2 * turnPair w j i + 1 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun s hs => by simpa using hs))).congr_deriv ?_
    simp [handed]
  · refine ((hT.const_add (2 * turnPair w j i + 1 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun s hs => by simpa using hs)).congr_deriv ?_
    simp [handed]

/-- The shadow of each half is immersed. -/
theorem exists_hasDerivAt_halfShadow (ho : IsPathOrder w j) (e : Bool)
    (ht : t ∈ Icc 0 (totalTime (depthLength w))) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ HasDerivAt (halfShadow w j b₁ b₃ e) v t := by
  have hD := depthLength_nonneg w
  have hx : HasDerivAt (fun s => (place w j s).1) (deriv (fun s => (place w j s).1) t) t :=
    ((contDiff_place.fst).differentiable (by simp) t).hasDerivAt
  have hθ : HasDerivAt (turning w b₁ b₃) (deriv (turning w b₁ b₃) t) t :=
    ((contDiff_turning b₁ b₃).differentiable (by simp) t).hasDerivAt
  refine ⟨_, fun h0 => ?_,
    hx.prodMk ((hθ.cos.fun_mul (hasDerivAt_height hD t)).const_mul (handed e))⟩
  obtain ⟨hx0, hy0⟩ := Prod.mk.inj h0
  have turn : ∀ i : Fin 5, t - turnTime (depthLength w) i ∈ Ioo 0 1 → False := fun i hi => by
    obtain ⟨σ, hσ⟩ := exists_place_turn ho i
    have := (hasDerivAt_place_turn hσ hi).deriv.symm.trans hx0
    refine mul_ne_zero ?_ (deriv_smoothTransition_pos hi.1 hi.2).ne' this
    cases σ <;> simp [handed]
  by_cases hs : sin (turning w b₁ b₃ t) = 0
  · have hH : height' (depthLength w) t = 0 := by
      have hy : cos (turning w b₁ b₃ t) * height' (depthLength w) t = 0 := by
        cases e <;> simpa [hs, handed] using hy0
      refine (mul_eq_zero.1 hy).resolve_left fun hc => ?_
      nlinarith [sin_sq_add_cos_sq (turning w b₁ b₃ t)]
    obtain ⟨i, hi, hti⟩ := exists_turn_of_height'_eq_zero hD ht hH
    exact turn ⟨i, by omega⟩ (by rw [hti]; constructor <;> norm_num)
  · obtain ⟨i, -, hi⟩ := exists_window hs
    exact turn i ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- In the middle of a letter the shadow crosses straight. -/
theorem hasDerivAt_halfShadow_letter (k : Fin w.length) (i : Fin 6) :
    HasDerivAt (halfShadow w j b₁ b₃ e)
      ((-runSign i) • ((((Equiv.swap (BraidGroup.left (w.get k).1) (BraidGroup.right (w.get k).1)
          (placeBefore w k (j i)) : Fin 6) : ℕ) : ℝ) - ((placeBefore w k (j i) : ℕ) : ℝ),
        -handed (e == runSide i)))
      (runTime (depthLength w) i ((k : ℝ) + 1 / 2)) := by
  have hD := depthLength_nonneg w
  set t₀ := runTime (depthLength w) i ((k : ℝ) + 1 / 2)
  set P := placeBefore w k (j i)
  set Q := Equiv.swap (BraidGroup.left (w.get k).1) (BraidGroup.right (w.get k).1) P
  set u : ℝ → ℝ := fun t => (k : ℝ) + 1 / 2 + -runSign i * (t - t₀) with hu
  have hu' : HasDerivAt u (-runSign i) t₀ :=
    ((((hasDerivAt_id t₀).sub_const t₀).const_mul (-runSign i)).const_add _).congr_deriv (by simp)
  have hk : ((k : ℕ) : ℝ) + 1 ≤ depthLength w := by
    unfold depthLength
    exact_mod_cast k.2
  have hev : halfShadow w j b₁ b₃ e =ᶠ[𝓝 t₀] fun t =>
      ((P : ℝ) + 1 + ((Q : ℝ) - P) * (u t - (k : ℕ)),
        handed (e == runSide i) * (2 + depthLength w - u t)) := by
    filter_upwards [Metric.ball_mem_nhds t₀ (show (0 : ℝ) < 1 / 8 by norm_num)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hut : |u t - ((k : ℕ) + 1 / 2)| ≤ 1 / 8 := by
      rw [hu]
      simpa [abs_mul, runSign] using ht.le
    obtain ⟨a, b⟩ := abs_le.1 hut
    have hmem : u t ∈ Icc 0 (depthLength w) :=
      ⟨by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ _)], by linarith⟩
    have heq : runTime (depthLength w) i (u t) = t := by
      fin_cases i <;> simp [hu, t₀, runTime, runSign, parity_simps] <;> ring
    obtain ⟨hm, hb⟩ := runTime_spec w i hmem
    have hh : height (depthLength w) (runTime (depthLength w) i (u t)) =
        2 + depthLength w - u t := by
      rw [braidTime] at hb
      linarith
    conv_lhs => rw [← heq]
    rw [halfShadow, place_run w j i hm, (turning_run b₁ b₃ hm).2, hh, strandAt, hb,
      drawnX_layer w k (j i) ⟨by linarith, by linarith⟩,
      diagStep_eq_self (by rw [show u t - (k : ℕ) - 1 / 2 = u t - ((k : ℕ) + 1 / 2) by ring]
                           exact hut), handed_beq]
    simp only [P, Q]
    ring_nf
  refine ((((hu'.sub_const _).const_mul _).const_add _).prodMk
    ((hu'.const_sub _).const_mul _)).congr_of_eventuallyEq hev |>.congr_deriv ?_
  simp [Prod.smul_mk]
  constructor <;> ring

/-- In the middle of a minimum the two halves cross with slopes of one sign against their hands. -/
theorem middle_spec (b₁ b₃ e : Bool) {i : Fin 5} (hi : ¬ Even (i : ℕ)) {σ : Bool}
    (hσ : ∀ t, t - turnTime (depthLength w) i ∈ Icc (0 : ℝ) 1 →
      place w j t = ((2 * turnPair w j i + 1 : ℝ) + if σ then turnStep w i t
        else 1 - turnStep w i t, 0)) :
    halfPoint w j b₁ b₃ (handed e) (turnTime (depthLength w) i + 1 / 2) =
        !₂[(2 * turnPair w j i + 3 / 2 : ℝ), 0, -(3 / 2) * handed (e == decide ((i : ℕ) = 1)) *
          handed (if (i : ℕ) = 1 then b₁ else b₃)] ∧
      HasDerivAt (halfShadow w j b₁ b₃ e)
        (2 * handed σ, -(6 * π) * handed (e == decide ((i : ℕ) = 1)))
        (turnTime (depthLength w) i + 1 / 2) := by
  have hD := depthLength_nonneg w
  set t₀ := turnTime (depthLength w) i + 1 / 2 with ht₀
  have hv : t₀ - turnTime (depthLength w) i = 1 / 2 := by rw [ht₀]; ring
  have hT : t₀ - turnTime (depthLength w) i ∈ Ioo 0 1 := by rw [hv]; norm_num
  have hH : height (depthLength w) t₀ = 3 / 2 := by
    rw [height_turn hD (i := i) (by omega) (Ioo_subset_Icc_self hT), if_neg hi, hv, turnReach_half]
    norm_num
  have hpl : place w j t₀ = ((2 * turnPair w j i + 3 / 2 : ℝ), 0) := by
    rw [hσ _ (Ioo_subset_Icc_self hT), turnStep, hv, smoothTransition_half]
    cases σ <;> norm_num <;> ring
  have hs := fun (l : ℕ) => (hasDerivAt_smoothTransition
    (2 * (t₀ - turnTime (depthLength w) l) - 1 / 2)).comp t₀
      ((((hasDerivAt_id t₀).sub_const _).const_mul 2).sub_const _)
  have hθ : HasDerivAt (turning w b₁ b₃) (π * (4 * handed (if (i : ℕ) = 1 then b₁ else b₃))) t₀ ∧
      turning w b₁ b₃ t₀ = if (i : ℕ) = 1 then π / 2 * handed b₁
        else π * handed b₁ + π / 2 * handed b₃ := by
    have hd := (((hs 1).const_mul (handed b₁)).fun_add ((hs 3).const_mul (handed b₃))).const_mul π
    have h2 := smoothTransition_hasDerivAt_half.deriv
    fin_cases i <;> simp [parity_simps] at hi
    · have e1 : 2 * (t₀ - turnTime (depthLength w) 1) - 1 / 2 = 1 / 2 := by
        simp [ht₀]; norm_num
      have e3 : 2 * (t₀ - turnTime (depthLength w) 3) - 1 / 2 ≤ 0 := by
        simp [ht₀, turnTime]; linarith
      refine ⟨hd.congr_deriv ?_, ?_⟩
      · rw [e1, h2, deriv_smoothTransition_eq_zero (.inl e3)]
        simp; ring
      · rw [turning, e1, smoothTransition_half, smoothTransition.zero_of_nonpos e3]
        simp; ring
    · have e3 : 2 * (t₀ - turnTime (depthLength w) 3) - 1 / 2 = 1 / 2 := by
        simp [ht₀]; norm_num
      have e1 : 1 ≤ 2 * (t₀ - turnTime (depthLength w) 1) - 1 / 2 := by
        simp [ht₀, turnTime]; linarith
      refine ⟨hd.congr_deriv ?_, ?_⟩
      · rw [e3, h2, deriv_smoothTransition_eq_zero (.inr e1)]
        simp; ring
      · rw [turning, e3, smoothTransition_half, smoothTransition.one_of_one_le e1]
        simp; ring
  have hsc : cos (turning w b₁ b₃ t₀) = 0 ∧ sin (turning w b₁ b₃ t₀) =
      handed (decide ((i : ℕ) = 1)) * handed (if (i : ℕ) = 1 then b₁ else b₃) := by
    rw [hθ.2]
    by_cases h : (i : ℕ) = 1
    · cases b₁ <;> simp [h, handed]
    · cases b₁ <;> cases b₃ <;> simp [h, handed, cos_add, sin_add]
  refine ⟨?_, ?_⟩
  · rw [halfPoint, hpl, hsc.1, hsc.2, hH, handed_beq]
    simp
    ring_nf
  · refine ((hasDerivAt_place_turn hσ hT).prodMk
      ((hθ.1.cos.fun_mul (hasDerivAt_height hD t₀)).const_mul (handed e))).congr_deriv ?_
    rw [hv, smoothTransition_hasDerivAt_half.deriv, hsc.1, hsc.2, hH, handed_beq]
    refine Prod.ext (by ring) ?_
    cases e <;> by_cases h : (i : ℕ) = 1 <;> cases b₁ <;> cases b₃ <;> norm_num [h, handed] <;> ring

end Canon.TwoBridgeRibbon

end
