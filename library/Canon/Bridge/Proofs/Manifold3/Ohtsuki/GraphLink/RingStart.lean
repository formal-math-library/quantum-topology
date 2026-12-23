/-
The planar link at the end of the node isotopy as curves in the planes of the strands.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.HalfPath
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RingLink

/-!
# The planar link as rings

The two halves of a band each turn by a half turn about the axis, and their turns fit at the
joins up to whole turns, so the planar link is given by paths in the planes of the strands that
never turn back.

## Main results

* `GraphLink.exists_glue_halves`: functions on two halves make one function on the line.
* `GraphLink.halfTurn_join`: the turns at the joins.
* `GraphLink.exists_ringPath`: **the paths of the planar link.**
-/

noncomputable section

open Set Function Real Filter
open scoped ContDiff Topology

namespace Manifold3.GraphLink

open Canon.UnknotTube (V)
open Canon.StrandSystem (sweep sweep_eq_sweep sweep_add_int)
open Clasper.GraphLink (axialA axialB axialBound)

variable {N d : ℕ}

/-! ### Gluing -/

/-- A continuous function with whole values on an interval is constant there. -/
theorem eq_of_continuousOn_of_int {D : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hD : ContinuousOn D s) (hint : ∀ x ∈ s, ∃ n : ℤ, D x = n) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : D x = D y := by
  by_contra hne
  wlog hlt : D x < D y generalizing x y
  · exact this hy hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨m, hm⟩ := hint x hx
  obtain ⟨n, hn⟩ := hint y hy
  rw [hm, hn, Int.cast_lt] at hlt
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 hlt
  obtain ⟨z, hz, hzv⟩ := hs.intermediate_value hx hy hD
    (show (m : ℝ) + 1 / 2 ∈ Icc (D x) (D y) by rw [hm, hn]; constructor <;> linarith)
  obtain ⟨l, hl⟩ := hint z hz
  rw [hl] at hzv
  have h2 : (2 * l : ℤ) = 2 * m + 1 := by exact_mod_cast (by linarith : (2 * l : ℝ) = 2 * m + 1)
  omega

/-- Two smooth functions for the two halves of a period that fit at the joins up to the increase
`δ` per period make one smooth function. -/
theorem exists_glue_halves {F : Bool → ℝ → ℝ} {τ δ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2)
    (hF : ∀ b, ContDiff ℝ ∞ (F b))
    (h₀ : ∀ t, |t| < τ → F false (1 / 2 + t) = F true t)
    (h₁ : ∀ t, |t| < τ → F true (1 / 2 + t) = F false t + δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ (n : ℤ) (b : Bool), ∀ r ∈ Ico (0 : ℝ) (1 / 2),
        g (cond b (1 / 2) 0 + r + n) = F b r + n * δ) ∧
      (∀ s, g (s + 1) = g s + δ) ∧ ((∀ b, Monotone (F b)) → Monotone g) := by
  set g : ℝ → ℝ := fun s =>
    (if Int.fract s < 1 / 2 then F false (Int.fract s) else F true (Int.fract s - 1 / 2)) +
      ⌊s⌋ * δ
  have hadd : ∀ s (n : ℤ), g (s + n) = g s + n * δ := fun s n => by
    simp only [g, Int.fract_add_intCast, Int.floor_add_intCast]
    push_cast
    ring
  have hbase : ∀ (b : Bool), ∀ r ∈ Ico (0 : ℝ) (1 / 2), g (cond b (1 / 2) 0 + r) = F b r := by
    rintro b r ⟨r0, r1⟩
    have hm : cond b (1 / 2) 0 + r ∈ Ico (0 : ℝ) 1 := by
      cases b <;> constructor <;> simp <;> linarith
    have hfl : ⌊cond b (1 / 2) 0 + r⌋ = 0 := Int.floor_eq_zero_iff.2 hm
    cases b
    · simp only [cond_false, zero_add] at hm hfl ⊢
      simp only [g, Int.fract_eq_self.2 hm, hfl, Int.cast_zero, zero_mul, add_zero, if_pos r1]
    · simp only [cond_true] at hm hfl ⊢
      simp only [g, Int.fract_eq_self.2 hm, hfl, Int.cast_zero, zero_mul, add_zero]
      rw [if_neg (by linarith), add_sub_cancel_left]
  have hext : ∀ (b : Bool), ∀ r ∈ Ioo (-τ) (1 / 2 + τ), g (cond b (1 / 2) 0 + r) = F b r := by
    rintro b r ⟨r0, r1⟩
    rcases lt_or_ge r 0 with hr | hr
    · have hj : |r| < τ := abs_lt.2 ⟨r0, by linarith⟩
      have e := hbase (!b) (1 / 2 + r) ⟨by linarith, by linarith⟩
      cases b
      · simp only [cond_false, zero_add, Bool.not_false, cond_true] at e ⊢
        have := hadd r 1
        rw [Int.cast_one, show r + 1 = 1 / 2 + (1 / 2 + r) by ring, e, h₁ r hj] at this
        linarith
      · simp only [cond_false, zero_add, Bool.not_true, cond_true] at e ⊢
        rw [e, h₀ r hj]
    rcases lt_or_ge r (1 / 2) with hr' | hr'
    · exact hbase b r ⟨hr, hr'⟩
    have hj : |r - 1 / 2| < τ := abs_lt.2 ⟨by linarith, by linarith⟩
    have e := hbase (!b) (r - 1 / 2) ⟨by linarith, by linarith⟩
    have er : r = 1 / 2 + (r - 1 / 2) := by ring
    cases b
    · simp only [cond_false, zero_add, Bool.not_false, cond_true] at e ⊢
      rw [← er] at e
      rw [e]
      conv_rhs => rw [er, h₀ _ hj]
    · simp only [cond_false, zero_add, Bool.not_true, cond_true] at e ⊢
      rw [show 1 / 2 + r = r - 1 / 2 + ((1 : ℤ) : ℝ) by push_cast; ring, hadd, e]
      conv_rhs => rw [er, h₁ _ hj]
      simp
  have hloc : ∀ s, ∃ (b : Bool) (e C : ℝ), g =ᶠ[𝓝 s] fun x => F b (x - e) + C := fun s => by
    obtain ⟨b, r, n, ⟨r0, r1⟩, rfl⟩ := exists_half s
    refine ⟨b, cond b (1 / 2) 0 + n, n * δ, ?_⟩
    have hc : Continuous fun x : ℝ => x - (cond b (1 / 2) 0 + (n : ℝ)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (a := -τ) (b := 1 / 2 + τ) (by linarith) (by linarith))] with x hx
    rw [← hext b _ hx, ← hadd]
    congr 1
    ring
  refine ⟨g, contDiff_iff_contDiffAt.2 fun s => ?_, fun n b r hr => by rw [hadd, hbase b r hr],
    fun s => by simpa using hadd s 1, fun hm => ?_⟩
  · obtain ⟨b, e, C, he⟩ := hloc s
    exact (((hF b).comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
      |>.congr_of_eventuallyEq he
  · have hd : Differentiable ℝ g := fun s => by
      obtain ⟨b, e, C, he⟩ := hloc s
      exact ((((hF b).differentiable (by simp)).comp
        (differentiable_id.sub (differentiable_const e))).add_const C s).congr_of_eventuallyEq he
    refine monotone_of_deriv_nonneg hd fun s => ?_
    obtain ⟨b, e, C, he⟩ := hloc s
    rw [he.deriv_eq]
    have : Monotone fun x => F b (x - e) + C := fun x y hxy => by
      simp only
      linarith [hm b (show x - e ≤ y - e by linarith)]
    exact this.deriv_nonneg

/-! ### A half in the plane of its strand -/

/-- For `|β| < 1` the arctangent is less than a quarter of `π` in absolute value. -/
theorem abs_arctan_div_pi_lt {β : ℝ} (h : |β| < 1) : |arctan β / π| < 1 / 4 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have a1 := arctan_strictMono h1
  have a2 := arctan_strictMono h2
  rw [arctan_neg, arctan_one] at a1
  rw [arctan_one] at a2
  rw [abs_lt, lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor <;> linarith

/-- The coordinate across of a turn near that of the line. -/
theorem windowAcross_clock (v : Fin d) (b : Bool) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4)
    (j : Fin 3) {B : ℝ} (hB : |B| ≤ 1) (n : ℤ) :
    windowAcross v b s j
      (slotClock d v b s (slotTime j) + dirSign b * lineSign j * s * B / (5 * d) + n) = B := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast v.pos
  have hlt : |dirSign b * lineSign j * s * B / (5 * d)| < 1 / 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_dirSign,
      show |lineSign j| = 1 by fin_cases j <;> simp [lineSign], one_mul, one_mul, abs_of_pos hs,
      abs_of_pos (by linarith : (0 : ℝ) < 5 * d), div_lt_iff₀ (by linarith)]
    nlinarith [abs_nonneg B]
  have h1 : dirSign b * lineSign j * (dirSign b * lineSign j) = 1 := by
    rw [mul_mul_mul_comm, lineSign_mul_self]; cases b <;> simp [dirSign]
  rw [windowAcross_add_int, windowAcross, add_sub_cancel_left]
  set z := dirSign b * lineSign j * s * B / (5 * d) with hz
  obtain ⟨a, a'⟩ := abs_lt.1 hlt
  have e : round z = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [e, Int.cast_zero, sub_zero, hz]
  field_simp
  linear_combination B * h1

variable {Λ : SlotLayout d N} {fw : Fin d → Bool} {k c ε : ℝ} {β : Fin d × Fin 3 → ℝ} {φ : ℝ}
  (h : IsChartData Λ fw k c ε β)
include h

/-- Short of the line a half is within half of its window. -/
theorem abs_mul_axialB_le (hφ : φ ∈ Ioo 0 (2 * π)) : |k * axialB φ| ≤ ε / 2 := by
  rw [abs_mul, abs_of_pos h.scale_pos]
  nlinarith [mul_le_mul_of_nonneg_left (abs_axialB_le hφ) h.scale_pos.le, h.scale_le_window,
    h.scale_pos]

/-- **In the window the coordinate across is that of the slot.** -/
theorem windowAcross_halfTurn (a : Fin d × Fin 3) (hφ : φ ∈ Ioo 0 (2 * π))
    (hx : halfX φ ≤ 639 / 250) (n : ℤ) :
    windowAcross a.1 (fw a.1) c a.2 (halfTurn fw k c β a φ + n) = k * axialB φ := by
  rw [halfTurn_eq_window hx, windowAcross_clock a.1 (fw a.1) h.speed_pos h.speed_le a.2
    ((abs_mul_axialB_le h hφ).trans (by linarith [h.window_le])) n]

omit h in
/-- On the range of a half the abscissa is at most `13 / 5`. -/
theorem halfX_mem_range (hφ : φ ∈ Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13))) :
    φ ∈ Ioo 0 (2 * π) ∧ halfX φ ≤ 13 / 5 := by
  refine ⟨arctan_range_subset hφ, ?_⟩
  have := (mem_range_iff 3 (arctan_range_subset hφ)).2 hφ
  rwa [nodeRadius_three] at this

/-- A half has a negative radial coordinate only short of its line, within its window. -/
theorem window_of_halfRadial_neg (a : Fin d × Fin 3)
    (hφ : φ ∈ Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13)))
    (hρ : halfRadial fw k c β a φ < 0) (n : ℤ) :
    halfX φ < 51 / 20 ∧
      |windowAcross a.1 (fw a.1) c a.2 (halfTurn fw k c β a φ + n)| ≤ ε / 2 := by
  obtain ⟨hJ, hx'⟩ := halfX_mem_range hφ
  have hx : halfX φ < 51 / 20 :=
    lt_of_not_ge fun hx => (halfRadial_nonneg (h.abs_twist_lt a) hx hx').not_gt hρ
  refine ⟨hx, ?_⟩
  rw [windowAcross_halfTurn h a hJ (by linarith)]
  exact abs_mul_axialB_le h hJ

/-- **The point of a half is the point of the plane of its strand.** -/
theorem ringPoint_halfTurn (p : Fin N) (b : Bool) (η : ℝ)
    (hφ : φ ∈ Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13))) (n : ℤ) :
    halfCurve Λ fw k c β (fun u a φ => stageCurve η (!fw a.1) u a.2 φ) 3 (Λ.place (p, b)) φ =
      ringPoint Λ fw c ε p (halfTurn fw k c β (Λ.place (p, b)) φ + n)
        (halfRadial fw k c β (Λ.place (p, b)) φ) := by
  obtain ⟨hJ, hx'⟩ := halfX_mem_range hφ
  set a := Λ.place (p, b) with ha
  have hp : Λ.pos a.1 (lineOfRank a.2) = p := Λ.pos_place (p, b)
  rcases le_or_gt (51 / 20) (halfX φ) with hx | hx
  · rw [halfCurve_eq_band h η hJ hx, hp, h.ringPoint_eq_sweep p _
      (by linarith [halfRadial_nonneg (k := k) (c := c) (fw := fw) (h.abs_twist_lt a) hx hx']),
      sweep_add_int]
  have hρ := halfRadial_nonpos (fw := fw) (c := c) (β := β) (a := a) h.scale_pos h.scale_le hJ hx.le
  have hw := windowAcross_halfTurn h a hJ (by linarith) n
  have hwε : |windowAcross a.1 (fw a.1) c a.2 (halfTurn fw k c β a φ + n)| < ε := by
    rw [hw]; linarith [abs_mul_axialB_le h hJ, h.scale_le_window, h.scale_pos]
  have e : ringPoint Λ fw c ε p (halfTurn fw k c β a φ + n) (halfRadial fw k c β a φ) =
      windowPoint (Λ.pos a.1) a.1 (fw a.1) c a.2 (halfTurn fw k c β a φ + n)
        (halfRadial fw k c β a φ) := by
    rcases hρ.eq_or_lt with h0 | h0
    · rw [h.ringPoint_eq_sweep p _ (by rw [h0]; norm_num), windowPoint_eq_sweep _ _ _
        h.speed_pos.ne' _ (by rw [h0]; norm_num) (by rw [h0]; norm_num)
        (hwε.le.trans (h.window_le.trans (by norm_num))), hp]
    · exact h.ringPoint_eq_windowPoint h0 hwε
  have hσ : (![1, 2, 2] a.2 : ℝ) ≠ 0 := by
    generalize a.2 = j
    fin_cases j <;> norm_num
  rw [e, halfCurve_eq_window Λ η hJ hx.le, windowPoint, hw, halfRadial_eq_window (by linarith),
    mul_div_cancel_left₀ _ hσ, add_sub_cancel]

/-- The turn of a half stays within a quarter turn of the middle of its half turn. -/
theorem halfTurn_runTurn_mem (a : Fin d × Fin 3) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
    halfTurn fw k c β a (runTurn fw a r) ∈
      Icc (slotClock d a.1 (fw a.1) c (slotTime a.2) - 1 / 4 - arctan (β a) / π)
        (slotClock d a.1 (fw a.1) c (slotTime a.2) + 1 / 4 - arctan (β a) / π) := by
  obtain ⟨e0, e1⟩ := halfTurn_ends h a
  rw [← e0, ← e1]
  exact ⟨monotone_halfTurn_runTurn h a hr.1, monotone_halfTurn_runTurn h a hr.2⟩

/-- The lines of a band are half a turn apart, up to its twist and whole turns. -/
theorem exists_clock_mate (p : Fin N) (b : Bool) :
    ∃ n : ℤ, slotClock d (Λ.place (p, !b)).1 (fw (Λ.place (p, !b)).1) c
        (slotTime (Λ.place (p, !b)).2) =
      slotClock d (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (slotTime (Λ.place (p, b)).2) +
        1 / 2 - 2 * (arctan (β (Λ.place (p, b))) / π) + n := by
  have e := h.angle_mate p b
  rw [neg_mul_eq_neg_mul, ← neg_one_mul (Complex.exp _ : ℂ), ← Complex.exp_pi_mul_I,
    ← Complex.exp_add, ← Complex.exp_add] at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hn' := congrArg Complex.im hn
  simp [lineAngle, -Complex.ofReal_arctan] at hn'
  refine ⟨n, mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) ?_⟩
  rw [hn']
  field_simp
  ring

omit h in
/-- Near the joins the halves are past the line. -/
theorem halfX_runTurn (a : Fin d × Fin 3) {t : ℝ} (ht : |t| < 1 / 100) :
    51 / 20 ≤ halfX (runTurn fw a t) ∧ 51 / 20 ≤ halfX (runTurn fw a (1 / 2 + t)) := by
  obtain ⟨t0, t1⟩ := abs_lt.1 ht
  obtain ⟨e, -⟩ := halfX_halfY_of_leg (by linarith : (5 : ℝ) / 2 ≤ 13 / 5 - t)
    (leg_runTurn fw a (s := t) (by linarith))
  obtain ⟨e', -⟩ := halfX_halfY_of_leg (by linarith : (5 : ℝ) / 2 ≤ 13 / 5 + t)
    (leg_runTurn_half fw a (s := t) (by linarith))
  constructor <;> linarith

/-- At a join the two halves have one radial coordinate and turns a whole number apart. -/
theorem exists_join (p : Fin N) (b : Bool) {s : ℝ} (hs : |s| < 1 / 100) :
    halfRadial fw k c β (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) (1 / 2 + s)) =
        halfRadial fw k c β (Λ.place (p, !b)) (runTurn fw (Λ.place (p, !b)) s) ∧
      ∃ n : ℤ, halfTurn fw k c β (Λ.place (p, !b)) (runTurn fw (Λ.place (p, !b)) s) =
        halfTurn fw k c β (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) (1 / 2 + s)) + n := by
  have hu : (3 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have e := IsHalfFamily.halfCurve_join (isHalfFamily_stageCurve (fw := fw) one_pos le_rfl) h hu p b
    hs
  rw [halfCurve_eq_band h 1 (runTurn_mem fw _ _) (halfX_runTurn (fw := fw) _ hs).2,
    halfCurve_eq_band h 1 (runTurn_mem fw _ _) (halfX_runTurn (fw := fw) _ hs).1] at e
  obtain ⟨hq, hn⟩ := sweep_eq_sweep e
  exact ⟨(Prod.ext_iff.1 hq).1, hn⟩

/-- **At the joins the turns differ by the same whole number and the radial coordinates agree.** -/
theorem halfTurn_join (p : Fin N) (b : Bool) {t : ℝ} (ht : |t| < 1 / 100) :
    halfRadial fw k c β (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) (1 / 2 + t)) =
        halfRadial fw k c β (Λ.place (p, !b)) (runTurn fw (Λ.place (p, !b)) t) ∧
      halfTurn fw k c β (Λ.place (p, !b)) (runTurn fw (Λ.place (p, !b)) t) -
          halfTurn fw k c β (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) (1 / 2 + t)) =
        halfTurn fw k c β (Λ.place (p, !b)) (runTurn fw (Λ.place (p, !b)) 0) -
          halfTurn fw k c β (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) (1 / 2)) := by
  set a := Λ.place (p, b)
  set a' := Λ.place (p, !b)
  refine ⟨(exists_join h p b ht).1, ?_⟩
  have hc : ∀ (a : Fin d × Fin 3) (e : ℝ), Continuous fun s =>
      halfTurn fw k c β a (runTurn fw a (e + s)) := fun a e =>
    continuous_iff_continuousAt.2 fun s => by
      have h1 : ContinuousAt (halfTurn fw k c β a) (runTurn fw a (e + s)) :=
        (contDiffAt_halfTurn_halfRadial h (runTurn_mem fw a (e + s)) a).1.continuousAt
      have h2 : Continuous fun s => runTurn fw a (e + s) :=
        (contDiff_runTurn fw a).continuous.comp (continuous_const.add continuous_id)
      exact ContinuousAt.comp (f := fun s => runTurn fw a (e + s)) (x := s) h1 h2.continuousAt
  have hD := eq_of_continuousOn_of_int (D := fun s => halfTurn fw k c β a' (runTurn fw a' (0 + s)) -
      halfTurn fw k c β a (runTurn fw a (1 / 2 + s))) (s := Ioo (-(1 / 100)) (1 / 100))
    isPreconnected_Ioo ((hc a' 0).sub (hc a (1 / 2))).continuousOn
    (fun s hs => by
      obtain ⟨n, hn⟩ := (exists_join h p b (abs_lt.2 hs)).2
      exact ⟨n, by simp only [a, a', zero_add]; rw [hn]; ring⟩)
    (x := t) (y := 0) (abs_lt.1 ht) ⟨by norm_num, by norm_num⟩
  simpa using hD

/-! ### The paths -/

/-- **The planar link is made of rings** that never turn back and leave the polar part only well
inside their windows. -/
theorem exists_ringPath (η : ℝ) (p : Fin N) :
    ∃ θ ρ : ℝ → ℝ, IsRingPath Λ fw k c ε p θ ρ ∧ Monotone θ ∧
      (∀ s, glueCurve Λ fw (halfCurve Λ fw k c β (fun u a φ => stageCurve η (!fw a.1) u a.2 φ) 3) p
        s = ringPoint Λ fw c ε p (θ s) (ρ s)) ∧
      ∀ s, ρ s < 0 → ∃ b, |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
        (Λ.place (p, b)).2 (θ s)| ≤ ε / 2 := by
  obtain ⟨m, hm⟩ := exists_clock_mate h p false
  have hβ : β (Λ.place (p, true)) = -β (Λ.place (p, false)) := h.twist_mate p false
  set T : Bool → ℝ → ℝ := fun b r =>
    halfTurn fw k c β (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) r)
  set R : Bool → ℝ → ℝ := fun b r =>
    halfRadial fw k c β (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) r)
  have hsm : ∀ b, ContDiff ℝ ∞ (T b) ∧ ContDiff ℝ ∞ (R b) := fun b =>
    ⟨contDiff_iff_contDiffAt.2 fun r =>
      (contDiffAt_halfTurn_halfRadial h (runTurn_mem fw _ r) _).1.comp r
        (contDiff_runTurn fw _).contDiffAt,
    contDiff_iff_contDiffAt.2 fun r =>
      (contDiffAt_halfTurn_halfRadial h (runTurn_mem fw _ r) _).2.comp r
        (contDiff_runTurn fw _).contDiffAt⟩
  -- the offsets at the joins
  have hj₀ : ∀ t, |t| < (1 / 100 : ℝ) → T false (1 / 2 + t) = T true t - (m : ℝ) := fun t ht => by
    have e := (halfTurn_join h p false ht).2
    simp only [Bool.not_false] at e hm
    rw [(halfTurn_ends h (Λ.place (p, true))).1, (halfTurn_ends h (Λ.place (p, false))).2, hm,
      hβ, arctan_neg] at e
    simp only [T]
    linarith [show -arctan (β (Λ.place (p, false))) / π = -(arctan (β (Λ.place (p, false))) / π)
      from neg_div _ _]
  have hj₁ : ∀ t, |t| < (1 / 100 : ℝ) → T true (1 / 2 + t) - (m : ℝ) = T false t + 1 :=
    fun t ht => by
    have e := (halfTurn_join h p true ht).2
    simp only [Bool.not_true, Bool.not_false] at e hm
    rw [(halfTurn_ends h (Λ.place (p, false))).1, (halfTurn_ends h (Λ.place (p, true))).2, hm,
      hβ, arctan_neg] at e
    simp only [T]
    linarith [show -arctan (β (Λ.place (p, false))) / π = -(arctan (β (Λ.place (p, false))) / π)
      from neg_div _ _]
  set o : Bool → ℤ := fun b => cond b (-m) 0
  obtain ⟨θ, hθ, hθv, hθ1, hθm⟩ := exists_glue_halves (F := fun b r => T b r + o b) (δ := 1)
    (τ := 1 / 100) (by norm_num) (by norm_num) (fun b => (hsm b).1.add contDiff_const)
    (fun t ht => by simpa [o, sub_eq_add_neg] using hj₀ t ht)
    (fun t ht => by simpa [o, sub_eq_add_neg] using hj₁ t ht)
  obtain ⟨ρ, hρ, hρv, hρ1, -⟩ := exists_glue_halves (F := R) (δ := 0) (τ := 1 / 100)
    (by norm_num) (by norm_num) (fun b => (hsm b).2)
    (fun t ht => (halfTurn_join h p false ht).1)
    (fun t ht => by simpa [R] using (halfTurn_join h p true ht).1)
  -- every time is a time of one of the halves
  have hat : ∀ s, ∃ (b : Bool) (r : ℝ) (n : ℤ), r ∈ Ico (0 : ℝ) (1 / 2) ∧
      s = cond b (1 / 2) 0 + r + n ∧
      runTurn fw (Λ.place (p, b)) r ∈ Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13)) ∧
      θ s = T b r + ((o b + n : ℤ) : ℝ) ∧ ρ s = R b r := fun s => by
    obtain ⟨b, r, n, hr, rfl⟩ := exists_half s
    refine ⟨b, r, n, hr, rfl, runTurn_mem_Icc fw _ (Ico_subset_Icc_self hr), ?_, ?_⟩
    · rw [hθv n b r hr]; push_cast; ring
    · rw [hρv n b r hr]; ring
  have hwin : ∀ s, ρ s < 0 → ∃ b, |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
      (Λ.place (p, b)).2 (θ s)| ≤ ε / 2 := fun s hs => by
    obtain ⟨b, r, n, -, -, hI, eθ, eρ⟩ := hat s
    exact ⟨b, eθ ▸ (window_of_halfRadial_neg h _ hI (by simpa only [eρ, R] using hs) (o b + n)).2⟩
  have hε : 0 < ε := by linarith [h.scale_le_window, h.scale_pos]
  refine ⟨θ, ρ, ⟨hθ, hρ, hθ1, fun s => by simpa using hρ1 s, fun s hs => ?_, fun s b hb => ?_,
    fun s b hb hb' => ?_, fun s b hb => ?_⟩, hθm fun b => ?_, fun s => ?_, hwin⟩
  · obtain ⟨b, hb⟩ := hwin s hs
    exact ⟨b, hb.trans_lt (half_lt_self hε)⟩
  · obtain ⟨b₀, r, n, -, -, hI, eθ, eρ⟩ := hat s
    have hσ : (0 : ℝ) < ![1, 2, 2] (Λ.place (p, b)).2 := by
      generalize (Λ.place (p, b)).2 = j
      fin_cases j <;> norm_num
    rcases le_or_gt 0 (ρ s) with h0 | h0
    · linarith [div_nonneg h0 hσ.le]
    obtain ⟨hx, hw⟩ := window_of_halfRadial_neg h _ hI (by simpa only [eρ, R] using h0) (o b₀ + n)
    have eb : b = b₀ := h.window_unique hb (eθ ▸ hw.trans_lt (half_lt_self hε))
    subst eb
    obtain ⟨hJ, -⟩ := halfX_mem_range hI
    simp only [eρ, R, halfRadial_eq_window (fw := fw) (c := c) (β := β) (hx.le.trans (by norm_num)),
      mul_div_cancel_left₀ _ hσ.ne', add_sub_cancel]
    refine le_trans ?_ (mul_axialA_le_halfAlong h.scale_pos h.scale_le _ hJ hx.le)
    nlinarith [(axialA_bounds hJ).1, h.scale_le, h.scale_pos]
  · obtain ⟨b₀, r, n, -, -, hI, eθ, eρ⟩ := hat s
    have hσ : (0 : ℝ) < ![1, 2, 2] (Λ.place (p, b)).2 := by
      generalize (Λ.place (p, b)).2 = j
      fin_cases j <;> norm_num
    rcases le_or_gt 0 (ρ s) with h0 | h0
    · linarith [div_nonneg h0 hσ.le]
    obtain ⟨hx, hw⟩ := window_of_halfRadial_neg h _ hI (by simpa only [eρ, R] using h0) (o b₀ + n)
    have eb : b = b₀ := h.window_unique hb (eθ ▸ hw.trans_lt (half_lt_self hε))
    subst eb
    obtain ⟨hJ, -⟩ := halfX_mem_range hI
    simp only [eρ, R, halfRadial_eq_window (fw := fw) (c := c) (β := β) (hx.le.trans (by norm_num)),
      mul_div_cancel_left₀ _ hσ.ne', add_sub_cancel]
    refine lt_of_lt_of_le (mul_pos h.scale_pos ?_)
      (mul_axialA_le_halfAlong h.scale_pos h.scale_le _ hJ hx.le)
    rw [eθ, windowAcross_halfTurn h _ hJ (hx.le.trans (by norm_num)), abs_mul,
      abs_of_pos h.scale_pos] at hb'
    exact lt_of_not_ge fun hA => (le_of_mul_le_mul_left hb' h.scale_pos).not_gt
      (Clasper.GraphLink.abs_axialB_lt hJ hA)
  · obtain ⟨b₀, r, n, hr, -, hI, eθ, eρ⟩ := hat s
    obtain ⟨q, hq⟩ := exists_turn_eq (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) h.speed_pos.ne'
      (Λ.place (p, b)).2 (θ s)
    rw [hb, mul_zero, zero_div, add_zero] at hq
    obtain ⟨lo, hi⟩ := halfTurn_runTurn_mem h (Λ.place (p, b₀)) (Ico_subset_Icc_self hr)
    obtain ⟨d0, d1⟩ := abs_lt.1 (abs_arctan_div_pi_lt (h.abs_twist_lt (Λ.place (p, b₀))))
    simp only [T] at eθ
    push_cast at eθ
    have eb : b = b₀ := by
      by_contra hne
      obtain rfl : b = !b₀ := by cases b <;> cases b₀ <;> simp at hne ⊢
      obtain ⟨l, hl⟩ := exists_clock_mate h p b₀
      rw [hl] at hq
      have a1 : ((l + q - o b₀ - n : ℤ) : ℝ) < 0 := by push_cast; linarith
      have a2 : (-1 : ℝ) < ((l + q - o b₀ - n : ℤ) : ℝ) := by push_cast; linarith
      have b1 : l + q - o b₀ - n < 0 := by exact_mod_cast a1
      have b2 : -1 < l + q - o b₀ - n := by exact_mod_cast a2
      omega
    subst eb
    have a1 : ((q - o b - n : ℤ) : ℝ) < 1 := by push_cast; linarith
    have a2 : (-1 : ℝ) < ((q - o b - n : ℤ) : ℝ) := by push_cast; linarith
    have b1 : q - o b - n < 1 := by exact_mod_cast a1
    have b2 : -1 < q - o b - n := by exact_mod_cast a2
    obtain rfl : q = o b + n := by omega
    push_cast at hq
    set a := Λ.place (p, b)
    set ψ := runTurn fw a r
    have hT : halfTurn fw k c β a ψ = slotClock d a.1 (fw a.1) c (slotTime a.2) := by linarith
    have hJ := runTurn_mem fw a r
    have hc : cos ψ ≤ 21 / 25 := by
      by_contra hc
      obtain ⟨u1, u2⟩ := band_offset_bounds h hJ (not_le.1 hc) a
      rw [hT, sub_self, mul_zero] at u1 u2
      have hd : (0 : ℝ) < d := by exact_mod_cast a.1.pos
      have : 0 < c * (k * (8 / 5 / Clasper.ModelBridge.breadth)) / (5 * d) :=
        div_pos (mul_pos h.speed_pos (mul_pos h.scale_pos
          (div_pos (by norm_num) Clasper.GraphLink.breadth_pos))) (by positivity)
      rcases lt_or_ge ψ π with hp | hp
      · linarith [u1 hp]
      · linarith [u2 hp]
    have hx := halfX_le_of_cos_le hc
    have hw := windowAcross_halfTurn h a hJ hx (o b + n)
    push_cast at hw
    rw [← eθ, hb] at hw
    have hψ : ψ = π := Clasper.GraphLink.eq_pi_of_axialB_eq_zero hJ
      ((mul_eq_zero.1 hw.symm).resolve_left h.scale_pos.ne')
    have hσ : (![1, 2, 2] a.2 : ℝ) ≠ 0 := by
      generalize a.2 = j
      fin_cases j <;> norm_num
    have hx' : halfX ψ ≤ 2555 / 1000 := by
      rw [halfX]; linarith [ovalRadius_mul_cos_le hc]
    simp only [eρ, R]
    rw [halfRadial_eq_window hx', mul_div_cancel_left₀ _ hσ, add_sub_cancel, hψ, halfAlong_pi,
      ← mul_neg]
    exact mul_lt_mul_of_pos_left Clasper.GraphLink.axialA_pi_lt h.scale_pos
  · exact fun s t hst => add_le_add (monotone_halfTurn_runTurn h _ hst) le_rfl
  · obtain ⟨b, r, n, hr, rfl, hI, eθ, eρ⟩ := hat s
    rw [glueCurve_add_int, glueCurve_half fw Λ _ p b hr, eθ, eρ,
      ringPoint_halfTurn h p b η hI (o b + n)]

end Manifold3.GraphLink
