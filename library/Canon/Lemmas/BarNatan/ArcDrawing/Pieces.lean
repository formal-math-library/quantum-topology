/-
The strings of a hole and the lowest part of an arc.
-/
import Canon.BarNatan.Bracket.ArcDrawing
import Canon.Lemmas.BarNatan.ArcDrawing.Strings
import Mathlib.Analysis.Complex.Angle

/-!
# Pieces of pictures

The strings of a hole begin at its marked points and become parallel half lines.  An arc with one
lowest point consists of two vertical half lines, joined at their lower ends.  Both come with
locally constant functions which jump at them.

## Main results

* `RefinedNotions.exists_holeStrings`: the strings of a hole.
* `RefinedNotions.exists_cup`: an arc with one lowest point.
-/

open Set Metric Complex
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions

/-! ### Labels between strings -/

section Labels

variable {n : ℕ} {θ : Fin n → ℝ → ℝ} {v : Fin n → ℚ} {w z : ℂ}

/-- The sum of the jumps `v l` at the strings with the angles `θ l` which lie clockwise from the
point `w`, up to the negative real axis. -/
def polarSum (θ : Fin n → ℝ → ℝ) (v : Fin n → ℚ) (w : ℂ) : ℚ :=
  ∑ l, if θ l ‖w‖ < arg w then v l else 0

/-- Off the strings this sum is locally constant if the jumps cancel on the negative real axis. -/
theorem eventually_polarSum_eq (hw : w ≠ 0) (hθ : ∀ l, ContinuousAt (θ l) ‖w‖)
    (hθ' : ∀ l, θ l ‖w‖ ∈ Ioc (-Real.pi) Real.pi) (h : ∀ l, w ≠ ‖w‖ * exp (θ l ‖w‖ * I))
    (hv : ∑ l, v l = 0) : ∀ᶠ y in 𝓝 w, polarSum θ v y = polarSum θ v w := by
  have hne (l) : θ l ‖w‖ ≠ arg w := fun h1 => h l (by rw [h1, norm_mul_exp_arg_mul_I])
  have hθn (l) : ContinuousAt (fun y : ℂ => θ l ‖y‖) w := (hθ l).comp continuous_norm.continuousAt
  by_cases hs : w ∈ slitPlane
  · have h1 : ∀ᶠ y in 𝓝 w, ∀ l, (θ l ‖y‖ < arg y ↔ θ l ‖w‖ < arg w) := by
      refine Filter.eventually_all.2 fun l => ?_
      rcases (hne l).lt_or_gt with h1 | h1
      · filter_upwards [(hθn l).eventually_lt (continuousAt_arg hs) h1] with y hy
        exact iff_of_true hy h1
      · filter_upwards [(continuousAt_arg hs).eventually_lt (hθn l) h1] with y hy
        exact iff_of_false hy.not_gt h1.not_gt
    filter_upwards [h1] with y hy
    simp only [polarSum, hy]
  · have harg : arg w = Real.pi := by
      rw [arg_eq_pi_iff]
      rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine ⟨hs.1.lt_of_ne fun h1 => hw (Complex.ext h1 hs.2), hs.2⟩
    have hlt (l) : |θ l ‖w‖| < |arg w| := by
      rw [harg, abs_of_pos Real.pi_pos]
      exact abs_lt.2 ⟨(hθ' l).1, (hθ' l).2.lt_of_ne (harg ▸ hne l)⟩
    have hc : ContinuousAt (fun y => |arg y|) w := by
      refine ((InnerProductGeometry.continuousAt_angle (x := (1, w)) one_ne_zero hw).comp
        (f := fun y : ℂ => ((1 : ℂ), y)) (by fun_prop)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with y hy
      exact angle_one_left hy
    have key {y : ℂ} (hy : ∀ l, |θ l ‖y‖| < |arg y|) : polarSum θ v y = 0 := by
      rcases le_total 0 (arg y) with h1 | h1
      · rw [polarSum, ← hv]
        refine Finset.sum_congr rfl fun l _ => if_pos ?_
        have := hy l
        rw [abs_of_nonneg h1] at this
        exact (abs_lt.1 this).2
      · refine Finset.sum_eq_zero fun l _ => if_neg ?_
        have := hy l
        rw [abs_of_nonpos h1] at this
        linarith [(abs_lt.1 this).1]
    have h1 : ∀ᶠ y in 𝓝 w, ∀ l, |θ l ‖y‖| < |arg y| :=
      Filter.eventually_all.2 fun l => (hθn l).abs.eventually_lt hc (hlt l)
    filter_upwards [h1] with y hy
    rw [key hy, key hlt]

variable {χ : ℝ → ℝ} {α u : Fin n → ℝ}

/-- Where the strings are horizontal half lines, the sum runs over the strings below the point. -/
theorem polarSum_bentAngle (hχ : χ ‖z‖ = 1) (hz : 0 < ‖z‖) (hu : ∀ l, |u l| ≤ ‖z‖)
    (hv : ∑ l, v l = 0) : polarSum (fun l => bentAngle χ (α l) (u l)) v z =
      if 0 ≤ z.re then ∑ l, (if u l < z.im then v l else 0) else 0 := by
  have h0 (l) : bentAngle χ (α l) (u l) ‖z‖ = Real.arcsin (u l / ‖z‖) := by
    rw [bentAngle, hχ]
    ring
  simp only [polarSum, h0]
  split_ifs with h1
  · refine Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
    have h2 := abs_le.1 (hu l)
    have h3 := abs_le.1 (abs_im_le_norm z)
    rw [arg_of_re_nonneg h1, Real.strictMonoOn_arcsin.lt_iff_lt
      ⟨(le_div_iff₀ hz).2 (by linarith), (div_le_one hz).2 h2.2⟩
      ⟨(le_div_iff₀ hz).2 (by linarith), (div_le_one hz).2 h3.2⟩, div_lt_div_iff_of_pos_right hz]
  · have h2 : Real.pi / 2 < |arg z| := not_le.1 (abs_arg_le_pi_div_two_iff.not.2 h1)
    have h3 (l) := Real.neg_pi_div_two_le_arcsin (u l / ‖z‖)
    have h4 (l) := Real.arcsin_le_pi_div_two (u l / ‖z‖)
    rcases le_total 0 (arg z) with h5 | h5
    · rw [abs_of_nonneg h5] at h2
      rw [← hv]
      exact Finset.sum_congr rfl fun l _ => if_pos ((h4 l).trans_lt h2)
    · rw [abs_of_nonpos h5] at h2
      exact Finset.sum_eq_zero fun l _ => if_neg (by linarith [h3 l])

end Labels

/-- The heights of `n` parallel lines. -/
def lineHeight (n : ℕ) (j : Fin n) : ℝ :=
  (2 * j + 1) / n - 1

theorem abs_lineHeight_lt {n : ℕ} (j : Fin n) : |lineHeight n j| < 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  have hj : (2 * j + 1 : ℝ) < 2 * n := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    linarith
  have h1 : ((2 * j + 1) / n : ℝ) < 2 := (div_lt_iff₀ hn).2 hj
  have h0 : (0 : ℝ) < (2 * j + 1) / n := by positivity
  exact abs_lt.2 ⟨by unfold lineHeight; linarith, by unfold lineHeight; linarith⟩

theorem strictMono_lineHeight (n : ℕ) : StrictMono (lineHeight n) := by
  intro i j h
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have : ((i : ℕ) : ℝ) < j := Nat.cast_lt.2 h
  unfold lineHeight
  gcongr

theorem markedPoint_eq {n : ℕ} (j : Fin n) :
    markedPoint n j = exp ((lineHeight n j * Real.pi : ℝ) * I) :=
  rfl

theorem lineHeight_sub {n : ℕ} (j : Fin n) : lineHeight n j - 2 / n = (2 * j - 1) / n - 1 := by
  unfold lineHeight
  ring

/-- A number between the heights of two neighbouring lines. -/
theorem lineHeight_lt_iff {n : ℕ} {j l : Fin n} {t : ℝ}
    (ht : t ∈ Ioo (lineHeight n j - 2 / n) (lineHeight n j)) : lineHeight n l < t ↔ l < j := by
  refine ⟨fun h => (strictMono_lineHeight n).lt_iff_lt.1 (h.trans ht.2), fun h => ?_⟩
  have h1 : ((l : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast Fin.lt_def.1 h
  refine lt_of_le_of_lt ?_ ht.1
  rw [lineHeight_sub, lineHeight]
  gcongr
  linarith

/-- **The strings of a hole.**  They begin at the marked points of the circle of radius `2` and are
rays up to the circle of radius `3`.  Between the abscissas `5` and `6`, where they end, they are
horizontal lines.  Any jumps at the strings with the sum zero are those of a locally constant
function. -/
theorem exists_holeStrings (n : ℕ) : ∃ K : Fin n → Set ℂ,
    (∀ j, IsClosed (K j) ∧ IsPreconnected (K j)) ∧ Pairwise (fun i j => Disjoint (K i) (K j)) ∧
    (∀ j, ∀ w ∈ K j, w.re ∈ Icc (-4) 6 ∧ |w.im| ≤ 4) ∧
    (∀ j w, w.re ∈ Icc 5 6 → (w ∈ K j ↔ w.im = lineHeight n j)) ∧
    (∀ j w, ‖w‖ ≤ 3 → (w ∈ K j ↔ 2 ≤ ‖w‖ ∧ w = ‖w‖ * markedPoint n j)) ∧
    (∀ j, ∀ w ∈ K j, 2 < ‖w‖ → w.re < 6 → PlaneCurve.IsCurveAt (K j) w) ∧
    ∀ v : Fin n → ℚ, ∑ l, v l = 0 → ∃ Φ : ℂ → ℚ,
      (∀ w, w.re < 6 → (∀ l, w ∉ K l) → (∀ l, ∀ r ∈ Icc (0 : ℝ) 2, w ≠ r * markedPoint n l) →
        ∀ᶠ y in 𝓝 w, Φ y = Φ w) ∧
      (∀ w, 4 ≤ ‖w‖ →
        Φ w = if 0 ≤ w.re then ∑ l, (if lineHeight n l < w.im then v l else 0) else 0) ∧
      (n = 0 → ∀ w, Φ w = 0) ∧
      ∀ j, ∀ r ∈ Ioc (0 : ℝ) 3, ∀ t ∈ Ioo (lineHeight n j - 2 / n) (lineHeight n j),
        Φ (r * exp ((t * Real.pi : ℝ) * I)) = ∑ l, if l < j then v l else 0 := by
  set χ : ℝ → ℝ := fun r => Real.smoothTransition (r - 3) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχ0 {r : ℝ} (hr : r ≤ 3) : χ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 {r : ℝ} (hr : 4 ≤ r) : χ r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hχI (r : ℝ) : χ r ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set u := lineHeight n with hu
  have hu1 (j : Fin n) : |u j| < 1 := abs_lineHeight_lt j
  set θ : Fin n → ℝ → ℝ := fun j => bentAngle χ (u j * Real.pi) (u j) with hθ
  have hθs (j : Fin n) : ContDiffOn ℝ ∞ (θ j) (Ioi |u j|) := contDiffOn_bentAngle hχs
  set b : Fin n → ℝ := fun j => √(36 + u j ^ 2) with hb
  have hθc (j : Fin n) : ContinuousOn (θ j) (Icc 2 (b j)) :=
    (hθs j).continuousOn.mono fun r hr => (hu1 j).trans_le (by linarith [hr.1])
  have hb6 (j : Fin n) : 6 ≤ b j := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (u j)])
  -- far from the hole the strings are lines
  have hfar (j : Fin n) (w : ℂ) (hw : 4 ≤ ‖w‖) :
      w = ‖w‖ * exp (θ j ‖w‖ * I) ↔ w.im = u j ∧ 0 ≤ w.re :=
    eq_mul_exp_bentAngle_iff (hχ1 hw) (by linarith) (by linarith [hu1 j])
  have hsq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  refine ⟨fun j => polarArc (θ j) 2 (b j), fun j => ⟨(isCompact_polarArc (by norm_num)
    (hθc j)).isClosed, isPreconnected_polarArc (by norm_num) (hθc j)⟩, ?_, ?_, ?_, ?_, ?_,
    fun v hv => ⟨polarSum θ v, fun w hw6 hwK hwr => ?_, fun w hw => polarSum_bentAngle (hχ1 hw)
      (by linarith) (fun l => by linarith [hu1 l]) hv, fun hn w => ?_, fun j r hr t ht => ?_⟩⟩
  · have key {i j : Fin n} (hij : i < j) :
        Disjoint (polarArc (θ i) 2 (b i)) (polarArc (θ j) 2 (b j)) := by
      refine disjoint_polarArc (by norm_num) fun r hr _ => ?_
      have h1 := strictMono_lineHeight n hij
      have h2 := abs_lt.1 (hu1 i)
      have h3 := abs_lt.1 (hu1 j)
      have hpi := Real.pi_pos
      exact bentAngle_lt (hχI r) (by linarith [hu1 i, hr.1]) (by linarith [hu1 j, hr.1])
        (by nlinarith) (by nlinarith) h1
    exact fun i j hij => hij.lt_or_gt.elim key fun h => (key h).symm
  · intro j w hw
    rcases le_total 4 ‖w‖ with h | h
    · obtain ⟨h1, h2⟩ := (hfar j w h).1 hw.2
      have h3 := (Real.le_sqrt (by linarith) (by positivity)).1 hw.1.2
      rw [hsq, h1] at h3
      exact ⟨⟨by linarith, by nlinarith⟩, by rw [h1]; linarith [hu1 j]⟩
    · have h1 := abs_le.1 ((abs_re_le_norm w).trans h)
      exact ⟨⟨h1.1, by linarith⟩, (abs_im_le_norm w).trans h⟩
  · intro j w hw
    have h4 : 4 ≤ ‖w‖ := by linarith [hw.1, (le_abs_self _).trans (abs_re_le_norm w)]
    constructor
    · exact fun h => ((hfar j w h4).1 h.2).1
    · intro h
      refine ⟨⟨by linarith, Real.le_sqrt_of_sq_le ?_⟩, (hfar j w h4).2 ⟨h, by linarith [hw.1]⟩⟩
      rw [hsq, h]
      nlinarith [hw.1, hw.2]
  · intro j w hw
    have h1 : θ j ‖w‖ = u j * Real.pi := by
      simp only [hθ, bentAngle, hχ0 hw]
      ring
    change (‖w‖ ∈ Icc 2 (b j) ∧ w = ‖w‖ * exp (θ j ‖w‖ * I)) ↔ _
    rw [h1, markedPoint_eq]
    exact and_congr_left fun _ => ⟨fun h => h.1, fun h => ⟨h, by linarith [hb6 j]⟩⟩
  · intro j w hw h2 h6
    refine isCurveAt_polarArc (abs_nonneg _) (hθs j) hw (by linarith [hu1 j]) h2 ?_
    rcases lt_or_ge ‖w‖ 4 with h | h
    · linarith [hb6 j]
    · obtain ⟨h3, h5⟩ := (hfar j w h).1 hw.2
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [hsq, h3]
      nlinarith
  · rcases eq_or_ne w 0 with rfl | hw0
    · have : IsEmpty (Fin n) := ⟨fun l => hwr l 0 ⟨le_rfl, zero_le_two⟩ (by simp)⟩
      simp [polarSum]
    refine eventually_polarSum_eq hw0 (fun l => ?_) (fun l => ?_) (fun l h => ?_) hv
    · rcases lt_or_ge ‖w‖ 3 with h | h
      · refine continuousAt_const.congr (f := fun _ => u l * Real.pi) ?_
        filter_upwards [Iio_mem_nhds h] with r hr
        simp [hθ, bentAngle, hχ0 (mem_Iio.1 hr).le]
      · exact ((hθs l).continuousOn.continuousAt (Ioi_mem_nhds (by linarith [hu1 l])))
    · have h1 := abs_lt.1 (hu1 l)
      have h2 := Real.neg_pi_div_two_le_arcsin (u l / ‖w‖)
      have h3 := Real.arcsin_le_pi_div_two (u l / ‖w‖)
      have hpi := Real.pi_pos
      exact (convex_Ioc (-Real.pi) Real.pi) ⟨by nlinarith, by nlinarith⟩
        ⟨by linarith, by linarith⟩ (sub_nonneg.2 (hχI ‖w‖).2) (hχI ‖w‖).1 (by ring)
    · rcases lt_or_ge ‖w‖ 2 with h2 | h2
      · refine hwr l ‖w‖ ⟨norm_nonneg w, h2.le⟩ (h.trans ?_)
        have h1 : θ l ‖w‖ = u l * Real.pi := by
          simp only [hθ, bentAngle, hχ0 (h2.le.trans (by norm_num))]
          ring
        rw [h1, markedPoint_eq]
      · refine hwK l ⟨⟨h2, ?_⟩, h⟩
        by_contra! h3
        have h4 := hb6 l
        obtain ⟨h5, h6⟩ := (hfar l w (by linarith)).1 h
        have h7 := (Real.sqrt_lt' (by linarith)).1 h3
        rw [hsq, h5] at h7
        nlinarith
  · have : IsEmpty (Fin n) := hn ▸ Fin.isEmpty
    simp [polarSum]
  · have h1 (l) : θ l r = u l * Real.pi := by
      simp only [hθ, bentAngle, hχ0 hr.2]
      ring
    have hpi := Real.pi_pos
    have h2 := abs_lt.1 (hu1 j)
    simp only [polarSum, norm_mul_exp hr.1.le, h1, arg_real_mul _ hr.1]
    rcases lt_or_ge (-1) t with h3 | h3
    · rw [arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
        ⟨by nlinarith, by nlinarith [ht.2]⟩]
      refine Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
      rw [mul_lt_mul_iff_left₀ hpi, lineHeight_lt_iff ht]
    · have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
      have h5 : (2 * j - 1 : ℝ) < n * (t + 1) := by
        have h6 := ht.1
        rw [lineHeight_sub, sub_lt_iff_lt_add, div_lt_iff₀ hn] at h6
        linarith
      have h6 : (j : ℕ) = 0 := by
        by_contra h6
        have : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h6
        nlinarith
      rw [h6, Nat.cast_zero] at h5
      have h7 : exp ((t * Real.pi : ℝ) * I) = exp (((t + 2) * Real.pi : ℝ) * I) := by
        rw [show (((t + 2) * Real.pi : ℝ) * I : ℂ) = (t * Real.pi : ℝ) * I + 2 * Real.pi * I by
          push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]
      have h8 : (1 : ℝ) ≤ n := by exact_mod_cast j.pos
      rw [h7, arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2 ⟨by nlinarith, by nlinarith⟩,
        Finset.sum_congr rfl fun l _ => if_pos ?_, hv]
      · refine (Finset.sum_eq_zero fun l _ => if_neg fun h9 => ?_).symm
        have := Fin.lt_def.1 h9
        omega
      · refine mul_lt_mul_of_pos_right ?_ hpi
        have h9 : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast l.2
        rw [hu, lineHeight, sub_lt_iff_lt_add, div_lt_iff₀ hn]
        nlinarith

/-- **An arc with one lowest point**, at the height `h`.  From the height `h + 1` on it consists of
the vertical half lines over `p` and `q`.  The set `V` is the part of the plane above the arc. -/
theorem exists_cup {p q : ℝ} (hpq : p < q) (h : ℝ) : ∃ K V : Set ℂ, IsClosed K ∧ IsPreconnected K ∧
    (∀ z ∈ K, z.re ∈ Icc p q ∧ h ≤ z.im) ∧ (∀ z, h + 1 ≤ z.im → (z ∈ K ↔ z.re = p ∨ z.re = q)) ∧
    (∀ z ∈ K, PlaneCurve.IsCurveAt K z) ∧ (∀ z ∉ K, ∀ᶠ y in 𝓝 z, y ∈ V ↔ z ∈ V) ∧
    (∀ z ∈ V, h < z.im) ∧ ∀ z, h + 1 ≤ z.im → (z ∈ V ↔ z.re ∈ Ioo p q) := by
  set χ : ℝ → ℝ := fun y => Real.smoothTransition (2 * y - 1) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set P : ℝ → ℝ := fun y => y + χ y * (1 - y) with hP
  have hPs : ContDiff ℝ ∞ P := contDiff_id.add (hχs.mul (contDiff_const.sub contDiff_id))
  have hP0 {y : ℝ} (hy : y ≤ 1 / 2) : P y = y := by
    have h1 : χ y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [hP, h1]
    ring
  have hP1 {y : ℝ} (hy : 1 ≤ y) : P y = 1 := by
    have h1 : χ y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [hP, h1]
    ring
  have hχI (y : ℝ) : χ y ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hPle (y : ℝ) : P y ≤ 1 := by
    rcases le_total 1 y with hy | hy
    · exact (hP1 hy).le
    · have := mul_nonneg (sub_nonneg.2 (hχI y).2) (sub_nonneg.2 hy)
      simp only [hP]
      nlinarith
  have hPpos {y : ℝ} (hy : 0 < y) : 0 < P y := by
    rcases le_total 1 y with hy' | hy'
    · rw [hP1 hy']
      exact one_pos
    · exact add_pos_of_pos_of_nonneg hy (mul_nonneg (hχI y).1 (sub_nonneg.2 hy'))
  set m := (p + q) / 2 with hm
  set s := (q - p) / 2 with hs
  have hs0 : 0 < s := by linarith
  set f : ℂ → ℝ := fun z => (z.re - m) ^ 2 - s ^ 2 * P (z.im - h) with hf
  have hfs : ContDiff ℝ ∞ f := ((reCLM.contDiff.sub contDiff_const).pow 2).sub
    (contDiff_const.mul (hPs.comp (imCLM.contDiff.sub contDiff_const)))
  have hnn {z : ℂ} (hz : f z = 0) : 0 ≤ z.im - h := by
    by_contra! hlt
    have h1 : (z.re - m) ^ 2 = s ^ 2 * P (z.im - h) := sub_eq_zero.1 hz
    rw [hP0 (by linarith)] at h1
    nlinarith [sq_nonneg (z.re - m), pow_pos hs0 2]
  refine ⟨{z | f z = 0}, {z | f z < 0}, isClosed_eq hfs.continuous continuous_const, ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · set γ : ℝ → ℝ → ℂ := fun σ y => ⟨m + σ * (s * √(P y)), h + y⟩ with hγ
    have hγc (σ : ℝ) : Continuous (γ σ) := Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.add (continuous_const.mul (continuous_const.mul
        (Real.continuous_sqrt.comp hPs.continuous)))).prodMk (continuous_const.add continuous_id))
    have h0 : γ (-1) 0 = γ 1 0 := by
      simp only [hγ, hP0 (show (0 : ℝ) ≤ 1 / 2 by norm_num), Real.sqrt_zero, mul_zero]
    have hK : {z | f z = 0} = γ 1 '' Ici 0 ∪ γ (-1) '' Ici 0 := by
      ext z
      constructor
      · intro hz
        have h1 : (z.re - m) ^ 2 = s ^ 2 * P (z.im - h) := sub_eq_zero.1 hz
        have h2 := hnn hz
        have h3 : 0 ≤ P (z.im - h) := by
          rcases h2.eq_or_lt with h4 | h4
          · rw [← h4, hP0 (by norm_num)]
          · exact (hPpos h4).le
        have h4 : (z.re - m) ^ 2 = (s * √(P (z.im - h))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h3, h1]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
        · refine Or.inl ⟨z.im - h, h2, Complex.ext ?_ ?_⟩ <;> simp only [hγ] <;> linarith
        · refine Or.inr ⟨z.im - h, h2, Complex.ext ?_ ?_⟩ <;> simp only [hγ] <;> linarith
      · have h1 (σ : ℝ) (hσ : σ ^ 2 = 1) (y : ℝ) (hy : 0 ≤ y) : f (γ σ y) = 0 := by
          have h3 : 0 ≤ P y := by
            rcases hy.eq_or_lt with h4 | h4
            · rw [← h4, hP0 (by norm_num)]
            · exact (hPpos h4).le
          simp only [hf, hγ, add_sub_cancel_left]
          rw [mul_pow, mul_pow, Real.sq_sqrt h3, hσ]
          ring
        rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        exacts [h1 1 (by norm_num) y hy, h1 (-1) (by norm_num) y hy]
    rw [hK]
    exact IsPreconnected.union (γ 1 0) ⟨0, self_mem_Ici, rfl⟩ ⟨0, self_mem_Ici, h0⟩
      (isPreconnected_Ici.image _ (hγc 1).continuousOn)
      (isPreconnected_Ici.image _ (hγc (-1)).continuousOn)
  · have h1 : (z.re - m) ^ 2 = s ^ 2 * P (z.im - h) := sub_eq_zero.1 hz
    have h2 : (z.re - m) ^ 2 ≤ s ^ 2 := by nlinarith [hPle (z.im - h), pow_pos hs0 2]
    have h3 := abs_le.1 (abs_le_of_sq_le_sq h2 hs0.le)
    exact ⟨⟨by linarith, by linarith⟩, by linarith [hnn hz]⟩
  · change (z.re - m) ^ 2 - s ^ 2 * P (z.im - h) = 0 ↔ _
    rw [hP1 (by linarith), mul_one, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h1 | h1)
      exacts [Or.inr (by linarith), Or.inl (by linarith)]
    · rintro (h1 | h1)
      exacts [Or.inr (by linarith), Or.inl (by linarith)]
  · refine ⟨univ, f, isOpen_univ, mem_univ z, hfs.contDiffOn, fun h0 => ?_, rfl⟩
    have hd : HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) z :=
      h0 ▸ (hfs.differentiable (by simp) z).hasFDerivAt
    have hline (v : ℂ) : HasDerivAt (fun t : ℝ => f (z + t * v)) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => z + t * v) (1 * v) 0 :=
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add z
      have h2 : z + ((0 : ℝ) : ℂ) * v = z := by simp
      exact HasFDerivAt.comp_hasDerivAt (l := f) (0 : ℝ) (h2.symm ▸ hd) h1
    have h1 : z.re = m := by
      have h2 : HasDerivAt (fun t : ℝ => f (z + t * 1)) (2 * (z.re - m)) 0 := by
        have h3 : (fun t : ℝ => f (z + t * 1)) =
            fun t => (z.re + t - m) ^ 2 - s ^ 2 * P (z.im - h) := by
          funext t
          simp [hf]
        rw [h3]
        have h4 := ((((hasDerivAt_id (0 : ℝ)).const_add z.re).sub_const m).pow 2).sub_const
          (s ^ 2 * P (z.im - h))
        simpa using h4
      linarith [h2.unique (hline 1)]
    have h2 : z.im - h = 0 := by
      have h3 : (z.re - m) ^ 2 = s ^ 2 * P (z.im - h) := sub_eq_zero.1 hz
      rw [h1, sub_self] at h3
      by_contra hne
      have := hPpos ((hnn hz).lt_of_ne' hne)
      have := mul_pos (pow_pos hs0 2) this
      linarith
    have h3 : HasDerivAt (fun t : ℝ => f (z + t * I)) (-s ^ 2) 0 := by
      have h4 : (fun t : ℝ => f (z + t * I)) = fun t => (z.re - m) ^ 2 - s ^ 2 * P t := by
        funext t
        have : z.im + t - h = t := by linarith
        simp [hf, this]
      rw [h4]
      have h5 : HasDerivAt P 1 0 := (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).mono fun y hy => hP0 hy)
      simpa using (h5.const_mul (s ^ 2)).const_sub ((z.re - m) ^ 2)
    linarith [h3.unique (hline I), pow_pos hs0 2]
  · rcases lt_or_gt_of_ne hz with h1 | h1
    · filter_upwards [hfs.continuous.continuousAt.eventually_lt_const h1] with y hy
      exact iff_of_true hy h1
    · filter_upwards [hfs.continuous.continuousAt.eventually_const_lt h1] with y hy
      exact iff_of_false (not_lt.2 (le_of_lt hy)) (not_lt.2 h1.le)
  · by_contra! hlt
    have h1 : (z.re - m) ^ 2 < s ^ 2 * P (z.im - h) := sub_neg.1 hz
    rw [hP0 (by linarith)] at h1
    nlinarith [sq_nonneg (z.re - m), pow_pos hs0 2]
  · change (z.re - m) ^ 2 - s ^ 2 * P (z.im - h) < 0 ↔ _
    rw [hP1 (by linarith), mul_one, sub_neg, sq_lt_sq, abs_of_pos hs0, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩

end RefinedNotions
