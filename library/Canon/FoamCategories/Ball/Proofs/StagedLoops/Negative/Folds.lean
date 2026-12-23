/-
Both folds and the one crossing without a fold.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Stretch

/-!
# The zeros at both folds

At either fold, past the height at which it touches, the bent difference has one zero or three,
each alone in its interval, and none where the moving run waits, above the other fold.  The
combinations without bump have one zero.

## Main definitions

* `FloerLinks.Sweep.foldPos`: the coefficients at either fold.

## Main results

* `FloerLinks.Sweep.IsBendFrame.foldPos_one`, `FloerLinks.Sweep.IsBendFrame.foldPos_three`:
  **the zeros at a fold**.
* `FloerLinks.Sweep.IsBendFrame.combination_one`: the zero of a combination.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace FloerLinks.Sweep

/-- At the fold `f` the cubic with constant `f c` and the bump there, so signed that with a
positive height `2 - c + b` it has three zeros. -/
def foldPos (f c b : ℝ) : Fin 5 → ℝ :=
  if f < 0 then ![1, 0, -c, b, 0] else ![1, 0, c, 0, -b]

/-- At the left fold. -/
theorem foldPos_left (c b : ℝ) : foldPos (-1) c b = ![1, 0, -c, b, 0] := by simp [foldPos]

/-- At the right fold. -/
theorem foldPos_right (c b : ℝ) : foldPos 1 c b = ![1, 0, c, 0, -b] := by simp [foldPos]

/-- A zero that is alone stays so in a smaller interval around it. -/
theorem hasOneZeroIn_of_forall {G : ℝ → ℝ} {a b r : ℝ} (hr : r ∈ Icc a b) (h0 : G r = 0)
    (h : ∀ z ∈ Icc a b, G z = 0 → z = r) : HasOneZeroIn G a b :=
  ⟨r, hr, fun z hz => ⟨h z hz, fun e => e ▸ h0⟩⟩

namespace IsBendFrame

variable {n : ℕ} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
  {β d ψ₀ φ : ℝ → ℝ} {Y s w δ : ℝ} (h : IsBendFrame I lo hi pos β d ψ₀ Y s)

include h

variable (hφ : IsFoldBump φ w δ) {f c b : ℝ} (hf : f = -1 ∨ f = 1) (hc : -2 < c)
  (hc' : c ≤ 17 / 2) (hb : |b| ≤ δ)

include hφ hf hc hc' hb

/-- The right fold is the left one turned about, and nothing vanishes beyond `6`. -/
theorem foldPos_turn :
    (∀ x, |x| ≤ 6 → bentGap d φ (foldPos f c b) x =
      -f * bentGap d φ (foldPos (-1) c b) (-f * x)) ∧
      ∀ x, bentGap d φ (foldPos f c b) x = 0 → |x| < 6 := by
  have hcabs : |(-c)| ≤ 17 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hb' : |b| ≤ 11 := hb.trans (hφ.height_le.trans (by norm_num))
  rcases hf with rfl | rfl
  · refine ⟨fun x _ => by simp, fun x hx => ?_⟩
    rw [foldPos_left] at hx
    obtain ⟨-, -, -, hlow, hhigh, -⟩ := h.gap_fold hφ hcabs hb
    exact abs_lt.2 ⟨not_le.1 fun e => (hlow x e).ne hx, not_le.1 fun e => (hhigh x e).ne' hx⟩
  · rw [foldPos_right, foldPos_left]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [bentGap_mirror d φ (abs_le.2 ⟨by linarith, by linarith⟩) (by rwa [abs_neg]) hx, neg_neg]
      simp
    by_contra hx6
    have hg : ∀ i, |(![1, 0, c, 0, -b] : Fin 5 → ℝ) i| ≤ 11 := fun i => by
      fin_cases i <;> simp [abs_le] <;> constructor <;>
        linarith [(abs_le.1 hb').1, (abs_le.1 hb').2]
    have hφ0 : φ (-x) = 0 := hφ.zero _ (by
      have := abs_sub_abs_le_abs_sub (-x) (-1)
      rw [abs_neg, abs_neg, abs_one, sub_neg_eq_add] at this
      linarith [hφ.width_le, not_lt.1 hx6])
    have hraw : rawGap d φ ![1, 0, c, 0, -b] x = x ^ 3 - 3 * x + c := by simp [rawGap, hφ0]
    rcases le_abs.1 (not_lt.1 hx6) with hp | hp
    · refine ((bentGap_sign hg).1 (h.gap_pos x (by linarith)) ?_).ne' hx
      rw [hraw]
      nlinarith [mul_le_mul_of_nonneg_left (show (36 : ℝ) ≤ x * x by nlinarith)
        (show (0 : ℝ) ≤ x by linarith)]
    · refine ((bentGap_sign hg).2 (h.gap_neg x (by linarith)) ?_).ne hx
      rw [hraw]
      nlinarith [mul_le_mul_of_nonpos_left (show x * x ≥ 36 by nlinarith)
        (show x ≤ 0 by linarith)]

/-- **Its zeros are simple** unless it touches, and none is above the other fold. -/
theorem foldPos_simple (hne : 2 - c + b ≠ 0) :
    (∀ x, bentGap d φ (foldPos f c b) x = 0 → deriv (bentGap d φ (foldPos f c b)) x ≠ 0) ∧
      bentGap d φ (foldPos f c b) (-f) ≠ 0 := by
  have hcabs : |(-c)| ≤ 17 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨hturn, hin⟩ := h.foldPos_turn hφ hf hc hc' hb
  have hf6 : |f| = 1 := by rcases hf with rfl | rfl <;> norm_num
  refine ⟨fun x hx => ?_, ?_⟩
  · have hlt := hin x hx
    rw [hturn x hlt.le, mul_eq_zero, or_iff_right (by rcases hf with rfl | rfl <;> norm_num)] at hx
    rw [foldPos_left] at hx
    have hd := h.gap_simple hφ hcabs hb (fun e => hne (by linarith)) (by linarith) _ hx
    have hev : bentGap d φ (foldPos f c b) =ᶠ[𝓝 x]
        fun z => -f * bentGap d φ ![1, 0, -c, b, 0] (-f * z) :=
      eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt)
        fun z hz => by rw [hturn z (le_of_lt hz), foldPos_left]
    have hsm : ContDiff ℝ ∞ (bentGap d φ ![1, 0, -c, b, 0]) :=
      (contDiff_bentGap h.smooth_gap hφ.smooth).comp (contDiff_const.prodMk contDiff_id)
    have hcomp := ((hsm.differentiable (by simp) (-f * x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul (-f))).const_mul (-f)
    rw [hev.deriv_eq]
    refine fun e => hd ?_
    have e' := hcomp.deriv
    simp only [Function.comp_def] at e'
    rw [e'] at e
    rcases hf with rfl | rfl <;> simpa using e
  · rw [hturn (-f) (by rw [abs_neg, hf6]; norm_num), show -f * -f = (1 : ℝ) by
      rcases hf with rfl | rfl <;> norm_num, foldPos_left]
    obtain ⟨hmid, -⟩ := h.gap_fold hφ hcabs hb
    refine mul_ne_zero (by rcases hf with rfl | rfl <;> norm_num) ?_
    rw [hmid 1 (by norm_num), hφ.apply_of_nonneg zero_le_one]
    norm_num [foldCubic]
    intro e
    linarith

/-- **Below the touch there is one zero**, outside the other fold. -/
theorem foldPos_one (hne : 2 - c + b < 0) :
    HasOneZeroIn (bentGap d φ (foldPos f c b)) (-6) 6 := by
  have hcabs : |(-c)| ≤ 17 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨hturn, hin⟩ := h.foldPos_turn hφ hf hc hc' hb
  obtain ⟨r, ⟨hr, hrm, huniq⟩, -⟩ := h.gap_one hφ hcabs hb (by linarith : -c + 2 + b < 0)
  have hfr : |-f * r| ≤ 6 := by
    rcases hf with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith [hrm.1, hrm.2]
  have hff : -f * (-f * r) = r := by rcases hf with rfl | rfl <;> ring
  refine hasOneZeroIn_of_forall (abs_le.1 hfr) ?_ fun z hz hz0 => ?_
  · rw [hturn _ hfr, hff, foldPos_left, hr, mul_zero]
  · rw [hturn z (abs_le.2 hz), mul_eq_zero,
      or_iff_right (by rcases hf with rfl | rfl <;> norm_num), foldPos_left] at hz0
    rw [← huniq _ hz0]
    rcases hf with rfl | rfl <;> ring

/-- **Above it there is one in each of three intervals.** -/
theorem foldPos_three (hne : 0 < 2 - c + b) {u v : ℝ}
    (huv : (u = -6 ∧ v = -1) ∨ (u = -1 ∧ v = 1) ∨ (u = 1 ∧ v = 6)) :
    HasOneZeroIn (bentGap d φ (foldPos f c b)) u v := by
  have hcabs : |(-c)| ≤ 17 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨hturn, -⟩ := h.foldPos_turn hφ hf hc hc' hb
  have key := fun u' v' => h.gap_three hφ hcabs hb (by linarith : 0 < -c + 2 + b)
    (by linarith : -c < 2) u' v'
  have huv6 : -6 ≤ u ∧ v ≤ 6 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rcases hf with rfl | rfl
  · obtain ⟨r, hr, hiff⟩ := key u v huv
    rw [foldPos_left]
    exact ⟨r, Ioo_subset_Icc_self hr, hiff⟩
  · obtain ⟨r, hr, hiff⟩ := key (-v) (-u) (by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num)
    refine ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, fun z hz => ?_⟩
    rw [hturn z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩), neg_one_mul, neg_eq_zero,
      neg_one_mul, foldPos_left, hiff (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩,
      neg_eq_iff_eq_neg]

end IsBendFrame

namespace IsBendFrame

variable {n : ℕ} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
  {β d ψ₀ : ℝ → ℝ} {Y s : ℝ} (h : IsBendFrame I lo hi pos β d ψ₀ Y s)

include h

/-- **A combination has one zero**, simple, at its root. -/
theorem combination_one (φ : ℝ → ℝ) {a l r : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hal : a + l ≤ 1)
    (hr : |r| ≤ 5 / 2) (hd : a + l < 1 → r = 5 / 2)
    (hcub : 0 < a → r = 5 / 2 ∨ r = -(5 / 2)) {g : Fin 5 → ℝ}
    (hg : g = ![a, l, -a * (r ^ 3 - 3 * r) - l * r, 0, 0]) :
    HasOneZeroIn (bentGap d φ g) (-6) 6 ∧
      (∀ x, bentGap d φ g x = 0 → x = r ∧ deriv (bentGap d φ g) x ≠ 0) := by
  obtain ⟨h0, hd', hlo, hhi⟩ := h.gap_combination (φ := φ) ha hl hal hr hd hcub
  rw [← hg] at h0 hd' hlo hhi
  have huniq : ∀ x, bentGap d φ g x = 0 → x = r := fun x hx => by
    rcases lt_trichotomy x r with h' | h' | h'
    exacts [absurd hx (hlo x h').ne, h', absurd hx (hhi x h').ne']
  obtain ⟨hr₀, hr₁⟩ := abs_le.1 hr
  exact ⟨hasOneZeroIn_of_forall ⟨by linarith, by linarith⟩ h0 fun z _ => huniq z,
    fun x hx => ⟨huniq x hx, huniq x hx ▸ hd'.ne'⟩⟩

end IsBendFrame

end FloerLinks.Sweep

end
