import Canon.Lemmas.DecompositionSpace.BingWhitehead.Step
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# An explicit band folded over an interval

For an interval `[u, v]` of length at least one half the band is a torus in `ℂ × ℝ`. Its section
by a real plane is a thickened rectangle: two strands above `[u, v]` joined by turns which reach
at most one eighth beyond the ends. We compute the band exactly: it is folded, it is injective,
and the image of its open part is an explicit open set.
-/

open Set Function Metric Topology

namespace BingWhitehead

namespace Band

variable (u v : ℝ)

/-- The sign of the strand, with linear crossings at the parameters `0` and `1 / 2`. -/
noncomputable def wave (t : ℝ) : ℝ := max (min t (1 / 2 - t)) (t - 1)

/-- The transverse coordinate of the band of radius `r`. -/
noncomputable def across (r t : ℝ) : ℝ := r * max (-1) (min 1 (32 * (v - u) * wave t))

/-- The longitudinal coordinate as a function of the value `y` of the tent. -/
noncomputable def stretch (r y : ℝ) : ℝ :=
  max (u - r / 4) (min (v + r / 4)
    (y + (1 + 4 * r) * (max 0 (y - (v - 1 / 8)) - max 0 (u + 1 / 8 - y))))

/-- The size of a point in the plane of the band: it is `r` on the band of radius `r`. -/
noncomputable def gauge (p : ℝ × ℝ) : ℝ := max |p.1| (max (4 * (p.2 - v)) (4 * (u - p.2)))

/-- The point of the band of radius `r` at the parameter `t`, in its plane. -/
noncomputable def plane (r t : ℝ) : ℝ × ℝ := (across u v r t, stretch u v r (tent u v t))

variable {u v}

theorem continuous_plane : Continuous fun p : ℝ × ℝ => plane u v p.1 p.2 := by
  unfold plane across stretch wave tent
  fun_prop

theorem continuous_gauge : Continuous (gauge u v) := by
  unfold gauge
  fun_prop

theorem plane_zero_eq_one (r : ℝ) : plane u v r 0 = plane u v r 1 := by
  norm_num [plane, across, wave, tent]

theorem tent_mem_Icc (hL : 1 / 2 ≤ v - u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tent u v t ∈ Icc u v := by
  rcases le_total t (1 / 2) with h | h
  · rw [tent_of_le h]
    constructor <;> nlinarith [ht.1]
  · rw [tent_of_ge h]
    constructor <;> nlinarith [ht.2]

theorem stretch_top (hL : 1 / 2 ≤ v - u) {r y : ℝ} (hr : 0 ≤ r) (hy : v - 1 / 16 ≤ y) :
    stretch u v r y = v + r / 4 := by
  have h1 : max 0 (y - (v - 1 / 8)) = y - (v - 1 / 8) := max_eq_right (by linarith)
  have h2 : max 0 (u + 1 / 8 - y) = 0 := max_eq_left (by linarith)
  have h3 : v + r / 4 ≤ y + (1 + 4 * r) * (y - (v - 1 / 8) - 0) := by nlinarith
  rw [stretch, h1, h2, min_eq_left h3]
  exact max_eq_right (by linarith)

theorem stretch_bot (hL : 1 / 2 ≤ v - u) {r y : ℝ} (hr : 0 ≤ r) (hy : y ≤ u + 1 / 16) :
    stretch u v r y = u - r / 4 := by
  have h1 : max 0 (y - (v - 1 / 8)) = 0 := max_eq_left (by linarith)
  have h2 : max 0 (u + 1 / 8 - y) = u + 1 / 8 - y := max_eq_right (by linarith)
  have h3 : y + (1 + 4 * r) * (0 - (u + 1 / 8 - y)) ≤ u - r / 4 := by nlinarith
  rw [stretch, h1, h2]
  exact max_eq_left ((min_le_right _ _).trans h3)

theorem stretch_mid {r y : ℝ} (hr : 0 ≤ r) (hy : y ∈ Icc (u + 1 / 8) (v - 1 / 8)) :
    stretch u v r y = y := by
  obtain ⟨hy1, hy2⟩ := hy
  have h1 : max 0 (y - (v - 1 / 8)) = 0 := max_eq_left (by linarith)
  have h2 : max 0 (u + 1 / 8 - y) = 0 := max_eq_left (by linarith)
  rw [stretch, h1, h2, sub_zero, mul_zero, add_zero, min_eq_right (by linarith)]
  exact max_eq_right (by linarith)

theorem stretch_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (stretch u v r) := fun a b hab => by
  unfold stretch
  gcongr

/-- Between the two flat pieces the stretch is strictly increasing and strictly inside. -/
theorem stretch_strictMonoOn (hL : 1 / 2 ≤ v - u) {r : ℝ} (hr : 0 ≤ r) :
    StrictMonoOn (stretch u v r) (Icc (u + 1 / 16) (v - 1 / 16)) := by
  let g : ℝ → ℝ := fun y => y + (1 + 4 * r) * (max 0 (y - (v - 1 / 8)) - max 0 (u + 1 / 8 - y))
  have hg : StrictMono g := fun a b hab => by
    have : max 0 (a - (v - 1 / 8)) - max 0 (u + 1 / 8 - a) ≤
        max 0 (b - (v - 1 / 8)) - max 0 (u + 1 / 8 - b) := by gcongr
    simp only [g]
    nlinarith
  have hlo : g (u + 1 / 16) = u - r / 4 := by
    simp only [g]
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  have hhi : g (v - 1 / 16) = v + r / 4 := by
    simp only [g]
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  have heq : ∀ y ∈ Icc (u + 1 / 16) (v - 1 / 16), stretch u v r y = g y := fun y hy => by
    have h1 := hg.monotone hy.1
    have h2 := hg.monotone hy.2
    rw [hlo] at h1
    rw [hhi] at h2
    show max (u - r / 4) (min (v + r / 4) (g y)) = g y
    rw [min_eq_right h2, max_eq_right h1]
  intro a ha b hb hab
  rw [heq a ha, heq b hb]
  exact hg hab

theorem stretch_mem_Icc (hL : 1 / 2 ≤ v - u) {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    stretch u v r y ∈ Icc (u - r / 4) (v + r / 4) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_across_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : |across u v r t| ≤ r := by
  rw [across, abs_mul, abs_of_nonneg hr]
  refine mul_le_of_le_one_right hr (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) ?_⟩)
  exact min_le_left _ _

theorem wave_of_le {t : ℝ} (h : t ≤ 1 / 4) : wave t = t := by
  rw [wave, min_eq_left (by linarith), max_eq_left (by linarith)]

theorem wave_of_mid {t : ℝ} (h : 1 / 4 ≤ t) (h' : t ≤ 3 / 4) : wave t = 1 / 2 - t := by
  rw [wave, min_eq_right (by linarith), max_eq_left (by linarith)]

theorem wave_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : wave t = t - 1 := by
  rw [wave, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- On the straight strands the transverse coordinate is `± r`. -/
theorem across_of_lt {r t : ℝ}
    (h : u + 1 / 16 ≤ tent u v t) (h' : tent u v t ≤ v - 1 / 16) :
    across u v r t = if t ≤ 1 / 2 then r else -r := by
  split_ifs with hh
  · rw [tent_of_le hh] at h h'
    have : 1 ≤ 32 * (v - u) * wave t := by
      rcases le_total t (1 / 4) with h4 | h4
      · rw [wave_of_le h4]; nlinarith
      · rw [wave_of_mid h4 (by linarith)]; nlinarith
    rw [across, min_eq_left this, max_eq_right (by norm_num), mul_one]
  · rw [tent_of_ge (le_of_not_ge hh)] at h h'
    have : 32 * (v - u) * wave t ≤ -1 := by
      rcases le_total t (3 / 4) with h4 | h4
      · rw [wave_of_mid (by linarith) h4]; nlinarith
      · rw [wave_of_ge h4]; nlinarith
    rw [across, max_eq_left ((min_le_right _ _).trans this), mul_neg, mul_one]

/-- The band of radius `r` has size `r`. -/
theorem gauge_plane (hL : 1 / 2 ≤ v - u) {r t : ℝ} (hr : 0 ≤ r) :
    gauge u v (plane u v r t) = r := by
  obtain ⟨h1, h2⟩ := stretch_mem_Icc hL hr (tent u v t)
  refine le_antisymm (max_le (abs_across_le hr t) (max_le ?_ ?_)) ?_
  · simp only [plane]; linarith
  · simp only [plane]; linarith
  rcases le_or_gt (v - 1 / 16) (tent u v t) with h | h
  · refine le_max_of_le_right (le_max_of_le_left ?_)
    simp only [plane, stretch_top hL hr h]
    linarith
  rcases le_or_gt (tent u v t) (u + 1 / 16) with h' | h'
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    simp only [plane, stretch_bot hL hr h']
    linarith
  refine le_max_of_le_left ?_
  simp only [plane, across_of_lt h'.le h.le]
  split_ifs <;> simp [le_abs_self]

/-- The band of positive radius is an injective loop. -/
theorem plane_injective (hL : 1 / 2 ≤ v - u) {r t t' : ℝ} (hr : 0 < r) (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) (h : plane u v r t = plane u v r t') : t = t' := by
  obtain ⟨hP, hQ⟩ := Prod.ext_iff.1 h
  replace hP : across u v r t = across u v r t' := hP
  replace hQ : stretch u v r (tent u v t) = stretch u v r (tent u v t') := hQ
  have hw : ∀ s : ℝ, |32 * (v - u) * wave s| ≤ 1 →
      across u v r s = r * (32 * (v - u) * wave s) := by
    intro s hs
    rw [across, min_eq_right (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
  have hend : ∀ s s' : ℝ, |32 * (v - u) * wave s| ≤ 1 → |32 * (v - u) * wave s'| ≤ 1 →
      across u v r s = across u v r s' → wave s = wave s' := by
    intro s s' h1 h2 h3
    rw [hw s h1, hw s' h2] at h3
    exact mul_left_cancel₀ (by linarith : (32 * (v - u)) ≠ 0) (mul_left_cancel₀ hr.ne' h3)
  have top : ∀ s ∈ Ico (0 : ℝ) 1, v - 1 / 16 ≤ tent u v s →
      |32 * (v - u) * wave s| ≤ 1 ∧ wave s = 1 / 2 - s := by
    intro s hs h1
    have h2 : wave s = 1 / 2 - s ∧ |1 / 2 - s| * (32 * (v - u)) ≤ 1 := by
      rcases le_total s (1 / 2) with h3 | h3
      · rw [tent_of_le h3] at h1
        refine ⟨wave_of_mid ?_ (by linarith), ?_⟩
        · nlinarith
        · rw [abs_of_nonneg (by linarith)]; nlinarith
      · rw [tent_of_ge h3] at h1
        refine ⟨wave_of_mid (by linarith) ?_, ?_⟩
        · nlinarith
        · rw [abs_of_nonpos (by linarith)]; nlinarith
    refine ⟨?_, h2.1⟩
    rw [h2.1, abs_mul, abs_of_pos (by linarith : 0 < 32 * (v - u)), mul_comm]
    exact h2.2
  have bot : ∀ s ∈ Ico (0 : ℝ) 1, tent u v s ≤ u + 1 / 16 → |32 * (v - u) * wave s| ≤ 1 ∧
      (wave s = s ∧ s < 1 / 2 ∨ wave s = s - 1 ∧ 1 / 2 < s) := by
    intro s hs h1
    rcases le_total s (1 / 2) with h3 | h3
    · rw [tent_of_le h3] at h1
      have h4 : s ≤ 1 / 4 := by nlinarith
      refine ⟨?_, Or.inl ⟨wave_of_le h4, by linarith⟩⟩
      rw [wave_of_le h4, abs_of_nonneg (by nlinarith [hs.1])]
      nlinarith
    · rw [tent_of_ge h3] at h1
      have h4 : 3 / 4 ≤ s := by nlinarith
      refine ⟨?_, Or.inr ⟨wave_of_ge h4, by linarith⟩⟩
      rw [wave_of_ge h4, abs_of_nonpos (by nlinarith [hs.2])]
      nlinarith
  have hval : ∀ s : ℝ, tent u v s ∈ Icc (u + 1 / 16) (v - 1 / 16) →
      stretch u v r (tent u v s) = v + r / 4 → v - 1 / 16 ≤ tent u v s := by
    intro s hs h1
    by_contra hne
    have := stretch_strictMonoOn hL hr.le hs (right_mem_Icc.2 (by linarith)) (not_le.1 hne)
    rw [h1, stretch_top hL hr.le le_rfl] at this
    exact lt_irrefl _ this
  have hval' : ∀ s : ℝ, tent u v s ∈ Icc (u + 1 / 16) (v - 1 / 16) →
      stretch u v r (tent u v s) = u - r / 4 → tent u v s ≤ u + 1 / 16 := by
    intro s hs h1
    by_contra hne
    have := stretch_strictMonoOn hL hr.le (left_mem_Icc.2 (by linarith)) hs (not_le.1 hne)
    rw [h1, stretch_bot hL hr.le le_rfl] at this
    exact lt_irrefl _ this
  rcases le_or_gt (v - 1 / 16) (tent u v t) with hT | hT
  · rw [stretch_top hL hr.le hT] at hQ
    have hT' : v - 1 / 16 ≤ tent u v t' := by
      rcases le_or_gt (v - 1 / 16) (tent u v t') with h1 | h1
      · exact h1
      rcases le_or_gt (tent u v t') (u + 1 / 16) with h2 | h2
      · rw [stretch_bot hL hr.le h2] at hQ; linarith
      · exact hval t' ⟨h2.le, h1.le⟩ hQ.symm
    obtain ⟨a1, a2⟩ := top t ht hT
    obtain ⟨b1, b2⟩ := top t' ht' hT'
    linarith [hend t t' a1 b1 hP]
  rcases le_or_gt (tent u v t) (u + 1 / 16) with hB | hB
  · rw [stretch_bot hL hr.le hB] at hQ
    have hB' : tent u v t' ≤ u + 1 / 16 := by
      rcases le_or_gt (tent u v t') (u + 1 / 16) with h1 | h1
      · exact h1
      rcases le_or_gt (v - 1 / 16) (tent u v t') with h2 | h2
      · rw [stretch_top hL hr.le h2] at hQ; linarith
      · exact hval' t' ⟨h1.le, h2.le⟩ hQ.symm
    obtain ⟨a1, a2⟩ := bot t ht hB
    obtain ⟨b1, b2⟩ := bot t' ht' hB'
    have := hend t t' a1 b1 hP
    rcases a2 with ⟨a2, a3⟩ | ⟨a2, a3⟩ <;> rcases b2 with ⟨b2, b3⟩ | ⟨b2, b3⟩ <;>
      linarith [ht.1, ht.2, ht'.1, ht'.2]
  have hM : tent u v t' ∈ Icc (u + 1 / 16) (v - 1 / 16) := by
    constructor
    · by_contra h1
      rw [stretch_bot hL hr.le (not_le.1 h1).le] at hQ
      linarith [hval' t ⟨hB.le, hT.le⟩ hQ]
    · by_contra h1
      rw [stretch_top hL hr.le (not_le.1 h1).le] at hQ
      linarith [hval t ⟨hB.le, hT.le⟩ hQ]
  have hy : tent u v t = tent u v t' :=
    (stretch_strictMonoOn hL hr.le).injOn ⟨hB.le, hT.le⟩ hM hQ
  rw [across_of_lt hB.le hT.le,
    across_of_lt hM.1 hM.2] at hP
  rcases le_or_gt t (1 / 2) with a | a <;> rcases le_or_gt t' (1 / 2) with b | b
  · rw [tent_of_le a, tent_of_le b] at hy; nlinarith
  · rw [if_pos a, if_neg (not_le.2 b)] at hP; linarith
  · rw [if_neg (not_le.2 a), if_pos b] at hP; linarith
  · rw [tent_of_ge a.le, tent_of_ge b.le] at hy; nlinarith

/-- Every point of positive size lies on the band of that radius. -/
theorem exists_plane_eq (hL : 1 / 2 ≤ v - u) (p : ℝ × ℝ) (hp : 0 < gauge u v p) :
    ∃ t ∈ Icc (0 : ℝ) 1, plane u v (gauge u v p) t = p := by
  obtain ⟨P, θ⟩ := p
  set r := gauge u v (P, θ) with hr
  have hP : |P| ≤ r := le_max_left _ _
  have hhi : θ ≤ v + r / 4 := by
    have : 4 * (θ - v) ≤ r := le_max_of_le_right (le_max_left _ (4 * (u - θ)))
    linarith
  have hlo : u - r / 4 ≤ θ := by
    have : 4 * (u - θ) ≤ r := le_max_of_le_right (le_max_right (4 * (θ - v)) _)
    linarith
  have hPr : P / r * r = P := div_mul_cancel₀ _ hp.ne'
  have hPr' : |P / r| ≤ 1 := by rw [abs_div, abs_of_pos hp, div_le_one hp]; exact hP
  obtain ⟨hPl, hPu⟩ := abs_le.1 hPr'
  have hcl : ∀ a : ℝ, |a| ≤ 1 → max (-1) (min 1 a) = a := fun a ha => by
    rw [min_eq_right (abs_le.1 ha).2, max_eq_right (abs_le.1 ha).1]
  set w := v - u with hw
  have hw0 : 0 < w := by linarith
  have hsm : ∀ a : ℝ, |a| ≤ 1 → |a / (32 * w)| ≤ 1 / 16 := fun a ha => by
    rw [abs_div, abs_of_pos (by linarith : 0 < 32 * w), div_le_iff₀ (by linarith)]
    nlinarith
  rcases eq_or_lt_of_le hhi with htop | htop
  · -- the turn above `v`
    obtain ⟨a1, a2⟩ := abs_le.1 (hsm _ hPr')
    refine ⟨1 / 2 - P / r / (32 * w), ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
    · show across u v r _ = P
      rw [across, wave_of_mid (by linarith) (by linarith), ← hw,
        show 32 * w * (1 / 2 - (1 / 2 - P / r / (32 * w))) = P / r by field_simp; ring,
        hcl _ hPr', mul_comm, hPr]
    · show stretch u v r _ = θ
      rw [htop, stretch_top hL hp.le]
      have he : w * (P / r / (32 * w)) * 2 = P / r / 16 := by field_simp; ring
      rcases le_total (0 : ℝ) (P / r) with h | h
      · rw [tent_of_le (by linarith [div_nonneg h (by linarith : (0 : ℝ) ≤ 32 * w)]), ← hw]
        nlinarith
      · rw [tent_of_ge (by
          linarith [div_nonpos_of_nonpos_of_nonneg h (by linarith : (0 : ℝ) ≤ 32 * w)]), ← hw]
        nlinarith
  rcases eq_or_lt_of_le hlo with hbot | hbot
  · -- the turn below `u`
    have he : w * (P / r / (32 * w)) * 2 = P / r / 16 := by field_simp; ring
    obtain ⟨a1, a2⟩ := abs_le.1 (hsm _ hPr')
    rcases le_total (0 : ℝ) (P / r) with h | h
    · refine ⟨P / r / (32 * w), ⟨div_nonneg h (by linarith), by linarith⟩, Prod.ext ?_ ?_⟩
      · show across u v r _ = P
        rw [across, wave_of_le (by linarith), ← hw,
          show 32 * w * (P / r / (32 * w)) = P / r by field_simp, hcl _ hPr', mul_comm, hPr]
      · show stretch u v r _ = θ
        rw [← hbot, stretch_bot hL hp.le]
        rw [tent_of_le (by linarith), ← hw]
        nlinarith
    · refine ⟨1 + P / r / (32 * w), ⟨by linarith,
        by linarith [div_nonpos_of_nonpos_of_nonneg h (by linarith : (0 : ℝ) ≤ 32 * w)]⟩,
        Prod.ext ?_ ?_⟩
      · show across u v r _ = P
        rw [across, wave_of_ge (by linarith), ← hw,
          show 32 * w * (1 + P / r / (32 * w) - 1) = P / r by field_simp; ring,
          hcl _ hPr', mul_comm, hPr]
      · show stretch u v r _ = θ
        rw [← hbot, stretch_bot hL hp.le]
        rw [tent_of_ge (by linarith), ← hw]
        nlinarith
  -- the two straight strands
  have habs : |P| = r := by
    refine le_antisymm hP (not_lt.1 fun hlt => ?_)
    have : r < r := max_lt hlt (max_lt (by linarith) (by linarith))
    exact lt_irrefl _ this
  obtain ⟨y, hy, hyθ⟩ := intermediate_value_Icc (by linarith : u + 1 / 16 ≤ v - 1 / 16)
    (Continuous.continuousOn (f := stretch u v r) (by unfold stretch; fun_prop))
    (show θ ∈ Icc (stretch u v r (u + 1 / 16)) (stretch u v r (v - 1 / 16)) by
      rw [stretch_bot hL hp.le le_rfl, stretch_top hL hp.le le_rfl]
      exact ⟨hlo, hhi⟩)
  obtain ⟨hy1, hy2⟩ := hy
  set s := (y - u) / (2 * w) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hs1 : s ≤ 1 / 2 := by rw [hs, div_le_iff₀ (by linarith)]; linarith
  have hsy : u + w * (2 * s) = y := by rw [hs]; field_simp; ring
  rcases abs_eq hp.le |>.1 habs with hpos | hneg
  · have ht : tent u v s = y := by rw [tent_of_le hs1, ← hw]; exact hsy
    have htI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, by linarith⟩
    refine ⟨s, htI, Prod.ext ?_ ?_⟩
    · show across u v r s = P
      rw [across_of_lt (by rw [ht]; exact hy1) (by rw [ht]; exact hy2), if_pos hs1, hpos]
    · show stretch u v r _ = θ
      rw [ht]; exact hyθ
  · have ht : tent u v (1 - s) = y := by
      rw [tent_of_ge (by linarith), ← hw, sub_sub_cancel]; exact hsy
    have htI : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hs2 : ¬(1 - s ≤ 1 / 2) := fun h => by
      have hs3 : s = 1 / 2 := by linarith
      have h4 : y = v := by rw [← hsy, hs3, hw]; ring
      linarith
    refine ⟨1 - s, htI, Prod.ext ?_ ?_⟩
    · show across u v r (1 - s) = P
      rw [across_of_lt (by rw [ht]; exact hy1) (by rw [ht]; exact hy2), if_neg hs2, hneg]
    · show stretch u v r _ = θ
      rw [ht]; exact hyθ

end Band

end BingWhitehead
