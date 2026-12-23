/-
The zone of a finger move on a line of the boundary of the cut manifold.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Profile
import Mathlib.Topology.ContinuousOn

/-!
# The zone of a finger move on a line

Over each position `u` the boundary of the cut manifold in a window is a line with coordinate `s`:
a copy of the surface for `s ≤ 0`, a segment of the boundary for `0 ≤ s ≤ L`, the next copy beyond.
After a finger move the annulus is `[α u - 2, α u]`.  The corner at `0` needs a band where
`α ≤ 0`; its ends lean along the slope of `α` so that annulus and bands together form a region
between two continuous graphs.  The corner at `L` is the corner at `0` for the reflected profile.

## Main definitions

* `Sutured.GoodSurface.Profile.bandMap`: the band at the lower corner.
* `Sutured.GoodSurface.Profile.coreLo`, `Sutured.GoodSurface.Profile.coreHi`: the two graphs.

## Main results

* `Sutured.GoodSurface.Profile.injOn_bandMap`, `Sutured.GoodSurface.Profile.image_bandMap`
* `Sutured.GoodSurface.Profile.mem_core_iff`: the core is annulus and bands.
-/

open Set Function

noncomputable section

namespace Sutured.GoodSurface.Profile

variable (a : Profile) (L ε : ℝ)

/-- The height of the annulus top, cut off to the segment. -/
def base (x : ℝ) : ℝ :=
  max 0 (min L (a.level x))

/-- Where the band at the lower corner is to be drawn. -/
def bandDomain : Set (ℝ × ℝ) :=
  {p | a.level p.1 ≤ 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1}

/-- The band at the lower corner. -/
def bandMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (a.shift p.1 |p.2|,
    (if 0 ≤ p.2 then a.base L (a.shift p.1 |p.2|) else 0) + ε * p.2 * -a.level p.1)

/-- The half width of the band over `x`. -/
def weight (x : ℝ) : ℝ :=
  max (-a.level (a.back x 1)) 0

/-- The profile seen from the other end of the segment. -/
def reflect : Profile where
  level u := L + 2 - a.level u
  slope u := -a.slope u
  bend := a.bend
  push := a.push
  hasDerivAt u := (a.hasDerivAt u).const_sub _
  lipschitz u v := by
    rw [show -a.slope u - -a.slope v = -(a.slope u - a.slope v) by ring, abs_neg]
    exact a.lipschitz u v
  slope_eq_zero u h := by rw [a.slope_eq_zero u h, neg_zero]
  push_pos := a.push_pos
  push_mul_bend_le := a.push_mul_bend_le

/-- The upper end of the zone. -/
def coreHi (x : ℝ) : ℝ :=
  a.base L x + ε * a.weight x + ε * (a.reflect L).weight x

/-- The lower end of the zone. -/
def coreLo (x : ℝ) : ℝ :=
  L - (a.reflect L).coreHi L ε x

variable {L ε}

theorem reflect_reflect : (a.reflect L).reflect L = a := by
  obtain ⟨l, s, b, d, _, _, _, _, _⟩ := a
  simp [reflect]

theorem one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨zero_le_one, le_rfl⟩

theorem zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_rfl, zero_le_one⟩

theorem abs_mem {t : ℝ} (h : t ∈ Icc (-1 : ℝ) 1) : |t| ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg t, abs_le.2 h⟩

theorem base_nonneg (x : ℝ) : 0 ≤ a.base L x :=
  le_max_left _ _

theorem base_eq_zero {x : ℝ} (h : a.level x ≤ 0) : a.base L x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem base_pos (hL : 0 < L) {x : ℝ} (h : 0 < a.level x) : 0 < a.base L x :=
  (lt_min hL h).trans_le (le_max_right _ _)

theorem weight_nonneg (x : ℝ) : 0 ≤ a.weight x :=
  le_max_right _ _

theorem continuous_base : Continuous (a.base L) :=
  continuous_const.max (continuous_const.min a.continuous_level)

theorem continuous_weight : Continuous a.weight :=
  ((a.continuous_level.comp (a.continuous_back.comp_continuous
    (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, one_mem⟩)).neg).max continuous_const

theorem continuous_coreHi : Continuous (a.coreHi L ε) :=
  ((a.continuous_base.add (continuous_const.mul a.continuous_weight)).add
    (continuous_const.mul (a.reflect L).continuous_weight))

theorem continuous_coreLo : Continuous (a.coreLo L ε) :=
  continuous_const.sub (a.reflect L).continuous_coreHi

/-- Off `[-1, 1]` the band is vertical. -/
theorem bandMap_of_one_le {p : ℝ × ℝ} (hp : p ∈ a.bandDomain) (h : 1 ≤ |p.1|) :
    a.bandMap L ε p = (p.1, ε * -a.level p.1 * p.2) := by
  have hs := a.shift_of_one_le h |p.2|
  simp only [bandMap, hs, a.base_eq_zero hp.1, ite_self, zero_add, Prod.mk.injEq, true_and]
  ring

/-- The band starts on the corner. -/
theorem bandMap_zero {u : ℝ} (h : a.level u ≤ 0) : a.bandMap L ε (u, 0) = (u, 0) := by
  simp [bandMap, a.base_eq_zero h]

theorem continuousOn_bandMap : ContinuousOn (a.bandMap L ε) a.bandDomain := by
  have h1 : Continuous fun p : ℝ × ℝ => a.shift p.1 |p.2| :=
    a.continuous_shift.comp (continuous_fst.prodMk continuous_snd.abs)
  have h2 : Continuous fun p : ℝ × ℝ => ε * p.2 * -a.level p.1 :=
    (continuous_const.mul continuous_snd).mul (a.continuous_level.comp continuous_fst).neg
  refine h1.continuousOn.prodMk (ContinuousOn.add ?_ h2.continuousOn)
  refine ContinuousOn.if (fun p hp => ?_) (a.continuous_base.comp h1).continuousOn
    continuousOn_const
  have h0 : p.2 = 0 := by
    have := frontier_le_subset_eq continuous_const continuous_snd hp.2
    exact this.symm
  simp [h0, a.base_eq_zero hp.1.1]

/-- A point of the band over `x` at time `τ` comes from `back x τ`. -/
theorem back_bandMap_fst {p : ℝ × ℝ} (hp : p ∈ a.bandDomain) :
    a.back (a.bandMap L ε p).1 |p.2| = p.1 :=
  a.back_shift (abs_mem hp.2) _

/-- Two times at one height in one half band are equal, or they are ends. -/
theorem eq_of_mul_level_eq (htr : ∀ u, a.level u = 0 → a.slope u ≠ 0) {τ σ x : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1) (h : τ ≤ σ)
    (h₁ : a.level (a.back x τ) ≤ 0) (heq : τ * -a.level (a.back x τ) = σ * -a.level (a.back x σ)) :
    τ = σ := by
  rcases h.eq_or_lt with h | h
  · exact h
  exfalso
  have hmono := a.level_back_antitone hτ hσ h.le x
  have h₀ : a.level (a.back x σ) = 0 := by
    by_contra hne
    have h' : a.level (a.back x σ) < 0 := lt_of_le_of_ne (hmono.trans h₁) hne
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_neg hmono) hτ.1,
      mul_lt_mul_of_pos_right h (neg_pos.2 h')]
  have := a.level_back_lt hτ hσ h (htr _ h₀)
  linarith

theorem injOn_bandMap (hL : 0 < L) (hε : 0 < ε) (htr : ∀ u, a.level u = 0 → a.slope u ≠ 0) :
    InjOn (a.bandMap L ε) a.bandDomain := by
  rintro ⟨u, t⟩ hp ⟨v, r⟩ hq he
  have hbu := a.back_bandMap_fst (L := L) (ε := ε) hp
  have hbv := a.back_bandMap_fst (L := L) (ε := ε) hq
  rw [← he] at hbv
  have hx := congrArg Prod.snd he
  simp only [bandMap] at hbu hbv hx
  set x := a.shift u |t|
  have hxv : a.shift v |r| = x := (congrArg Prod.fst he).symm
  rw [hxv] at hx
  have key : ∀ {t r u v : ℝ}, t ∈ Icc (-1 : ℝ) 1 → r ∈ Icc (-1 : ℝ) 1 → a.back x |t| = u →
      a.back x |r| = v → a.level u ≤ 0 → a.level v ≤ 0 → 0 ≤ t → r < 0 →
      a.base L x + ε * t * -a.level u = 0 + ε * r * -a.level v → False := by
    intro t r u v ht hr hu hv hlu hlv htn hrn heq
    have h₁ : 0 ≤ ε * t * -a.level u := by
      have := neg_nonneg.2 hlu
      positivity
    have h₂ : ε * r * -a.level v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε.le hrn.le)
        (neg_nonneg.2 hlv)
    have hb := a.base_nonneg (L := L) x
    have h₃ : a.level v = 0 := by
      have h0 : ε * r * -a.level v = 0 := by linarith
      simpa [hε.ne', hrn.ne] using h0
    have hpos : 0 < a.level x := by
      have h' := a.level_back_lt zero_mem (abs_mem hr) (abs_pos.2 hrn.ne)
        (show a.slope (a.back x |r|) ≠ 0 by rw [hv]; exact htr v h₃)
      rwa [back_zero, hv, h₃] at h'
    linarith [a.base_pos hL hpos]
  have hsame : |t| = |r| → u = v := fun h => by rw [← hbu, h, hbv]
  rcases le_or_gt 0 t with ht | ht <;> rcases le_or_gt 0 r with hr | hr
  · rw [if_pos ht, if_pos hr, add_right_inj] at hx
    rw [abs_of_nonneg ht] at hbu hsame
    rw [abs_of_nonneg hr] at hbv hsame
    have hx' : t * -a.level u = r * -a.level v := by
      rwa [mul_assoc, mul_assoc, mul_right_inj' hε.ne'] at hx
    have htr' : t = r := by
      rcases le_total t r with h | h
      · exact a.eq_of_mul_level_eq htr (x := x) ⟨ht, hp.2.2⟩ ⟨hr, hq.2.2⟩ h (by rw [hbu]; exact hp.1)
          (by rw [hbu, hbv]; exact hx')
      · exact (a.eq_of_mul_level_eq htr (x := x) ⟨hr, hq.2.2⟩ ⟨ht, hp.2.2⟩ h
          (by rw [hbv]; exact hq.1) (by rw [hbu, hbv]; exact hx'.symm)).symm
    rw [hsame htr', htr']
  · rw [if_pos ht, if_neg hr.not_ge] at hx
    exact (key hp.2 hq.2 hbu hbv hp.1 hq.1 ht hr hx).elim
  · rw [if_neg ht.not_ge, if_pos hr] at hx
    exact (key hq.2 hp.2 hbv hbu hq.1 hp.1 hr ht hx.symm).elim
  · rw [if_neg ht.not_ge, if_neg hr.not_ge, add_right_inj] at hx
    rw [abs_of_neg ht] at hbu hsame
    rw [abs_of_neg hr] at hbv hsame
    have hx' : -t * -a.level u = -r * -a.level v := by
      rw [mul_assoc, mul_assoc, mul_right_inj' hε.ne'] at hx
      linarith
    have hmt : -t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hp.2.1]⟩
    have hmr : -r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hq.2.1]⟩
    have htr' : -t = -r := by
      rcases le_total (-t) (-r) with h | h
      · exact a.eq_of_mul_level_eq htr (x := x) hmt hmr h (by rw [hbu]; exact hp.1)
          (by rw [hbu, hbv]; exact hx')
      · exact (a.eq_of_mul_level_eq htr (x := x) hmr hmt h (by rw [hbv]; exact hq.1)
          (by rw [hbu, hbv]; exact hx'.symm)).symm
    rw [hsame htr', neg_injective htr']

/-- The band over each point is two intervals. -/
theorem image_bandMap (hε : 0 < ε) :
    a.bandMap L ε '' a.bandDomain = {p | a.level (a.back p.1 1) ≤ 0 ∧
      (p.2 ∈ Icc (a.base L p.1) (a.base L p.1 + ε * a.weight p.1) ∨
        p.2 ∈ Icc (-(ε * a.weight p.1)) 0)} := by
  ext ⟨x, s⟩
  constructor
  · rintro ⟨⟨u, t⟩, hp, he⟩
    have hb := a.back_bandMap_fst (L := L) (ε := ε) hp
    rw [he] at hb
    change a.back x |t| = u at hb
    have hle := a.level_back_antitone (abs_mem hp.2) one_mem (abs_mem hp.2).2 x
    rw [hb] at hle
    have hu : a.level u ≤ 0 := hp.1
    refine ⟨hle.trans hu, ?_⟩
    have hw : -a.level u ≤ a.weight x := (neg_le_neg hle).trans (le_max_left _ _)
    have hw0 : 0 ≤ a.weight x := le_max_right _ _
    obtain ⟨hx, hs⟩ := Prod.mk.injEq .. ▸ he
    change a.shift u |t| = x at hx
    simp only at hs
    rw [hx] at hs
    have hm : |t| * -a.level u ≤ a.weight x :=
      (mul_le_of_le_one_left (neg_nonneg.2 hu) (abs_mem hp.2).2).trans hw
    rcases le_or_gt 0 t with ht | ht
    · rw [if_pos ht] at hs
      rw [abs_of_nonneg ht] at hm
      refine Or.inl ⟨?_, ?_⟩
      · show a.base L x ≤ s
        rw [← hs]
        have := neg_nonneg.2 hu
        exact le_add_of_nonneg_right (by positivity)
      · show s ≤ _
        rw [← hs, mul_assoc]
        gcongr
    · rw [if_neg ht.not_ge, zero_add] at hs
      rw [abs_of_neg ht] at hm
      refine Or.inr ⟨?_, ?_⟩
      · show _ ≤ s
        rw [← hs]
        have := mul_le_mul_of_nonneg_left hm hε.le
        linarith
      · show s ≤ 0
        rw [← hs]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε.le ht.le)
          (neg_nonneg.2 hu)
  · rintro ⟨h1, hs⟩
    change a.level (a.back x 1) ≤ 0 at h1
    have hwt : a.weight x = -a.level (a.back x 1) := max_eq_left (neg_nonneg.2 h1)
    have key : ∀ c : ℝ, 0 ≤ c → c ≤ -a.level (a.back x 1) →
        ∃ τ ∈ Icc (0 : ℝ) 1, a.level (a.back x τ) ≤ 0 ∧ τ * -a.level (a.back x τ) = c := by
      intro c hc hc'
      have hcb : ContinuousOn (fun τ => a.level (a.back x τ)) (Icc 0 1) :=
        a.continuous_level.comp_continuousOn (a.continuous_back.comp
          (continuous_const.prodMk continuous_id).continuousOn fun τ hτ => ⟨trivial, hτ⟩)
      obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc zero_le_one
        (continuousOn_id.mul (hcb.neg.sup continuousOn_const))
        (show c ∈ Icc ((fun τ => τ * max (-a.level (a.back x τ)) 0) 0)
            ((fun τ => τ * max (-a.level (a.back x τ)) 0) 1) by
          simpa [max_eq_left (neg_nonneg.2 h1)] using And.intro hc hc')
      change τ * max (-a.level (a.back x τ)) 0 = c at he
      by_cases hle : a.level (a.back x τ) ≤ 0
      · exact ⟨τ, hτ, hle, by rwa [max_eq_left (neg_nonneg.2 hle)] at he⟩
      · -- the height is zero, reached also at the first zero of the profile
        rw [max_eq_right (by linarith [not_le.1 hle]), mul_zero] at he
        subst he
        obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Icc' hτ.2 (hcb.mono (Icc_subset_Icc_left hτ.1))
          (show (0 : ℝ) ∈ Icc _ _ from ⟨h1, (not_le.1 hle).le⟩)
        exact ⟨σ, ⟨hτ.1.trans hσ.1, hσ.2⟩, hσ0.le, by simp [hσ0]⟩
    rcases hs with hs | hs
    · obtain ⟨τ, hτ, hle, he⟩ := key ((s - a.base L x) / ε)
        (div_nonneg (sub_nonneg.2 hs.1) hε.le)
        (by rw [div_le_iff₀ hε, ← hwt]; linarith [hs.2])
      refine ⟨(a.back x τ, τ), ⟨hle, by linarith [hτ.1], hτ.2⟩, ?_⟩
      rw [bandMap, abs_of_nonneg hτ.1, if_pos hτ.1, a.shift_back hτ, mul_assoc, he,
        mul_div_cancel₀ _ hε.ne', add_sub_cancel]
    · rcases hs.2.eq_or_lt with h0 | hneg
      · obtain ⟨τ, hτ, hle, he⟩ := key 0 le_rfl (neg_nonneg.2 h1)
        by_cases hτ0 : τ = 0
        · refine ⟨(a.back x τ, τ), ⟨hle, by linarith [hτ.1], hτ.2⟩, ?_⟩
          subst hτ0
          simp only [back_zero] at hle ⊢
          change s = 0 at h0
          subst h0
          simp [bandMap, a.base_eq_zero hle]
        · refine ⟨(a.back x τ, -τ), ⟨hle, by linarith [hτ.2], by linarith [hτ.1]⟩, ?_⟩
          rw [bandMap, abs_neg, abs_of_nonneg hτ.1,
            if_neg (by linarith [hτ.1.lt_of_ne' hτ0]), a.shift_back hτ]
          simp only [zero_add, mul_neg, neg_mul, neg_neg, Prod.mk.injEq, true_and]
          change s = 0 at h0
          rw [h0]
          linear_combination (-ε) * he
      · obtain ⟨τ, hτ, hle, he⟩ := key (-s / ε) (div_nonneg (neg_nonneg.2 hs.2) hε.le)
          (by rw [div_le_iff₀ hε, ← hwt]; linarith [hs.1])
        have hτ0 : τ ≠ 0 := fun h => by
          subst h
          rw [zero_mul] at he
          exact (div_pos (neg_pos.2 hneg) hε).ne he
        refine ⟨(a.back x τ, -τ), ⟨hle, by linarith [hτ.2], by linarith [hτ.1]⟩, ?_⟩
        rw [bandMap, abs_neg, abs_of_nonneg hτ.1, if_neg (by linarith [hτ.1.lt_of_ne' hτ0]),
          a.shift_back hτ]
        simp only [zero_add, mul_neg, neg_mul, neg_neg, Prod.mk.injEq, true_and]
        rw [mul_assoc, mul_comm τ]
        have := he
        field_simp at this ⊢
        linarith

theorem reflect_base (hL : 0 ≤ L) (x : ℝ) :
    L - (a.reflect L).base L x = max 0 (min L (a.level x - 2)) := by
  simp only [base, reflect]
  rcases le_total (a.level x - 2) 0 with h | h <;>
    rcases le_total (a.level x - 2) L with h' | h' <;>
      simp [min_def, max_def] <;> split_ifs <;> linarith

theorem coreLo_le {x : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    a.coreLo L ε x ≤ max 0 (min L (a.level x - 2)) := by
  rw [← a.reflect_base hL, coreLo, coreHi]
  linarith [mul_nonneg hε ((a.reflect L).weight_nonneg x),
    mul_nonneg hε (((a.reflect L).reflect L).weight_nonneg x)]

theorem base_le_coreHi {x : ℝ} (hε : 0 ≤ ε) : a.base L x ≤ a.coreHi L ε x := by
  rw [coreHi]
  linarith [mul_nonneg hε (a.weight_nonneg x),
    mul_nonneg hε ((a.reflect L).weight_nonneg x)]

/-- Below the core is the copy or the part below the annulus. -/
theorem lt_of_lt_coreLo (hL : 0 ≤ L) (hε : 0 ≤ ε) {x s : ℝ} (h : s < a.coreLo L ε x) :
    s < 0 ∨ s < a.level x - 2 := by
  have h' := h.trans_le (a.coreLo_le hL hε)
  rcases lt_max_iff.1 h' with h' | h'
  exacts [Or.inl h', Or.inr (h'.trans_le (min_le_right _ _))]

/-- Above the core is the next copy or the part above the annulus. -/
theorem lt_of_coreHi_lt (hε : 0 ≤ ε) {x s : ℝ} (h : a.coreHi L ε x < s) :
    L < s ∨ a.level x < s := by
  have h' := ((le_max_right 0 _).trans (a.base_le_coreHi hε)).trans_lt h
  exact min_lt_iff.1 h'

section Core

variable (hL : 0 < L) (hov : 10 * a.push * a.bend ^ 2 < min L 2)
include hL hov

omit hL in
/-- Where the lower corner has a band the annulus is low. -/
theorem level_lt_of_weight {x : ℝ} (h : a.level (a.back x 1) ≤ 0) :
    a.level x < L ∧ a.level x < 2 ∧ 0 < (a.reflect L).level ((a.reflect L).back x 1) := by
  have hx := a.level_le_back_add one_mem x
  have hr := (a.reflect L).level_le_back_add one_mem x
  have h₁ := hov.trans_le (min_le_left L 2)
  have h₂ := hov.trans_le (min_le_right L 2)
  refine ⟨by linarith, by linarith, ?_⟩
  have e1 : (a.reflect L).level x = L + 2 - a.level x := rfl
  have e2 : 10 * (a.reflect L).push * (a.reflect L).bend ^ 2 = 10 * a.push * a.bend ^ 2 := rfl
  linarith

/-- Over the lower band the core runs from its bottom to its top. -/
theorem core_eq_of_weight {x : ℝ} (h : a.level (a.back x 1) ≤ 0) :
    a.coreLo L ε x = -(ε * a.weight x) ∧ a.coreHi L ε x = a.base L x + ε * a.weight x := by
  obtain ⟨h₁, h₂, h₃⟩ := a.level_lt_of_weight hov h
  have hw : (a.reflect L).weight x = 0 := max_eq_right (by linarith)
  refine ⟨?_, by simp [coreHi, hw]⟩
  have hb := a.reflect_base hL.le x
  rw [max_eq_left ((min_le_right _ _).trans (by linarith))] at hb
  simp only [coreLo, coreHi, reflect_reflect, hw]
  linarith

theorem mem_core_iff_of_weight (hε : 0 ≤ ε) {x : ℝ} (h : a.level (a.back x 1) ≤ 0) (s : ℝ) :
    s ∈ Icc (a.coreLo L ε x) (a.coreHi L ε x) ↔
      (s ∈ Icc 0 L ∧ s ∈ Icc (a.level x - 2) (a.level x)) ∨
        s ∈ Icc (a.base L x) (a.base L x + ε * a.weight x) ∨ s ∈ Icc (-(ε * a.weight x)) 0 := by
  obtain ⟨hlo, hhi⟩ := a.core_eq_of_weight (ε := ε) hL hov h
  obtain ⟨h₁, h₂, -⟩ := a.level_lt_of_weight hov h
  have hb0 := a.base_nonneg (L := L) x
  have hw := mul_nonneg hε (a.weight_nonneg x)
  rw [hlo, hhi]
  constructor
  · intro hs
    rcases le_total s 0 with h0 | h0
    · exact Or.inr (Or.inr ⟨hs.1, h0⟩)
    rcases le_total (a.base L x) s with hb | hb
    · exact Or.inr (Or.inl ⟨hb, hs.2⟩)
    rcases le_or_gt (a.level x) 0 with hl | hl
    · rw [a.base_eq_zero hl] at hb
      exact Or.inr (Or.inl ⟨by rw [a.base_eq_zero hl]; exact h0, hs.2⟩)
    · have hbe : a.base L x = a.level x := by
        rw [base, min_eq_right h₁.le, max_eq_right hl.le]
      rw [hbe] at hb
      exact Or.inl ⟨⟨h0, hb.trans h₁.le⟩, by linarith, hb⟩
  · rintro (⟨hsL, hsA⟩ | hs | hs)
    · have hbe : s ≤ a.base L x := (le_min hsL.2 hsA.2).trans (le_max_right _ _)
      exact ⟨by linarith [hsL.1], by linarith⟩
    · exact ⟨by linarith [hs.1], hs.2⟩
    · exact ⟨hs.1, by linarith [hs.2]⟩

omit hL hov in
theorem coreLo_eq_sub (x : ℝ) : a.coreLo L ε x = L - (a.reflect L).coreHi L ε x :=
  rfl

omit hL hov in
theorem coreHi_eq_sub (x : ℝ) : a.coreHi L ε x = L - (a.reflect L).coreLo L ε x := by
  rw [coreLo, reflect_reflect, sub_sub_cancel]

/-- **The core is the annulus and the bands.** -/
theorem mem_core_iff (hε : 0 ≤ ε) (x s : ℝ) :
    s ∈ Icc (a.coreLo L ε x) (a.coreHi L ε x) ↔
      (s ∈ Icc 0 L ∧ s ∈ Icc (a.level x - 2) (a.level x)) ∨
        (a.level (a.back x 1) ≤ 0 ∧ (s ∈ Icc (a.base L x) (a.base L x + ε * a.weight x) ∨
          s ∈ Icc (-(ε * a.weight x)) 0)) ∨
        ((a.reflect L).level ((a.reflect L).back x 1) ≤ 0 ∧
          (L - s ∈ Icc ((a.reflect L).base L x)
              ((a.reflect L).base L x + ε * (a.reflect L).weight x) ∨
            L - s ∈ Icc (-(ε * (a.reflect L).weight x)) 0)) := by
  have hov' : 10 * (a.reflect L).push * (a.reflect L).bend ^ 2 < min L 2 := hov
  by_cases h : a.level (a.back x 1) ≤ 0
  · have h₃ := (a.level_lt_of_weight hov h).2.2
    rw [a.mem_core_iff_of_weight hL hov hε h s]
    simp [h, h₃.not_ge]
  by_cases h' : (a.reflect L).level ((a.reflect L).back x 1) ≤ 0
  · have hflip : s ∈ Icc (a.coreLo L ε x) (a.coreHi L ε x) ↔
        L - s ∈ Icc ((a.reflect L).coreLo L ε x) ((a.reflect L).coreHi L ε x) := by
      rw [a.coreHi_eq_sub, coreLo_eq_sub]
      constructor <;> intro hs <;> constructor <;> linarith [hs.1, hs.2]
    rw [hflip, (a.reflect L).mem_core_iff_of_weight hL hov' hε h' (L - s)]
    simp only [h, h', false_and, true_and, false_or]
    refine or_congr_left (and_congr ?_ ?_) <;>
      simp only [reflect, mem_Icc] <;> constructor <;> intro hs <;> constructor <;>
        linarith [hs.1, hs.2]
  -- no band over `x`
  have hp : 0 ≤ a.level x := by
    by_contra hn
    exact h ((a.level_back_antitone zero_mem one_mem zero_le_one x).trans
      (by rw [back_zero]; linarith [not_le.1 hn]))
  have hq : a.level x ≤ L + 2 := by
    by_contra hn
    refine h' (((a.reflect L).level_back_antitone zero_mem one_mem zero_le_one x).trans ?_)
    rw [back_zero]
    show L + 2 - a.level x ≤ 0
    linarith [not_le.1 hn]
  have hw : a.weight x = 0 := max_eq_right (by linarith [not_le.1 h])
  have hw' : (a.reflect L).weight x = 0 := max_eq_right (by linarith [not_le.1 h'])
  have hlo : a.coreLo L ε x = max 0 (min L (a.level x - 2)) := by
    rw [← a.reflect_base hL.le, coreLo, coreHi, reflect_reflect, hw, hw']
    ring
  have hhi : a.coreHi L ε x = max 0 (min L (a.level x)) := by
    rw [coreHi, hw, hw', base]
    ring
  simp only [h, h', false_and, or_false, hlo, hhi, mem_Icc]
  rcases le_total (a.level x - 2) 0 with h₁ | h₁ <;> rcases le_total (a.level x) L with h₂ | h₂
  all_goals
    simp only [min_eq_right (show a.level x - 2 ≤ L by linarith), max_eq_left, max_eq_right,
      min_eq_left, min_eq_right, h₁, h₂, hp, hL.le]
    constructor <;> intro hs
    · exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs.2]⟩
    · exact ⟨by linarith [hs.1.1, hs.2.1], by linarith [hs.1.2, hs.2.2]⟩

/-- The core is never empty. -/
theorem coreLo_lt_coreHi (hε : 0 < ε) (htr : ∀ u, a.level u = 0 → a.slope u ≠ 0)
    (htr' : ∀ u, a.level u = L + 2 → a.slope u ≠ 0) (x : ℝ) :
    a.coreLo L ε x < a.coreHi L ε x := by
  have hlo := a.coreLo_le (x := x) hL.le hε.le
  have hhi := a.base_le_coreHi (L := L) (x := x) hε.le
  by_cases h : a.level x ≤ 0
  · -- the band has positive width
    have hne : a.level (a.back x 1) < 0 := by
      rcases h.eq_or_lt with h0 | h0
      · refine lt_of_le_of_ne ((a.level_back_antitone zero_mem one_mem zero_le_one x).trans
          (by rw [back_zero]; exact h)) fun he => ?_
        have := a.level_back_lt zero_mem one_mem zero_lt_one (htr _ he)
        rw [back_zero, he, h0] at this
        exact lt_irrefl _ this
      · exact ((a.level_back_antitone zero_mem one_mem zero_le_one x).trans_eq
          (by rw [back_zero])).trans_lt h0
    obtain ⟨h1, h2⟩ := a.core_eq_of_weight (ε := ε) hL hov hne.le
    have hw : 0 < ε * a.weight x := mul_pos hε (lt_max_of_lt_left (neg_pos.2 hne))
    linarith [a.base_nonneg (L := L) x]
  by_cases h' : L + 2 ≤ a.level x
  · have hov' : 10 * (a.reflect L).push * (a.reflect L).bend ^ 2 < min L 2 := hov
    have h'' : (a.reflect L).level x ≤ 0 := by
      show L + 2 - a.level x ≤ 0
      linarith
    have hne : (a.reflect L).level ((a.reflect L).back x 1) < 0 := by
      rcases h''.eq_or_lt with h0 | h0
      · refine lt_of_le_of_ne (((a.reflect L).level_back_antitone zero_mem one_mem zero_le_one
          x).trans (by rw [back_zero]; exact h'')) fun he => ?_
        have hne' : (a.reflect L).slope ((a.reflect L).back x 1) ≠ 0 := neg_ne_zero.2 <| htr' _ <| by
          have he' : L + 2 - a.level ((a.reflect L).back x 1) = 0 := he
          linarith
        have := (a.reflect L).level_back_lt zero_mem one_mem zero_lt_one hne'
        rw [back_zero, he, h0] at this
        exact lt_irrefl _ this
      · exact (((a.reflect L).level_back_antitone zero_mem one_mem zero_le_one x).trans_eq
          (by rw [back_zero])).trans_lt h0
    obtain ⟨h1, h2⟩ := (a.reflect L).core_eq_of_weight (ε := ε) hL hov' hne.le
    have hw : 0 < ε * (a.reflect L).weight x := mul_pos hε (lt_max_of_lt_left (neg_pos.2 hne))
    have := (a.reflect L).base_nonneg (L := L) x
    rw [a.coreHi_eq_sub, coreLo_eq_sub, h1, h2]
    linarith
  refine (hlo.trans_lt ?_).trans_le hhi
  rw [base]
  rcases le_total (a.level x) L with h₂ | h₂
  · rw [min_eq_right h₂, min_eq_right (by linarith), max_eq_right (not_le.1 h).le]
    exact max_lt (not_le.1 h) (by linarith)
  · rw [min_eq_left h₂, max_eq_right hL.le]
    exact max_lt hL ((min_le_right _ _).trans_lt (by linarith [not_le.1 h']))

end Core

end Sutured.GoodSurface.Profile
