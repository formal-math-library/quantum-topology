/-
The levels along the band between a handlebody and the surface of its lens.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.HandlebodyDomain
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# Levels along a band

The rounded profile falls along a band from half the depth of the standard collar to zero.  It
falls as along the collar at the start, and at the end so that over the flat part the height is
linear of a given slope in the parameter of the outgoing collar of a cylinder.  The slope can be
changed without changing the levels away from the end.

## Main definitions

* `FieldTheoryResults.Orbifold.IsBandLevel`: such a function of the height.

## Main results

* `FieldTheoryResults.Orbifold.exists_isBandLevel`: one exists for every positive slope.
* `FieldTheoryResults.Orbifold.IsBandLevel.exists_slope`: the slope is changed near the end only.
-/

open Set Filter
open scoped ContDiff Topology
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.DoubleModel (collarLevel)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The levels along a band**: they fall from half the depth to zero, at the start as along the
collar in space, at the end with a height that is linear of slope `m` over the flat part. -/
structure IsBandLevel (g : ℕ) (m : ℝ) (c : ℝ → ℝ) : Prop where
  /-- The level depends smoothly on the height. -/
  contDiffAt : ∀ h ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ c h
  /-- The level falls. -/
  deriv_neg : ∀ h ∈ Icc (0 : ℝ) 1, deriv c h < 0
  /-- It starts at half the depth. -/
  zero : c 0 = Canon.StandardCollar.level g / 2
  /-- It ends at zero. -/
  one : c 1 = 0
  /-- Near the start it is the level of the collar in space. -/
  bottom : ∀ᶠ h in 𝓝[≥] (0 : ℝ), c h = collarLevel g (-(h / (1 - 2 * h)))
  /-- Near the end the height over the flat part is linear of slope `m`. -/
  top : ∀ᶠ h in 𝓝[≤] (1 : ℝ), √(edge - c h) = √edge - m * ((1 - h) / (2 * h - 1))

namespace IsBandLevel

variable {g : ℕ} {m : ℝ} {c : ℝ → ℝ}

/-- The level falls strictly. -/
theorem strictAntiOn (hc : IsBandLevel g m c) : StrictAntiOn c (Icc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun h hh => (hc.contDiffAt h hh).continuousAt.continuousWithinAt)
    fun h hh => hc.deriv_neg h (interior_subset hh)

/-- The levels lie between zero and half the depth. -/
theorem mem_Icc (hc : IsBandLevel g m c) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    c h ∈ Icc 0 (Canon.StandardCollar.level g / 2) :=
  ⟨hc.one ▸ hc.strictAntiOn.antitoneOn hh (right_mem_Icc.2 zero_le_one) hh.2,
    hc.zero ▸ hc.strictAntiOn.antitoneOn (left_mem_Icc.2 zero_le_one) hh hh.1⟩

/-- The levels are below the depth. -/
theorem mem_Ico (hc : IsBandLevel g m c) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    c h ∈ Ico 0 (Canon.StandardCollar.level g) :=
  ⟨(hc.mem_Icc hh).1,
    (hc.mem_Icc hh).2.trans_lt (half_lt_self (Canon.StandardCollar.level_spec g).1)⟩

/-- The level is zero at the end only. -/
theorem eq_zero_iff (hc : IsBandLevel g m c) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    c h = 0 ↔ h = 1 :=
  hc.one ▸ hc.strictAntiOn.injOn.eq_iff hh (right_mem_Icc.2 zero_le_one)

/-- Every level up to half the depth is taken. -/
theorem exists_eq (hc : IsBandLevel g m c) {v : ℝ}
    (hv : v ∈ Icc 0 (Canon.StandardCollar.level g / 2)) : ∃ h ∈ Icc (0 : ℝ) 1, c h = v := by
  have := intermediate_value_Icc' zero_le_one
    (fun h hh => (hc.contDiffAt h hh).continuousAt.continuousWithinAt)
  rw [hc.zero, hc.one] at this
  exact this hv

end IsBandLevel

/-- Of two rising functions, the lower one before an interval and the upper one after it. -/
private theorem exists_rising_switch {p a b q : ℝ} (hab : a < b) {f₀ f₁ : ℝ → ℝ}
    (h₀ : ∀ t ∈ Icc p b, ContDiffAt ℝ ∞ f₀ t ∧ 0 < deriv f₀ t)
    (h₁ : ∀ t ∈ Icc a q, ContDiffAt ℝ ∞ f₁ t ∧ 0 < deriv f₁ t)
    (hle : ∀ t ∈ Icc a b, f₀ t ≤ f₁ t) :
    ∃ φ : ℝ → ℝ, (∀ t ∈ Icc p q, ContDiffAt ℝ ∞ φ t ∧ 0 < deriv φ t) ∧
      (∀ t ≤ a, φ t = f₀ t) ∧ ∀ t, b ≤ t → φ t = f₁ t := by
  set χ := MonotoneInterpolation.switch a b
  set φ : ℝ → ℝ := fun t => f₀ t + χ t * (f₁ t - f₀ t)
  have hleft : ∀ t ≤ a, φ t = f₀ t := fun t ht => by
    simp [φ, χ, MonotoneInterpolation.switch_of_le hab ht]
  have hright : ∀ t, b ≤ t → φ t = f₁ t := fun t ht => by
    simp [φ, χ, MonotoneInterpolation.switch_of_ge hab ht]
  refine ⟨φ, fun t ht => ?_, hleft, hright⟩
  rcases lt_or_ge t a with hta | hta
  · have e : φ =ᶠ[𝓝 t] f₀ := by
      filter_upwards [Iio_mem_nhds hta] with s hs using hleft s hs.le
    obtain ⟨hd, hp⟩ := h₀ t ⟨ht.1, hta.le.trans hab.le⟩
    exact ⟨hd.congr_of_eventuallyEq e, e.deriv_eq ▸ hp⟩
  rcases lt_or_ge b t with htb | htb
  · have e : φ =ᶠ[𝓝 t] f₁ := by
      filter_upwards [Ioi_mem_nhds htb] with s hs using hright s hs.le
    obtain ⟨hd, hp⟩ := h₁ t ⟨hta, ht.2⟩
    exact ⟨hd.congr_of_eventuallyEq e, e.deriv_eq ▸ hp⟩
  obtain ⟨hd₀, hp₀⟩ := h₀ t ⟨ht.1, htb⟩
  obtain ⟨hd₁, hp₁⟩ := h₁ t ⟨hta, ht.2⟩
  have hχ : ContDiffAt ℝ ∞ χ t := (MonotoneInterpolation.contDiff_switch a b).contDiffAt
  refine ⟨hd₀.add (hχ.mul (hd₁.sub hd₀)), ?_⟩
  have h : HasDerivAt φ
      (deriv f₀ t + (deriv χ t * (f₁ t - f₀ t) + χ t * (deriv f₁ t - deriv f₀ t))) t :=
    (hd₀.differentiableAt (by simp)).hasDerivAt.add
      ((hχ.differentiableAt (by simp)).hasDerivAt.mul
        ((hd₁.differentiableAt (by simp)).hasDerivAt.sub
          (hd₀.differentiableAt (by simp)).hasDerivAt))
  rw [h.deriv]
  have q1 : χ t ≤ 1 := MonotoneInterpolation.switch_le_one a b t
  have q0 : 0 ≤ χ t := MonotoneInterpolation.switch_nonneg a b t
  have q2 : 0 ≤ deriv χ t * (f₁ t - f₀ t) :=
    mul_nonneg (MonotoneInterpolation.deriv_switch_nonneg hab t) (sub_nonneg.2 (hle t ⟨hta, htb⟩))
  rcases eq_or_lt_of_le q0 with e | e
  · rw [← e]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 q1) hp₀.le, mul_pos e hp₁]

/-- Rising germs at the two ends of the unit interval, the first below the second, are joined. -/
private theorem exists_rising_germs {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀)
    (hb : b₀ < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1) {f₀ f₁ : ℝ → ℝ}
    (h₀ : ∀ t ∈ Icc 0 b₀, ContDiffAt ℝ ∞ f₀ t ∧ 0 < deriv f₀ t)
    (h₁ : ∀ t ∈ Icc a₁ 1, ContDiffAt ℝ ∞ f₁ t ∧ 0 < deriv f₁ t)
    (hgap : f₀ b₀ < f₁ a₁) :
    ∃ φ : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ φ t ∧ 0 < deriv φ t) ∧
      (∀ t ≤ a₀, φ t = f₀ t) ∧ ∀ t, b₁ ≤ t → φ t = f₁ t := by
  set κ := (f₁ a₁ - f₀ b₀) / 2 with hκ
  have hκ0 : 0 < κ := by linarith
  let L : ℝ → ℝ := fun t => f₀ b₀ + κ + κ * (t - a₁)
  have hL : ∀ t, ContDiffAt ℝ ∞ L t ∧ 0 < deriv L t := fun t => by
    refine ⟨(contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt,
      ?_⟩
    rw [show deriv L t = κ from
      ((((hasDerivAt_id t).sub_const a₁).const_mul κ).const_add (f₀ b₀ + κ)).deriv.trans
        (mul_one κ)]
    exact hκ0
  have hm₀ : MonotoneOn f₀ (Icc 0 b₀) := (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (h₀ t ht).1.continuousAt.continuousWithinAt)
    fun t ht => (h₀ t (interior_subset ht)).2).monotoneOn
  have hm₁ : MonotoneOn f₁ (Icc a₁ 1) := (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (h₁ t ht).1.continuousAt.continuousWithinAt)
    fun t ht => (h₁ t (interior_subset ht)).2).monotoneOn
  obtain ⟨φ, hφ, hφl, hφr⟩ := exists_rising_switch (p := 0) (q := 1) hab₀ h₀ (fun t _ => hL t)
    fun t ht => (hm₀ ⟨ha₀.trans ht.1, ht.2⟩ ⟨ha₀.trans hab₀.le, le_rfl⟩ ht.2).trans <| by
      simp only [L]
      nlinarith [ht.1, hab₁, hb₁, ha₀]
  obtain ⟨ψ, hψ, hψl, hψr⟩ := exists_rising_switch (p := 0) (q := 1) hab₁
    (fun t ht => hφ t ⟨ht.1, ht.2.trans hb₁⟩) h₁ fun t ht => by
      rw [hφr t (hb.le.trans ht.1)]
      refine le_trans ?_ (hm₁ ⟨le_rfl, hab₁.le.trans hb₁⟩ ⟨ht.1, ht.2.trans hb₁⟩ ht.1)
      simp only [L]
      nlinarith [ht.1, ht.2, hb₁, hb, ha₀, hab₀]
  exact ⟨ψ, hψ, fun t ht => (hψl t (ht.trans (hab₀.le.trans hb.le))).trans (hφl t ht), hψr⟩

variable {g : ℕ} {m : ℝ}

/-- A falling start is continued to a level of slope `m` at the end. -/
private theorem exists_falling_top (hm : 0 < m) {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀)
    (hb₀ : b₀ < 1) {f₀ : ℝ → ℝ} (h₀ : ∀ t ∈ Icc 0 b₀, ContDiffAt ℝ ∞ f₀ t ∧ 0 < deriv f₀ t)
    (hneg : f₀ b₀ < 0) :
    ∃ c : ℝ → ℝ, (∀ h ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ c h) ∧
      (∀ h ∈ Icc (0 : ℝ) 1, deriv c h < 0) ∧ (∀ h ≤ a₀, c h = -f₀ h) ∧ c 1 = 0 ∧
      ∀ᶠ h in 𝓝[≤] (1 : ℝ), √(edge - c h) = √edge - m * ((1 - h) / (2 * h - 1)) := by
  let s : ℝ → ℝ := fun t => (1 - t) / (2 * t - 1)
  let f₁ : ℝ → ℝ := fun t => (√edge - m * s t) ^ 2 - edge
  have hse : √edge ^ 2 = edge := Real.sq_sqrt edge_pos.le
  have hone : f₁ 1 = 0 := by simp [f₁, s, hse]
  have hs : ∀ t : ℝ, 1 / 2 < t → ContDiffAt ℝ ∞ s t := fun t ht => by
    have hne : 2 * t - 1 ≠ 0 := by linarith
    simp only [s]
    fun_prop (disch := exact hne)
  have hsmooth : ∀ t : ℝ, 1 / 2 < t → ContDiffAt ℝ ∞ f₁ t := fun t ht =>
    ((contDiffAt_const.sub (contDiffAt_const.mul (hs t ht))).pow 2).sub contDiffAt_const
  have hrise : ∀ t : ℝ, 1 / 2 < t → 0 < √edge - m * s t → 0 < deriv f₁ t := fun t ht hpos => by
    have hne : 2 * t - 1 ≠ 0 := by linarith
    have hs : HasDerivAt s (-(1 / (2 * t - 1) ^ 2)) t := by
      refine (((hasDerivAt_id t).const_sub 1).div
        (((hasDerivAt_id t).const_mul 2).sub_const 1) hne).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    rw [show deriv f₁ t = 2 * (√edge - m * s t) * (m * (1 / (2 * t - 1) ^ 2)) from
      ((((hs.const_mul m).const_sub (√edge)).pow 2).sub_const edge).deriv.trans (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring)]
    have : 0 < (2 * t - 1) ^ 2 := pow_pos (by linarith) 2
    positivity
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), max b₀ (1 / 2) < t ∧ 0 < √edge - m * s t ∧ f₀ b₀ < f₁ t := by
    refine (eventually_gt_nhds (max_lt hb₀ (by norm_num))).and (Filter.Eventually.and ?_ ?_)
    · refine continuousAt_const.eventually_lt (g := fun t => √edge - m * s t)
        (continuousAt_const.sub (continuousAt_const.mul (hs 1 (by norm_num)).continuousAt)) ?_
      simpa [s] using Real.sqrt_pos.2 edge_pos
    · exact continuousAt_const.eventually_lt (hsmooth 1 (by norm_num)).continuousAt (by rwa [hone])
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  have hI : ∀ t ∈ Icc ((l + 1) / 2) 1,
      max b₀ (1 / 2) < t ∧ 0 < √edge - m * s t ∧ f₀ b₀ < f₁ t :=
    fun t ht => hsub ⟨by linarith [ht.1], ht.2.trans_lt hu⟩
  obtain ⟨ha, -, hgap⟩ := hI _ ⟨le_rfl, by linarith⟩
  obtain ⟨φ, hφ, hφl, hφr⟩ := exists_rising_germs (b₁ := (l + 3) / 4) ha₀ hab₀
    ((le_max_left _ _).trans_lt ha) (by linarith) (by linarith) h₀
    (fun t ht => ⟨hsmooth t ((le_max_right _ _).trans_lt (hI t ht).1),
      hrise t ((le_max_right _ _).trans_lt (hI t ht).1) (hI t ht).2.1⟩) hgap
  refine ⟨fun t => -φ t, fun t ht => (hφ t ht).1.neg, fun t ht => ?_,
    fun t ht => congrArg Neg.neg (hφl t ht), ?_, ?_⟩
  · rw [show deriv (fun t => -φ t) t = -deriv φ t from deriv.neg]
    linarith [(hφ t ht).2]
  · show -φ 1 = 0
    rw [hφr 1 (by linarith), hone, neg_zero]
  · have hb₁ : (l + 3) / 4 < (1 : ℝ) := by linarith
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hb₁), self_mem_nhdsWithin] with t ht ht1
    have hpos := (hI t ⟨by linarith [mem_Ioi.1 ht], ht1⟩).2.1
    rw [hφr t (le_of_lt ht), show edge - -f₁ t = (√edge - m * s t) ^ 2 by simp only [f₁]; ring,
      Real.sqrt_sq hpos.le]

variable (g) in
/-- **There are levels along a band with every positive slope at the end.** -/
theorem exists_isBandLevel (hm : 0 < m) : ∃ c, IsBandLevel g m c := by
  let f₀ : ℝ → ℝ := fun t => -collarLevel g (-(t / (1 - 2 * t)))
  have h₀ : ∀ t ∈ Icc (0 : ℝ) (1 / 4), ContDiffAt ℝ ∞ f₀ t ∧ 0 < deriv f₀ t := fun t ht => by
    have hne : 1 - 2 * t ≠ 0 := by linarith [ht.2]
    refine ⟨((Canon.DoubleModel.contDiff_collarLevel g).contDiffAt.comp t
      (contDiffAt_id.div
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hne).neg).neg, ?_⟩
    have hu : HasDerivAt (fun t : ℝ => -(t / (1 - 2 * t))) (-(1 / (1 - 2 * t) ^ 2)) t := by
      refine (((hasDerivAt_id t).div
        (((hasDerivAt_id t).const_mul 2).const_sub 1) hne).neg).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    rw [show deriv f₀ t = deriv (collarLevel g) (-(t / (1 - 2 * t))) * (1 / (1 - 2 * t) ^ 2) from
      ((((Canon.DoubleModel.contDiff_collarLevel g).differentiable (by simp) _).hasDerivAt.comp t
        hu).neg).deriv.trans (by ring)]
    exact mul_pos (Canon.DoubleModel.deriv_collarLevel_pos g _)
      (one_div_pos.2 (pow_pos (by linarith [ht.2]) 2))
  obtain ⟨c, hd, hd', hl, h1, htop⟩ := exists_falling_top hm (a₀ := 1 / 8) (b₀ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) h₀
    (neg_neg_of_pos (Canon.DoubleModel.collarLevel_mem g _).1)
  refine ⟨c, hd, hd', ?_, h1, ?_, htop⟩
  · rw [hl 0 (by norm_num)]
    simp [f₀, Canon.DoubleModel.collarLevel_zero]
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with t ht
    rw [hl t (le_of_lt ht)]
    exact neg_neg _

/-- **The slope at the end is changed near the end only.** -/
theorem IsBandLevel.exists_slope {c : ℝ → ℝ} (hc : IsBandLevel g m c) {δ m' : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hm' : 0 < m') :
    ∃ c', IsBandLevel g m' c' ∧ EqOn c' c (Icc 0 (1 - δ)) := by
  have h₀ : ∀ t ∈ Icc 0 (1 - δ / 2), ContDiffAt ℝ ∞ (fun t => -c t) t ∧
      0 < deriv (fun t => -c t) t := fun t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    refine ⟨(hc.contDiffAt t ht').neg, ?_⟩
    rw [show deriv (fun t => -c t) t = -deriv c t from deriv.neg]
    linarith [hc.deriv_neg t ht']
  have hneg : -c (1 - δ / 2) < 0 := by
    have := hc.strictAntiOn (a := 1 - δ / 2) ⟨by linarith, by linarith⟩
      (right_mem_Icc.2 zero_le_one) (by linarith)
    rw [hc.one] at this
    linarith
  obtain ⟨c', hd, hd', hl, h1, htop⟩ := exists_falling_top hm' (a₀ := 1 - δ) (by linarith)
    (by linarith) (by linarith) h₀ hneg
  refine ⟨c', ⟨hd, hd', ?_, h1, ?_, htop⟩, fun t ht => (hl t ht.2).trans (neg_neg _)⟩
  · rw [hl 0 (by linarith), neg_neg, hc.zero]
  · filter_upwards [hc.bottom,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 - δ by linarith))] with t ht ht'
    rw [hl t (le_of_lt ht'), neg_neg, ht]

end FieldTheoryResults.Orbifold

end
