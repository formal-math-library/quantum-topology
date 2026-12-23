/-
The points of a period at which a periodic function takes a regular value.
-/
import Canon.Lemmas.Analysis.NondegenerateCritical

/-!
# Regular values of periodic functions

A value `τ` of a differentiable function `h : ℝ → ℝ` is regular when the derivative of `h` does
not vanish at the points where `h` takes the value `τ`.  A periodic function takes a regular
value at finitely many points of a period, as often with negative as with positive derivative,
hence at an even number of points.  Between a downward crossing of the value and the next
crossing it has a local minimum, so that a periodic function with only non-degenerate critical
points takes a regular value, in a period, at most as often as it has critical points.

## Main results

* `NondegenerateCritical.finite_level`: finitely many points of a compact interval at a regular
  value.
* `NondegenerateCritical.encard_level_eq_two_mul`: in a period, twice as many points at a
  regular value as downward crossings.
* `NondegenerateCritical.encard_down_le_encard_isLocalMin`: in a period, at most as many
  downward crossings of zero as local minima.
* `NondegenerateCritical.encard_level_le_encard_critical`: in a period, at most as many points at
  a regular value as critical points.
-/

open Set Filter Topology

namespace NondegenerateCritical

variable {g h : ℝ → ℝ} {T τ : ℝ}

/-- A differentiable function takes a regular value at finitely many points of a compact
interval. -/
theorem finite_level (hh : Differentiable ℝ h) (hτ : ∀ t, h t = τ → deriv h t ≠ 0) (a b : ℝ) :
    {t ∈ Icc a b | h t = τ}.Finite := by
  have hclosed : IsClosed {t ∈ Icc a b | h t = τ} :=
    isClosed_Icc.inter (isClosed_eq hh.continuous continuous_const)
  have hcompact : IsCompact {t ∈ Icc a b | h t = τ} :=
    isCompact_Icc.of_isClosed_subset hclosed fun t ht => ht.1
  refine hcompact.finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  have hev : ∀ᶠ s in 𝓝[≠] t, h s ≠ τ := (hh t).hasDerivAt.eventually_ne (c := τ) (hτ t ht.2)
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [hev] with s hs hmem
  exact hs hmem.2

/-- In a period, a periodic differentiable function takes a regular value at twice as many
points as it crosses the value downwards: it crosses it upwards equally often. -/
theorem encard_level_eq_two_mul (hh : Differentiable ℝ h) (hτ : ∀ t, h t = τ → deriv h t ≠ 0)
    (hp : Function.Periodic h T) (hT : 0 < T) (a : ℝ) :
    {t | t ∈ Ico a (a + T) ∧ h t = τ}.encard =
      2 * {t | t ∈ Ico a (a + T) ∧ h t = τ ∧ deriv h t < 0}.encard := by
  have hg : Differentiable ℝ fun t => h t - τ := hh.sub_const τ
  have hdg : ∀ t, deriv (fun t => h t - τ) t = deriv h t := fun t => deriv_sub_const τ
  have hz : ∀ t, h t - τ = 0 ↔ h t = τ := fun t => sub_eq_zero
  have key := encard_down_eq_encard_up hg
    (fun t ht => by rw [hdg]; exact hτ t ((hz t).1 ht)) (fun t => by simp only [hp t]) hT a
  simp only [hz, hdg] at key
  have hunion : {t | t ∈ Ico a (a + T) ∧ h t = τ} =
      {t | t ∈ Ico a (a + T) ∧ h t = τ ∧ deriv h t < 0} ∪
        {t | t ∈ Ico a (a + T) ∧ h t = τ ∧ 0 < deriv h t} := by
    ext t
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne (hτ t h2) with h3 | h3
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint {t | t ∈ Ico a (a + T) ∧ h t = τ ∧ deriv h t < 0}
      {t | t ∈ Ico a (a + T) ∧ h t = τ ∧ 0 < deriv h t} := by
    rw [Set.disjoint_left]
    rintro t ⟨-, -, h1⟩ ⟨-, -, h2⟩
    linarith
  rw [hunion, Set.encard_union_eq hdisj, ← key, two_mul]

/-- A local minimum of a periodic function stays one after a shift of the parameter by a
multiple of the period. -/
theorem isLocalMin_sub_zsmul (hp : Function.Periodic g T) {t : ℝ} (ht : IsLocalMin g t)
    (k : ℤ) : IsLocalMin g (t - k • T) := by
  have hpk : Function.Periodic g (k • T) := hp.zsmul k
  have h1 : Tendsto (fun s : ℝ => s + k • T) (𝓝 (t - k • T)) (𝓝 t) := by
    have h2 := (continuous_add_const (k • T)).tendsto (t - k • T)
    rwa [sub_add_cancel] at h2
  have h3 := h1.eventually ht
  filter_upwards [h3] with s hs
  have h4 : g t ≤ g (s + k • T) := hs
  rw [hpk s] at h4
  rw [hpk.sub_eq t]
  exact h4

/-- Between a downward crossing of zero and the next crossing a differentiable function has a
local minimum. -/
theorem exists_isLocalMin_of_isNextCrossing (hg : Differentiable ℝ g) {c d : ℝ}
    (hcd : IsNextCrossing g c d) : ∃ m ∈ Ioo c d, IsLocalMin g m := by
  obtain ⟨hlt, hc, hd, hc', -, -⟩ := hcd
  obtain ⟨s₀, hs₀neg, hs₀⟩ :=
    ((eventually_neg_of_deriv_neg (hg c) hc hc').and (Ioo_mem_nhdsGT hlt)).exists
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le)
    (hg.continuous.continuousOn (s := Icc c d))
  have hle : g m ≤ g s₀ := hmin ⟨hs₀.1.le, hs₀.2.le⟩
  have hmc : m ≠ c := fun e => by
    rw [e, hc] at hle
    linarith
  have hmd : m ≠ d := fun e => by
    rw [e, hd] at hle
    linarith
  have hm' : m ∈ Ioo c d := ⟨lt_of_le_of_ne hm.1 (Ne.symm hmc), lt_of_le_of_ne hm.2 hmd⟩
  exact ⟨m, hm', hmin.isLocalMin (Icc_mem_nhds hm'.1 hm'.2)⟩

/-- In a period, a periodic differentiable function whose zeros are simple has at least as many
local minima as downward crossings of zero: each downward crossing is followed by a local
minimum before the next crossing. -/
theorem encard_down_le_encard_isLocalMin (hg : Differentiable ℝ g)
    (hM : ∀ t, g t = 0 → deriv g t ≠ 0) (hp : Function.Periodic g T) (hT : 0 < T) (a : ℝ) :
    {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ deriv g t < 0}.encard ≤
      {t | t ∈ Ico a (a + T) ∧ IsLocalMin g t}.encard := by
  classical
  have hex : ∀ c, g c = 0 ∧ deriv g c < 0 →
      ∃ p : ℝ × ℝ, IsNextCrossing g c p.2 ∧ p.1 ∈ Ioo c p.2 ∧ IsLocalMin g p.1 := by
    rintro c ⟨h0, h1⟩
    obtain ⟨d, hd⟩ := exists_isNextCrossing hg hM hp hT h0 h1
    obtain ⟨m, hm, hmin⟩ := exists_isLocalMin_of_isNextCrossing hg hd
    exact ⟨(m, d), hd, hm, hmin⟩
  choose! P hP using hex
  have key : ∀ c c', c ∈ {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ deriv g t < 0} →
      c' ∈ {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ deriv g t < 0} → c < c' →
      toIcoMod hT a (P c).1 ≠ toIcoMod hT a (P c').1 := by
    rintro c c' ⟨hc, h0, h1⟩ ⟨hc', h0', h1'⟩ hlt heq
    obtain ⟨hN, hm, -⟩ := hP c ⟨h0, h1⟩
    obtain ⟨hN', hm', -⟩ := hP c' ⟨h0', h1'⟩
    have hd : (P c).2 ≤ c' := by
      by_contra hcon
      rw [not_le] at hcon
      exact hN.2.2.2.2.2 c' ⟨hlt, hcon⟩ h0'
    have hd' : (P c').2 ≤ c + T := by
      by_contra hcon
      rw [not_le] at hcon
      have hcT : c' < c + T := by linarith [hc'.2, hc.1]
      exact hN'.2.2.2.2.2 (c + T) ⟨hcT, hcon⟩ (by rw [hp c, h0])
    have h1m : (P c).1 < (P c').1 := by linarith [hm.2, hm'.1]
    have h2m : (P c').1 < (P c).1 + T := by linarith [hm'.2, hm.1]
    rw [toIcoMod_eq_toIcoMod] at heq
    obtain ⟨k, hk⟩ := heq
    rw [zsmul_eq_mul] at hk
    have hk0 : (0 : ℝ) < k := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Int.cast_pos.1 hk0 : 0 < k)
    nlinarith
  refine Set.encard_le_encard_of_injOn (f := fun c => toIcoMod hT a (P c).1) ?_ ?_
  · rintro c ⟨-, h0, h1⟩
    refine ⟨toIcoMod_mem_Ico hT a _, ?_⟩
    change IsLocalMin g (toIcoMod hT a (P c).1)
    rw [← self_sub_toIcoDiv_zsmul]
    exact isLocalMin_sub_zsmul hp (hP c ⟨h0, h1⟩).2.2 _
  · intro c hc c' hc' heq
    rcases lt_trichotomy c c' with hlt | rfl | hgt
    · exact absurd heq (key c c' hc hc' hlt)
    · rfl
    · exact absurd heq.symm (key c' c hc' hc hgt)

/-- In a period, a periodic `C²` function with only non-degenerate critical points takes a
regular value at most as often as it has critical points. -/
theorem encard_level_le_encard_critical (hh : ContDiff ℝ 2 h)
    (hM : ∀ t, deriv h t = 0 → deriv (deriv h) t ≠ 0) (hp : Function.Periodic h T) (hT : 0 < T)
    (hτ : ∀ t, h t = τ → deriv h t ≠ 0) (a : ℝ) :
    {t | t ∈ Ico a (a + T) ∧ h t = τ}.encard ≤
      {t | t ∈ Ico a (a + T) ∧ deriv h t = 0}.encard := by
  have hd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hg : Differentiable ℝ fun t => h t - τ := hd.sub_const τ
  have hdg : ∀ t, deriv (fun t => h t - τ) t = deriv h t := fun t => deriv_sub_const τ
  have hz : ∀ t, h t - τ = 0 ↔ h t = τ := fun t => sub_eq_zero
  have key := encard_down_le_encard_isLocalMin hg
    (fun t ht => by rw [hdg]; exact hτ t ((hz t).1 ht)) (fun t => by simp only [hp t]) hT a
  simp only [hz, hdg] at key
  have hmin : {t | t ∈ Ico a (a + T) ∧ IsLocalMin (fun t => h t - τ) t} =
      {t | t ∈ Ico a (a + T) ∧ IsLocalMin h t} := by
    ext t
    simp only [mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun ht => ?_, fun ht => ?_⟩
    · exact ht.mono fun s hs => by linarith
    · exact ht.mono fun s hs => by linarith
  rw [hmin] at key
  rw [encard_level_eq_two_mul hd hτ hp hT a, encard_critical_eq_two_mul hh hM hp hT a,
    encard_isLocalMax_eq_encard_isLocalMin hh hM hp hT a]
  gcongr

end NondegenerateCritical
