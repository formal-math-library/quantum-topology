/-
Periodic functions with finitely many local maxima: making the critical points non-degenerate
without creating a local maximum.
-/
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Analysis.PeakBump

/-!
# Periodic functions with finitely many local maxima

A continuous `2π`-periodic function with finitely many local maxima in a period falls strictly
from each local maximum to a bottom and rises strictly from the bottom to the next local maximum.
For a smooth such function `h` this file builds a smooth periodic `φ` with the same profile and
non-degenerate critical points, so that for every `c > 0` the function `h + c φ` has only
non-degenerate critical points and the same local maxima as `h`.

## Main definitions

* `FiniteLocalMaxima.Rises`, `FiniteLocalMaxima.Falls`, `FiniteLocalMaxima.Bottom`: the function
  passes the point strictly upwards, strictly downwards, or has a strict local minimum there.
* `FiniteLocalMaxima.Adapted h T`: the function `T` does not move against `h`.

## Main statements

* `FiniteLocalMaxima.exists_valley`: between two consecutive local maxima a continuous function
  falls strictly to a bottom and then rises strictly.
* `FiniteLocalMaxima.exists_perturbation`: the perturbation `φ` described above.
-/

open Set Filter Topology
open scoped ContDiff

namespace FiniteLocalMaxima

variable {h : ℝ → ℝ} {t : ℝ}

/-! ### The ways of passing a point -/

/-- The function `h` rises through `t`: its values just before `t` are below `h t` and its
values just after `t` are above. -/
def Rises (h : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝[<] t, h s < h t) ∧ ∀ᶠ s in 𝓝[>] t, h t < h s

/-- The function `h` falls through `t`: its values just before `t` are above `h t` and its
values just after `t` are below. -/
def Falls (h : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝[<] t, h t < h s) ∧ ∀ᶠ s in 𝓝[>] t, h s < h t

/-- The function `h` has a bottom at `t`: its values just before and just after `t` are above
`h t`. -/
def Bottom (h : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝[<] t, h t < h s) ∧ ∀ᶠ s in 𝓝[>] t, h t < h s

/-- A function that rises through `t` does not fall through `t`. -/
theorem Rises.not_falls (hr : Rises h t) : ¬ Falls h t := fun hf =>
  let ⟨_, h1, h2⟩ := (hr.1.and hf.1).exists
  lt_asymm h1 h2

/-- A function that rises through `t` does not have a bottom at `t`. -/
theorem Rises.not_bottom (hr : Rises h t) : ¬ Bottom h t := fun hb =>
  let ⟨_, h1, h2⟩ := (hr.1.and hb.1).exists
  lt_asymm h1 h2

/-- A function that rises through `t` does not have a local maximum at `t`. -/
theorem Rises.not_isLocalMax (hr : Rises h t) : ¬ IsLocalMax h t := fun hm =>
  let ⟨_, h1, h2⟩ := (hr.2.and (hm.filter_mono nhdsWithin_le_nhds)).exists
  not_le.2 h1 h2

/-- A function that falls through `t` does not have a bottom at `t`. -/
theorem Falls.not_bottom (hf : Falls h t) : ¬ Bottom h t := fun hb =>
  let ⟨_, h1, h2⟩ := (hf.2.and hb.2).exists
  lt_asymm h1 h2

/-- A function that falls through `t` does not have a local maximum at `t`. -/
theorem Falls.not_isLocalMax (hf : Falls h t) : ¬ IsLocalMax h t := fun hm =>
  let ⟨_, h1, h2⟩ := (hf.1.and (hm.filter_mono nhdsWithin_le_nhds)).exists
  not_le.2 h1 h2

/-- A function that has a bottom at `t` does not have a local maximum at `t`. -/
theorem Bottom.not_isLocalMax (hb : Bottom h t) : ¬ IsLocalMax h t := fun hm =>
  let ⟨_, h1, h2⟩ := (hb.2.and (hm.filter_mono nhdsWithin_le_nhds)).exists
  not_le.2 h1 h2

/-- A bottom is a local minimum. -/
theorem Bottom.isLocalMin (hb : Bottom h t) : IsLocalMin h t := by
  have h1 : ∀ᶠ s in 𝓝[≠] t, h t ≤ h s := by
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨hb.1.mono fun _ => le_of_lt, hb.2.mono fun _ => le_of_lt⟩
  have h2 : ∀ᶠ s in 𝓝 t, s ≠ t → h t ≤ h s := eventually_nhdsWithin_iff.1 h1
  filter_upwards [h2] with s hs
  by_cases hst : s = t
  · rw [hst]
  · exact hs hst

/-- A function that increases strictly on an interval rises through its interior points. -/
theorem rises_of_strictMonoOn {l r : ℝ} (hm : StrictMonoOn h (Icc l r)) (ht : t ∈ Ioo l r) :
    Rises h t := by
  constructor
  · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact hm ⟨hs.1.le, hs.2.le.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hs.2
  · filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
    exact hm ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le.trans hs.1.le, hs.2.le⟩ hs.1

/-- A function that decreases strictly on an interval falls through its interior points. -/
theorem falls_of_strictAntiOn {l r : ℝ} (hm : StrictAntiOn h (Icc l r)) (ht : t ∈ Ioo l r) :
    Falls h t := by
  constructor
  · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact hm ⟨hs.1.le, hs.2.le.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hs.2
  · filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
    exact hm ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le.trans hs.1.le, hs.2.le⟩ hs.1

/-- A function that decreases strictly up to `t` and increases strictly from `t` on has a bottom
at `t`. -/
theorem bottom_of_strictAntiOn_of_strictMonoOn {l r : ℝ} (ha : StrictAntiOn h (Icc l t))
    (hm : StrictMonoOn h (Icc t r)) (hl : l < t) (hr : t < r) : Bottom h t := by
  constructor
  · filter_upwards [Ioo_mem_nhdsLT hl] with s hs
    exact ha ⟨hs.1.le, hs.2.le⟩ ⟨hl.le, le_rfl⟩ hs.2
  · filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact hm ⟨le_rfl, hr.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1

/-- A function with positive derivative at `t` rises through `t`. -/
theorem rises_of_deriv_pos (hd : DifferentiableAt ℝ h t) (hpos : 0 < deriv h t) : Rises h t := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
  have hev : ∀ᶠ s in 𝓝[≠] t, 0 < slope h t s := hs.eventually (lt_mem_nhds hpos)
  constructor
  · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_lt hs),
      self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field] at hs
    by_contra hge
    exact absurd hs (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith)
      (sub_neg.2 hst).le))
  · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_gt hs),
      self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field] at hs
    by_contra hge
    exact absurd hs (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_pos.2 hst).le))

/-- A function with negative derivative at `t` falls through `t`. -/
theorem falls_of_deriv_neg (hd : DifferentiableAt ℝ h t) (hneg : deriv h t < 0) : Falls h t := by
  have h1 : Rises (fun s => -h s) t :=
    rises_of_deriv_pos hd.fun_neg (by rw [deriv.fun_neg]; linarith)
  exact ⟨h1.1.mono fun s hs => neg_lt_neg_iff.1 hs, h1.2.mono fun s hs => neg_lt_neg_iff.1 hs⟩

/-! ### Periodicity -/

/-- The map `s ↦ s - c` tends to `𝓝[<] (t - c)` along `𝓝[<] t`. -/
theorem tendsto_sub_nhdsLT (t c : ℝ) : Tendsto (fun s => s - c) (𝓝[<] t) (𝓝[<] (t - c)) :=
  (continuous_id.sub continuous_const).continuousWithinAt.tendsto_nhdsWithin
    fun s (hs : s < t) => sub_lt_sub_right hs c

/-- The map `s ↦ s - c` tends to `𝓝[>] (t - c)` along `𝓝[>] t`. -/
theorem tendsto_sub_nhdsGT (t c : ℝ) : Tendsto (fun s => s - c) (𝓝[>] t) (𝓝[>] (t - c)) :=
  (continuous_id.sub continuous_const).continuousWithinAt.tendsto_nhdsWithin
    fun s (hs : t < s) => sub_lt_sub_right hs c

section Periodic

variable (hp : Function.Periodic h (2 * Real.pi))
include hp

/-- A periodic function rises through `t` if it rises through a translate of `t`. -/
theorem Rises.of_sub_int_mul (k : ℤ) (hr : Rises h (t - k * (2 * Real.pi))) : Rises h t :=
  ⟨((tendsto_sub_nhdsLT t _).eventually hr.1).mono fun s hs => by
      simpa only [hp.sub_int_mul_eq] using hs,
    ((tendsto_sub_nhdsGT t _).eventually hr.2).mono fun s hs => by
      simpa only [hp.sub_int_mul_eq] using hs⟩

/-- A periodic function falls through `t` if it falls through a translate of `t`. -/
theorem Falls.of_sub_int_mul (k : ℤ) (hr : Falls h (t - k * (2 * Real.pi))) : Falls h t :=
  ⟨((tendsto_sub_nhdsLT t _).eventually hr.1).mono fun s hs => by
      simpa only [hp.sub_int_mul_eq] using hs,
    ((tendsto_sub_nhdsGT t _).eventually hr.2).mono fun s hs => by
      simpa only [hp.sub_int_mul_eq] using hs⟩

/-- A periodic function has a bottom at `t` if it has one at a translate of `t`. -/
theorem Bottom.of_sub_int_mul (k : ℤ) (hr : Bottom h (t - k * (2 * Real.pi))) : Bottom h t :=
  ⟨((tendsto_sub_nhdsLT t _).eventually hr.1).mono fun s hs => by
      simpa only [hp.sub_int_mul_eq] using hs,
    ((tendsto_sub_nhdsGT t _).eventually hr.2).mono fun s hs => by
      simpa only [hp.sub_int_mul_eq] using hs⟩

/-- A periodic function has a local maximum at `t` if and only if it has one at a translate
of `t`. -/
theorem isLocalMax_sub_int_mul_iff (k : ℤ) :
    IsLocalMax h (t - k * (2 * Real.pi)) ↔ IsLocalMax h t := by
  have key : ∀ (j : ℤ) (u : ℝ), IsLocalMax h (u - j * (2 * Real.pi)) → IsLocalMax h u := by
    intro j u hu
    have h1 := hu.comp_continuous (g := fun s : ℝ => s - j * (2 * Real.pi))
      (continuous_id.sub continuous_const).continuousAt
    have h2 : (h ∘ fun s : ℝ => s - j * (2 * Real.pi)) = h := funext fun s => hp.sub_int_mul_eq j
    rwa [h2] at h1
  refine ⟨key k t, fun ht => key (-k) _ ?_⟩
  have e : t - k * (2 * Real.pi) - ((-k : ℤ) : ℝ) * (2 * Real.pi) = t := by
    push_cast
    ring
  rwa [e]

end Periodic

/-! ### The valleys between consecutive local maxima -/

/-- A periodic function with finitely many local maxima in `[0, 2π)` has finitely many in every
interval of length `2π`. -/
theorem finite_Icc (hp : Function.Periodic h (2 * Real.pi))
    (hfin : {t ∈ Ico (0 : ℝ) (2 * Real.pi) | IsLocalMax h t}.Finite) (x : ℝ) :
    {t ∈ Icc x (x + 2 * Real.pi) | IsLocalMax h t}.Finite := by
  refine ((hfin.image (toIcoMod Real.two_pi_pos x)).insert (x + 2 * Real.pi)).subset ?_
  rintro t ⟨⟨h1, h2⟩, ht⟩
  rcases h2.eq_or_lt with rfl | h2
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ ⟨toIcoMod Real.two_pi_pos 0 t, ⟨?_, ?_⟩, ?_⟩
    · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t
    · obtain ⟨k, hk⟩ := PeakBump.exists_toIcoMod_eq 0 t
      rw [hk]
      exact (isLocalMax_sub_int_mul_iff hp k).2 ht
    · rw [toIcoMod_toIcoMod]
      exact (toIcoMod_eq_self Real.two_pi_pos).2 ⟨h1, h2⟩

/-- After a local maximum of a periodic function with finitely many local maxima in a period
comes a next one, at most a period later. -/
theorem exists_next (hp : Function.Periodic h (2 * Real.pi))
    (hfin : {t ∈ Ico (0 : ℝ) (2 * Real.pi) | IsLocalMax h t}.Finite) {a : ℝ}
    (ha : IsLocalMax h a) :
    ∃ b, a < b ∧ b ≤ a + 2 * Real.pi ∧ IsLocalMax h b ∧ ∀ s ∈ Ioo a b, ¬ IsLocalMax h s := by
  have hf : {t | t ∈ Ioc a (a + 2 * Real.pi) ∧ IsLocalMax h t}.Finite :=
    (finite_Icc hp hfin a).subset fun t ht => ⟨Ioc_subset_Icc_self ht.1, ht.2⟩
  have hne : {t | t ∈ Ioc a (a + 2 * Real.pi) ∧ IsLocalMax h t}.Nonempty :=
    ⟨a + 2 * Real.pi, ⟨by linarith [Real.two_pi_pos], le_rfl⟩,
      (isLocalMax_sub_int_mul_iff hp 1).1 (by simpa using ha)⟩
  obtain ⟨b, ⟨hb1, hb2⟩, hmin⟩ := Set.exists_min_image _ id hf hne
  refine ⟨b, hb1.1, hb1.2, hb2, fun s hs hmax => ?_⟩
  have hbs : b ≤ s := hmin s ⟨⟨hs.1, hs.2.le.trans hb1.2⟩, hmax⟩
  exact absurd hs.2 (not_lt.2 hbs)

/-- Before every point a continuous periodic function with finitely many local maxima in a
period has a last local maximum, less than a period earlier. -/
theorem exists_prev (hc : Continuous h) (hp : Function.Periodic h (2 * Real.pi))
    (hfin : {t ∈ Ico (0 : ℝ) (2 * Real.pi) | IsLocalMax h t}.Finite) (t : ℝ) :
    ∃ a, a < t ∧ t ≤ a + 2 * Real.pi ∧ IsLocalMax h a ∧ ∀ s ∈ Ioo a t, ¬ IsLocalMax h s := by
  have hf : {s | s ∈ Ico (t - 2 * Real.pi) t ∧ IsLocalMax h s}.Finite :=
    (finite_Icc hp hfin (t - 2 * Real.pi)).subset fun s hs =>
      ⟨⟨hs.1.1, by linarith [hs.1.2]⟩, hs.2⟩
  have hne : {s | s ∈ Ico (t - 2 * Real.pi) t ∧ IsLocalMax h s}.Nonempty := by
    obtain ⟨s, hs, hmax⟩ := NondegenerateCritical.exists_forall_le_of_periodic hc
      Real.two_pi_pos hp (t - 2 * Real.pi)
    exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, Filter.Eventually.of_forall hmax⟩
  obtain ⟨a, ⟨ha1, ha2⟩, hmaxa⟩ := Set.exists_max_image _ id hf hne
  refine ⟨a, ha1.2, by linarith [ha1.1], ha2, fun s hs hmax => ?_⟩
  have hsa : s ≤ a := hmaxa s ⟨⟨by linarith [ha1.1, hs.1], hs.2⟩, hmax⟩
  exact absurd hs.1 (not_lt.2 hsa)

/-- A continuous function with no local maximum strictly inside `(a, b)` has no hump there: no
`x < z < w` in `[a, b]` with `h x ≤ h z` and `h w ≤ h z`. -/
theorem no_hump (hc : Continuous h) {a b : ℝ} (hno : ∀ s ∈ Ioo a b, ¬ IsLocalMax h s)
    {x z w : ℝ} (hx : a ≤ x) (hxz : x < z) (hzw : z < w) (hw : w ≤ b) (h1 : h x ≤ h z)
    (h2 : h w ≤ h z) : False := by
  obtain ⟨c, hcJ, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hxz.trans hzw).le)
    (hc.continuousOn (s := Icc x w))
  by_cases hcz : h c ≤ h z
  · have hz : IsMaxOn h (Icc x w) z := fun t ht => (isMaxOn_iff.1 hcmax t ht).trans hcz
    exact hno z ⟨by linarith, by linarith⟩ (hz.isLocalMax (Icc_mem_nhds hxz hzw))
  · rw [not_le] at hcz
    have hcx : x < c := lt_of_le_of_ne hcJ.1 (fun e => by rw [← e] at hcz; linarith)
    have hcw : c < w := lt_of_le_of_ne hcJ.2 (fun e => by rw [e] at hcz; linarith)
    exact hno c ⟨by linarith, by linarith⟩ (hcmax.isLocalMax (Icc_mem_nhds hcx hcw))

/-- **The valley between consecutive local maxima.**  A continuous function with local maxima
at `a < b` and none strictly between falls strictly from `a` to a bottom `m` and rises strictly
from `m` to `b`. -/
theorem exists_valley (hc : Continuous h) {a b : ℝ} (hab : a < b) (ha : IsLocalMax h a)
    (hb : IsLocalMax h b) (hno : ∀ s ∈ Ioo a b, ¬ IsLocalMax h s) :
    ∃ m ∈ Ioo a b, StrictAntiOn h (Icc a m) ∧ StrictMonoOn h (Icc m b) := by
  obtain ⟨m, hmI, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le)
    (hc.continuousOn (s := Icc a b))
  have hmin' : ∀ t ∈ Icc a b, h m ≤ h t := fun t ht => isMinOn_iff.1 hmin t ht
  have hanti : StrictAntiOn h (Icc a m) := by
    intro x hx y hy hxy
    by_contra hh
    rw [not_lt] at hh
    rcases hy.2.lt_or_eq with hym | heq
    · exact no_hump hc hno hx.1 hxy hym hmI.2 hh
        (hmin' y ⟨by linarith [hx.1], by linarith [hmI.2]⟩)
    · have hxm : x < m := heq ▸ hxy
      have hxm' : h x ≤ h m := heq ▸ hh
      have hzI : (x + m) / 2 ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hmI.2]⟩
      exact no_hump hc hno hx.1 (by linarith : x < (x + m) / 2) (by linarith : (x + m) / 2 < m)
        hmI.2 (hxm'.trans (hmin' _ hzI)) (hmin' _ hzI)
  have hmono : StrictMonoOn h (Icc m b) := by
    intro x hx y hy hxy
    by_contra hh
    rw [not_lt] at hh
    rcases hx.1.lt_or_eq with hmx | heq
    · exact no_hump hc hno hmI.1 hmx hxy hy.2
        (hmin' x ⟨by linarith [hmI.1], by linarith [hy.2]⟩) hh
    · have hmy : m < y := heq ▸ hxy
      have hy' : h y ≤ h m := heq ▸ hh
      have hzI : (m + y) / 2 ∈ Icc a b := ⟨by linarith [hmI.1], by linarith [hy.2]⟩
      exact no_hump hc hno hmI.1 (by linarith : m < (m + y) / 2) (by linarith : (m + y) / 2 < y)
        hy.2 (hmin' _ hzI) (hy'.trans (hmin' _ hzI))
  refine ⟨m, ⟨lt_of_le_of_ne hmI.1 ?_, lt_of_le_of_ne hmI.2 ?_⟩, hanti, hmono⟩
  · intro e
    rw [← e] at hmono
    obtain ⟨s, hs1, hs2⟩ :=
      ((ha.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hab)).exists
    exact absurd (hmono ⟨le_rfl, hab.le⟩ ⟨hs2.1.le, hs2.2.le⟩ hs2.1) (not_lt.2 hs1)
  · intro e
    rw [e] at hanti
    obtain ⟨s, hs1, hs2⟩ :=
      ((hb.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hab)).exists
    exact absurd (hanti ⟨hs2.1.le, hs2.2.le⟩ ⟨hab.le, le_rfl⟩ hs2.2) (not_lt.2 hs1)

/-- After a local maximum `a` of a continuous periodic function with finitely many local maxima
in a period come a bottom `m`, the next local maximum `b` and a point `m'`, such that the
function falls strictly on `[a, m]`, rises strictly on `[m, b]` and falls strictly on
`[b, m']`. -/
theorem exists_data (hc : Continuous h) (hp : Function.Periodic h (2 * Real.pi))
    (hfin : {t ∈ Ico (0 : ℝ) (2 * Real.pi) | IsLocalMax h t}.Finite) {a : ℝ}
    (ha : IsLocalMax h a) :
    ∃ m b m' : ℝ, a < m ∧ m < b ∧ b < m' ∧ b ≤ a + 2 * Real.pi ∧ m' ≤ b + 2 * Real.pi ∧
      IsLocalMax h b ∧ (∀ s ∈ Ioo a b, ¬ IsLocalMax h s) ∧ StrictAntiOn h (Icc a m) ∧
      StrictMonoOn h (Icc m b) ∧ StrictAntiOn h (Icc b m') := by
  obtain ⟨b, hab, hb, hbmax, hno⟩ := exists_next hp hfin ha
  obtain ⟨m, hm, hanti, hmono⟩ := exists_valley hc hab ha hbmax hno
  obtain ⟨b', hbb', hb', hb'max, hno'⟩ := exists_next hp hfin hbmax
  obtain ⟨m', hm', hanti', -⟩ := exists_valley hc hbb' hbmax hb'max hno'
  exact ⟨m, b, m', hm.1, hm.2, hm'.1, hb, by linarith [hm'.2], hbmax, hno, hanti, hmono, hanti'⟩

/-! ### Adapted functions -/

/-- A function `T` is adapted to `h` when it does not move against `h`: its derivative is not
positive where `h` falls and not negative where `h` rises; at the local maxima of `h` its
derivative vanishes and its second derivative is not positive; at the bottoms of `h` its
derivative vanishes and its second derivative is not negative. -/
def Adapted (h T : ℝ → ℝ) : Prop :=
  ∀ t, (Falls h t → deriv T t ≤ 0) ∧ (Rises h t → 0 ≤ deriv T t) ∧
    (IsLocalMax h t → deriv T t = 0 ∧ deriv (deriv T) t ≤ 0) ∧
    (Bottom h t → deriv T t = 0 ∧ 0 ≤ deriv (deriv T) t)

/-- A periodic bump whose peak is a local maximum of the periodic function `h`, and on whose
support `h` rises strictly up to the peak and falls strictly after it, is adapted to `h`. -/
theorem adapted_hill (hp : Function.Periodic h (2 * Real.pi)) {l p r : ℝ} (hlp : l < p)
    (hpr : p < r) (hr : r ≤ l + 2 * Real.pi) (hmono : StrictMonoOn h (Icc l p))
    (hanti : StrictAntiOn h (Icc p r)) (hmax : IsLocalMax h p) :
    Adapted h (PeakBump.perBump l p r) := by
  intro t
  obtain ⟨k, ⟨hk, hd⟩ | ⟨hk, hd⟩ | ⟨hk, hd, hdd⟩ | ⟨hd, hdd⟩⟩ :=
    PeakBump.perBump_cases hlp hpr hr t
  · have hrise : Rises h t := Rises.of_sub_int_mul hp k (rises_of_strictMonoOn hmono hk)
    exact ⟨fun hf => absurd hf hrise.not_falls, fun _ => hd.le,
      fun hm => absurd hm hrise.not_isLocalMax, fun hb => absurd hb hrise.not_bottom⟩
  · have hfall : Falls h t := Falls.of_sub_int_mul hp k (falls_of_strictAntiOn hanti hk)
    exact ⟨fun _ => hd.le, fun hr' => absurd hfall hr'.not_falls,
      fun hm => absurd hm hfall.not_isLocalMax, fun hb => absurd hb hfall.not_bottom⟩
  · have hm : IsLocalMax h t := (isLocalMax_sub_int_mul_iff hp k).1 (hk ▸ hmax)
    exact ⟨fun _ => hd.le, fun _ => hd.ge, fun _ => ⟨hd, hdd.le⟩,
      fun hb => absurd hm hb.not_isLocalMax⟩
  · exact ⟨fun _ => hd.le, fun _ => hd.ge, fun _ => ⟨hd, hdd.le⟩, fun _ => ⟨hd, hdd.ge⟩⟩

/-- The negative of a periodic bump on whose support the periodic function `h` falls strictly
down to the peak and rises strictly after it is adapted to `h`. -/
theorem adapted_valley (hp : Function.Periodic h (2 * Real.pi)) {a m b : ℝ} (ham : a < m)
    (hmb : m < b) (hb : b ≤ a + 2 * Real.pi) (hanti : StrictAntiOn h (Icc a m))
    (hmono : StrictMonoOn h (Icc m b)) :
    Adapted h fun t => -PeakBump.perBump a m b t := by
  have e1 : deriv (fun t => -PeakBump.perBump a m b t) =
      fun t => -deriv (PeakBump.perBump a m b) t := funext fun t => deriv.fun_neg
  have e2 : deriv (fun t => -deriv (PeakBump.perBump a m b) t) =
      fun t => -deriv (deriv (PeakBump.perBump a m b)) t := funext fun t => deriv.fun_neg
  intro t
  simp only [e1, e2]
  obtain ⟨k, ⟨hk, hd⟩ | ⟨hk, hd⟩ | ⟨hk, hd, hdd⟩ | ⟨hd, hdd⟩⟩ :=
    PeakBump.perBump_cases ham hmb hb t
  · have hfall : Falls h t := Falls.of_sub_int_mul hp k (falls_of_strictAntiOn hanti hk)
    exact ⟨fun _ => by linarith, fun hr' => absurd hfall hr'.not_falls,
      fun hm => absurd hm hfall.not_isLocalMax, fun hb' => absurd hb' hfall.not_bottom⟩
  · have hrise : Rises h t := Rises.of_sub_int_mul hp k (rises_of_strictMonoOn hmono hk)
    exact ⟨fun hf => absurd hf hrise.not_falls, fun _ => by linarith,
      fun hm => absurd hm hrise.not_isLocalMax, fun hb' => absurd hb' hrise.not_bottom⟩
  · have hbot : Bottom h t := Bottom.of_sub_int_mul hp k
      (hk ▸ bottom_of_strictAntiOn_of_strictMonoOn hanti hmono ham hmb)
    exact ⟨fun _ => by linarith, fun _ => by linarith,
      fun hm => absurd hm hbot.not_isLocalMax, fun _ => ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith, fun _ => ⟨by linarith, by linarith⟩,
      fun _ => ⟨by linarith, by linarith⟩⟩

/-- The derivative of a finite sum of smooth functions. -/
theorem deriv_sum_apply {ι : Type*} (s : Finset ι) (T : ι → ℝ → ℝ)
    (hT : ∀ i ∈ s, ContDiff ℝ ∞ (T i)) (t : ℝ) :
    deriv (fun u => ∑ i ∈ s, T i u) t = ∑ i ∈ s, deriv (T i) t :=
  deriv_fun_sum fun i hi => ((hT i hi).differentiable (by simp)).differentiableAt

/-- The second derivative of a finite sum of smooth functions. -/
theorem deriv_deriv_sum_apply {ι : Type*} (s : Finset ι) (T : ι → ℝ → ℝ)
    (hT : ∀ i ∈ s, ContDiff ℝ ∞ (T i)) (t : ℝ) :
    deriv (deriv fun u => ∑ i ∈ s, T i u) t = ∑ i ∈ s, deriv (deriv (T i)) t := by
  have e : deriv (fun u => ∑ i ∈ s, T i u) = fun u => ∑ i ∈ s, deriv (T i) u :=
    funext (deriv_sum_apply s T hT)
  rw [e]
  exact deriv_fun_sum fun i hi =>
    (NondegenerateCritical.differentiable_deriv ((hT i hi).of_le (WithTop.coe_le_coe.2 le_top))) t

/-- A finite sum of smooth functions adapted to `h` is adapted to `h`. -/
theorem Adapted.sum {ι : Type*} (s : Finset ι) (T : ι → ℝ → ℝ)
    (hT : ∀ i ∈ s, ContDiff ℝ ∞ (T i)) (had : ∀ i ∈ s, Adapted h (T i)) :
    Adapted h fun u => ∑ i ∈ s, T i u := by
  intro t
  rw [deriv_sum_apply s T hT, deriv_deriv_sum_apply s T hT]
  exact ⟨fun hf => Finset.sum_nonpos fun i hi => (had i hi t).1 hf,
    fun hr => Finset.sum_nonneg fun i hi => (had i hi t).2.1 hr,
    fun hm => ⟨Finset.sum_eq_zero fun i hi => ((had i hi t).2.2.1 hm).1,
      Finset.sum_nonpos fun i hi => ((had i hi t).2.2.1 hm).2⟩,
    fun hb => ⟨Finset.sum_eq_zero fun i hi => ((had i hi t).2.2.2 hb).1,
      Finset.sum_nonneg fun i hi => ((had i hi t).2.2.2 hb).2⟩⟩

/-- Adding a positive multiple of a function `φ` adapted to `h` that moves strictly with `h`
at every point — down where `h` falls, up where `h` rises, with negative second derivative at
the local maxima of `h` and positive second derivative at its bottoms — gives a function with
only non-degenerate critical points and the local maxima of `h`. -/
theorem nondegenerate_add (hh : ContDiff ℝ ∞ h) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (had : Adapted h φ)
    (hstrict : ∀ t, (Falls h t ∧ deriv φ t < 0) ∨ (Rises h t ∧ 0 < deriv φ t) ∨
      (IsLocalMax h t ∧ deriv (deriv φ) t < 0) ∨ (Bottom h t ∧ 0 < deriv (deriv φ) t))
    {c : ℝ} (hc : 0 < c) :
    (∀ t, deriv (fun s => h s + c * φ s) t = 0 →
        deriv (deriv fun s => h s + c * φ s) t ≠ 0) ∧
      ∀ t, IsLocalMax (fun s => h s + c * φ s) t ↔ IsLocalMax h t := by
  have hg2 : ContDiff ℝ 2 fun s => h s + c * φ s :=
    (hh.add (contDiff_const.mul hφ)).of_le (WithTop.coe_le_coe.2 le_top)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (WithTop.coe_le_coe.2 le_top)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  have hdh : Differentiable ℝ h := hh.differentiable (by simp)
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have d1 : ∀ t, deriv (fun s => h s + c * φ s) t = deriv h t + c * deriv φ t := fun t =>
    ((hdh t).hasDerivAt.add ((hdφ t).hasDerivAt.const_mul c)).deriv
  have d2 : ∀ t, deriv (deriv fun s => h s + c * φ s) t =
      deriv (deriv h) t + c * deriv (deriv φ) t := by
    intro t
    rw [funext d1]
    exact ((NondegenerateCritical.differentiable_deriv hh2 t).hasDerivAt.add
      ((NondegenerateCritical.differentiable_deriv hφ2 t).hasDerivAt.const_mul c)).deriv
  have key : ∀ t, (deriv (fun s => h s + c * φ s) t ≠ 0 ∧ ¬ IsLocalMax h t) ∨
      (deriv (fun s => h s + c * φ s) t = 0 ∧
        deriv (deriv fun s => h s + c * φ s) t < 0 ∧ IsLocalMax h t) ∨
      (deriv (fun s => h s + c * φ s) t = 0 ∧
        0 < deriv (deriv fun s => h s + c * φ s) t ∧ ¬ IsLocalMax h t) := by
    intro t
    rw [d1, d2]
    rcases hstrict t with ⟨hf, hd⟩ | ⟨hr, hd⟩ | ⟨hm, hd⟩ | ⟨hb, hd⟩
    · have h0 : deriv h t ≤ 0 := by
        by_contra hpos
        exact (rises_of_deriv_pos (hdh t) (not_le.1 hpos)).not_falls hf
      exact Or.inl ⟨by nlinarith [mul_neg_of_pos_of_neg hc hd], hf.not_isLocalMax⟩
    · have h0 : 0 ≤ deriv h t := by
        by_contra hneg
        exact hr.not_falls (falls_of_deriv_neg (hdh t) (not_le.1 hneg))
      exact Or.inl ⟨by nlinarith [mul_pos hc hd], hr.not_isLocalMax⟩
    · have h0 : deriv h t = 0 := hm.deriv_eq_zero
      have h1 := NondegenerateCritical.deriv_deriv_nonpos_of_isLocalMax hh2 hm
      have h2 := ((had t).2.2.1 hm).1
      exact Or.inr (Or.inl ⟨by rw [h0, h2]; ring,
        by nlinarith [mul_neg_of_pos_of_neg hc hd], hm⟩)
    · have hmin := hb.isLocalMin
      have h0 : deriv h t = 0 := hmin.deriv_eq_zero
      have h1 := NondegenerateCritical.deriv_deriv_nonneg_of_isLocalMin hh2 hmin
      have h2 := ((had t).2.2.2 hb).1
      exact Or.inr (Or.inr ⟨by rw [h0, h2]; ring, by nlinarith [mul_pos hc hd],
        hb.not_isLocalMax⟩)
  refine ⟨fun t ht => ?_, fun t => ?_⟩
  · rcases key t with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact absurd ht h1
    · exact h1.ne
    · exact h1.ne'
  · rcases key t with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨fun hm => absurd hm.deriv_eq_zero h1, fun hm => absurd hm h2⟩
    · exact ⟨fun _ => h2,
        fun _ => isLocalMax_of_deriv_deriv_neg h1 h0 hg2.continuous.continuousAt⟩
    · exact ⟨fun hm => absurd (NondegenerateCritical.deriv_deriv_nonpos_of_isLocalMax hg2 hm)
        (not_le.2 h1), fun hm => absurd hm h2⟩

/-! ### The perturbation -/

/-- **Making the critical points non-degenerate without creating a local maximum.**  For a
smooth `2π`-periodic function `h` with finitely many local maxima in a period there is a smooth
`2π`-periodic `φ` such that, for every `c > 0`, the function `h + c φ` has only non-degenerate
critical points and the same local maxima as `h`.  The function `φ` is the sum, over the local
maxima `a` of `h` in a period, of a bump with peak at the next local maximum minus a bump with
peak at the bottom between the two. -/
theorem exists_perturbation (hh : ContDiff ℝ ∞ h) (hp : Function.Periodic h (2 * Real.pi))
    (hfin : {t ∈ Ico (0 : ℝ) (2 * Real.pi) | IsLocalMax h t}.Finite) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * Real.pi) ∧ ∀ c : ℝ, 0 < c →
      (∀ t, deriv (fun s => h s + c * φ s) t = 0 →
          deriv (deriv fun s => h s + c * φ s) t ≠ 0) ∧
        ∀ t, IsLocalMax (fun s => h s + c * φ s) t ↔ IsLocalMax h t := by
  have hc : Continuous h := hh.continuous
  choose! m b m' hdata using fun a (ha : IsLocalMax h a) => exists_data hc hp hfin ha
  let T : ℝ × Bool → ℝ → ℝ := fun i =>
    if i.2 then PeakBump.perBump ((m i.1 + b i.1) / 2) (b i.1) ((b i.1 + m' i.1) / 2)
    else fun t => -PeakBump.perBump i.1 (m i.1) (b i.1) t
  let s : Finset (ℝ × Bool) := hfin.toFinset ×ˢ Finset.univ
  have hsmem : ∀ i ∈ s, IsLocalMax h i.1 := fun i hi =>
    (hfin.mem_toFinset.1 (Finset.mem_product.1 hi).1).2
  have hT : ∀ i ∈ s, ContDiff ℝ ∞ (T i) := by
    rintro ⟨a, _ | _⟩ hi
    · obtain ⟨-, -, -, h4, -⟩ := hdata a (hsmem _ hi)
      exact (PeakBump.contDiff_perBump h4).neg
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hdata a (hsmem _ hi)
      exact PeakBump.contDiff_perBump (by linarith)
  have hper : ∀ i, Function.Periodic (T i) (2 * Real.pi) := by
    rintro ⟨a, _ | _⟩ t
    · exact congrArg Neg.neg (PeakBump.periodic_perBump _ _ _ t)
    · exact PeakBump.periodic_perBump _ _ _ t
  have had : ∀ i ∈ s, Adapted h (T i) := by
    rintro ⟨a, _ | _⟩ hi
    · obtain ⟨h1, h2, -, h4, -, -, -, h8, h9, -⟩ := hdata a (hsmem _ hi)
      exact adapted_valley hp h1 h2 h4 h8 h9
    · obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9, h10⟩ := hdata a (hsmem _ hi)
      exact adapted_hill hp (by linarith) (by linarith) (by linarith)
        (h9.mono (Icc_subset_Icc (by linarith) le_rfl))
        (h10.mono (Icc_subset_Icc le_rfl (by linarith))) h6
  refine ⟨fun u => ∑ i ∈ s, T i u, ContDiff.sum hT,
    fun t => Finset.sum_congr rfl fun i _ => hper i t,
    fun c hc0 => nondegenerate_add hh (ContDiff.sum hT) (Adapted.sum s T hT had)
      (fun t => ?_) hc0⟩
  rw [deriv_sum_apply s T hT, deriv_deriv_sum_apply s T hT]
  -- the last local maximum before `t`, moved into `[0, 2π)`
  obtain ⟨a₀, h1, -, hmax₀, hno⟩ := exists_prev hc hp hfin t
  obtain ⟨k, hk⟩ := PeakBump.exists_toIcoMod_eq 0 a₀
  have hamem := toIcoMod_mem_Ico Real.two_pi_pos 0 a₀
  rw [hk] at hamem
  have hamax : IsLocalMax h (a₀ - k * (2 * Real.pi)) := (isLocalMax_sub_int_mul_iff hp k).2 hmax₀
  have haF : a₀ - k * (2 * Real.pi) ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨by simpa using hamem, hamax⟩
  have hmemF : ∀ j : Bool, (a₀ - k * (2 * Real.pi), j) ∈ s := fun j =>
    Finset.mem_product.2 ⟨haF, Finset.mem_univ _⟩
  obtain ⟨d1, d2, d3, d4, d5, d6, -, d8, d9, -⟩ := hdata _ hamax
  have hta : a₀ - k * (2 * Real.pi) < t - k * (2 * Real.pi) := by linarith
  have htb : t - k * (2 * Real.pi) ≤ b (a₀ - k * (2 * Real.pi)) := by
    by_contra hlt
    rw [not_le] at hlt
    exact hno (b (a₀ - k * (2 * Real.pi)) + k * (2 * Real.pi)) ⟨by linarith, by linarith⟩
      ((isLocalMax_sub_int_mul_iff hp k).1 (by simpa using d6))
  rcases lt_trichotomy (t - k * (2 * Real.pi)) (m (a₀ - k * (2 * Real.pi))) with hlt | heq | hgt
  · have hf : Falls h t := Falls.of_sub_int_mul hp k (falls_of_strictAntiOn d8 ⟨hta, hlt⟩)
    refine Or.inl ⟨hf, Finset.sum_neg' (fun i hi => (had i hi t).1 hf) ⟨_, hmemF false, ?_⟩⟩
    have e : deriv (T (a₀ - k * (2 * Real.pi), false)) t =
        -deriv (PeakBump.perBump (a₀ - k * (2 * Real.pi)) (m (a₀ - k * (2 * Real.pi)))
          (b (a₀ - k * (2 * Real.pi)))) t := deriv.fun_neg
    rw [e]
    linarith [PeakBump.deriv_perBump_pos d1 d2 d4 (k := k) ⟨hta, hlt⟩]
  · have hb : Bottom h t := Bottom.of_sub_int_mul hp k
      (heq ▸ bottom_of_strictAntiOn_of_strictMonoOn d8 d9 d1 d2)
    refine Or.inr (Or.inr (Or.inr ⟨hb,
      Finset.sum_pos' (fun i hi => ((had i hi t).2.2.2 hb).2) ⟨_, hmemF false, ?_⟩⟩))
    have e1 : deriv (T (a₀ - k * (2 * Real.pi), false)) =
        fun u => -deriv (PeakBump.perBump (a₀ - k * (2 * Real.pi))
          (m (a₀ - k * (2 * Real.pi))) (b (a₀ - k * (2 * Real.pi)))) u :=
      funext fun u => deriv.fun_neg
    rw [e1, deriv.fun_neg]
    linarith [PeakBump.deriv_deriv_perBump_neg d1 d2 d4 heq]
  · rcases htb.lt_or_eq with hlt' | heq'
    · have hr : Rises h t := Rises.of_sub_int_mul hp k (rises_of_strictMonoOn d9 ⟨hgt, hlt'⟩)
      refine Or.inr (Or.inl ⟨hr,
        Finset.sum_pos' (fun i hi => (had i hi t).2.1 hr) ⟨_, hmemF false, ?_⟩⟩)
      have e : deriv (T (a₀ - k * (2 * Real.pi), false)) t =
          -deriv (PeakBump.perBump (a₀ - k * (2 * Real.pi)) (m (a₀ - k * (2 * Real.pi)))
            (b (a₀ - k * (2 * Real.pi)))) t := deriv.fun_neg
      rw [e]
      linarith [PeakBump.deriv_perBump_neg d1 d2 d4 (k := k) ⟨hgt, hlt'⟩]
    · have hm : IsLocalMax h t := (isLocalMax_sub_int_mul_iff hp k).1 (heq' ▸ d6)
      refine Or.inr (Or.inr (Or.inl ⟨hm,
        Finset.sum_neg' (fun i hi => ((had i hi t).2.2.1 hm).2) ⟨_, hmemF true, ?_⟩⟩))
      exact PeakBump.deriv_deriv_perBump_neg (by linarith) (by linarith) (by linarith) heq'

end FiniteLocalMaxima
