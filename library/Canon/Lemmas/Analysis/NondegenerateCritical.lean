/-
Real functions of one variable with non-degenerate critical points, and zero crossings of periodic
functions.
-/
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Data.Set.Card
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.Compact

/-!
# Non-degenerate critical points and zero crossings

Lemmas on real functions of one variable all of whose critical points are non-degenerate, and on
the zeros of periodic functions at which the function changes sign.

## Contents

* Non-degenerate critical points of functions of one real variable
* Zero crossings of periodic functions
-/

section

/-!
## Non-degenerate critical points of functions of one real variable

A critical point `t` of `h : ℝ → ℝ` is non-degenerate when the second derivative of `h` at `t` is
not zero.  This section collects what is needed about functions all of whose critical points are
non-degenerate (Morse functions of one variable), and about periodic functions:

* `NondegenerateCritical.isLocalMax_iff`, `NondegenerateCritical.isLocalMin_iff`: for such a
  function, local maxima (minima) are the critical points with negative (positive) second
  derivative;
* `NondegenerateCritical.finite_critical`: such a function has finitely many critical points in
  every compact interval;
* `NondegenerateCritical.exists_forall_le_of_periodic`: a continuous periodic function attains its
  maximum, in any prescribed period interval.
-/

open Set Filter Topology

namespace NondegenerateCritical

variable {h : ℝ → ℝ}

/-- A `C²` function has a differentiable derivative. -/
theorem differentiable_deriv (hh : ContDiff ℝ 2 h) : Differentiable ℝ (deriv h) :=
  ((contDiff_succ_iff_deriv (n := 1)).1 hh).2.2.differentiable (by norm_num)

/-- A `C²` function has a continuous derivative. -/
theorem continuous_deriv (hh : ContDiff ℝ 2 h) : Continuous (deriv h) :=
  (differentiable_deriv hh).continuous

/-- A non-degenerate critical point is isolated among the critical points. -/
theorem eventually_deriv_ne_zero (hh : ContDiff ℝ 2 h) {t : ℝ}
    (h2 : deriv (deriv h) t ≠ 0) : ∀ᶠ s in 𝓝[≠] t, deriv h s ≠ 0 := by
  exact ((differentiable_deriv hh) t).hasDerivAt.eventually_ne (c := 0) h2

/-- A function with only non-degenerate critical points has finitely many critical points in
every compact interval. -/
theorem finite_critical (hh : ContDiff ℝ 2 h)
    (hM : ∀ t, deriv h t = 0 → deriv (deriv h) t ≠ 0) (a b : ℝ) :
    {t ∈ Icc a b | deriv h t = 0}.Finite := by
  have hclosed : IsClosed {t ∈ Icc a b | deriv h t = 0} :=
    isClosed_Icc.inter (isClosed_eq (continuous_deriv hh) continuous_const)
  have hcompact : IsCompact {t ∈ Icc a b | deriv h t = 0} :=
    isCompact_Icc.of_isClosed_subset hclosed fun t ht => ht.1
  refine hcompact.finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  have hev := eventually_deriv_ne_zero hh (hM t ht.2)
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [hev] with s hs hmem
  exact hs hmem.2

/-- At a local maximum of a `C²` function the second derivative is not positive. -/
theorem deriv_deriv_nonpos_of_isLocalMax (hh : ContDiff ℝ 2 h) {t : ℝ} (hmax : IsLocalMax h t) :
    deriv (deriv h) t ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hcrit : deriv h t = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin h t :=
    isLocalMin_of_deriv_deriv_pos hpos hcrit hh.continuous.continuousAt
  have hconst : h =ᶠ[𝓝 t] fun _ => h t := by
    filter_upwards [hmax, hmin] with s h1 h2
    exact le_antisymm h1 h2
  have hd : deriv h =ᶠ[𝓝 t] deriv fun _ : ℝ => h t := hconst.deriv
  have hzero : deriv (deriv h) t = deriv (deriv fun _ : ℝ => h t) t := hd.deriv_eq
  simp at hzero
  linarith

/-- For a function with only non-degenerate critical points, the local maxima are the critical
points at which the second derivative is negative. -/
theorem isLocalMax_iff (hh : ContDiff ℝ 2 h)
    (hM : ∀ t, deriv h t = 0 → deriv (deriv h) t ≠ 0) (t : ℝ) :
    IsLocalMax h t ↔ deriv h t = 0 ∧ deriv (deriv h) t < 0 := by
  constructor
  · intro hmax
    have hcrit : deriv h t = 0 := hmax.deriv_eq_zero
    exact ⟨hcrit, lt_of_le_of_ne (deriv_deriv_nonpos_of_isLocalMax hh hmax) (hM t hcrit)⟩
  · rintro ⟨h1, h2⟩
    exact isLocalMax_of_deriv_deriv_neg h2 h1 hh.continuous.continuousAt

/-- At a local minimum of a `C²` function the second derivative is not negative. -/
theorem deriv_deriv_nonneg_of_isLocalMin (hh : ContDiff ℝ 2 h) {t : ℝ} (hmin : IsLocalMin h t) :
    0 ≤ deriv (deriv h) t := by
  have hneg : ContDiff ℝ 2 fun s => -h s := hh.neg
  have hmax : IsLocalMax (fun s => -h s) t := hmin.neg
  have h1 := deriv_deriv_nonpos_of_isLocalMax hneg hmax
  have e1 : deriv (fun s => -h s) = fun s => -deriv h s := funext fun s => deriv.fun_neg
  have e2 : deriv (fun s => -deriv h s) t = -deriv (deriv h) t := deriv.fun_neg
  rw [e1, e2] at h1
  linarith

/-- For a function with only non-degenerate critical points, the local minima are the critical
points at which the second derivative is positive. -/
theorem isLocalMin_iff (hh : ContDiff ℝ 2 h)
    (hM : ∀ t, deriv h t = 0 → deriv (deriv h) t ≠ 0) (t : ℝ) :
    IsLocalMin h t ↔ deriv h t = 0 ∧ 0 < deriv (deriv h) t := by
  constructor
  · intro hmin
    have hcrit : deriv h t = 0 := hmin.deriv_eq_zero
    exact ⟨hcrit, lt_of_le_of_ne (deriv_deriv_nonneg_of_isLocalMin hh hmin) (hM t hcrit).symm⟩
  · rintro ⟨h1, h2⟩
    exact isLocalMin_of_deriv_deriv_pos h2 h1 hh.continuous.continuousAt

/-- A function with only non-degenerate critical points has finitely many local maxima in every
compact interval. -/
theorem finite_isLocalMax (hh : ContDiff ℝ 2 h)
    (hM : ∀ t, deriv h t = 0 → deriv (deriv h) t ≠ 0) (a b : ℝ) :
    {t ∈ Icc a b | IsLocalMax h t}.Finite :=
  (finite_critical hh hM a b).subset fun _ ht => ⟨ht.1, ht.2.deriv_eq_zero⟩

/-- A continuous periodic function attains its maximum at a point of any half-open period
interval `[a, a + T)`. -/
theorem exists_forall_le_of_periodic (hc : Continuous h) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic h T) (a : ℝ) : ∃ t ∈ Ico a (a + T), ∀ s, h s ≤ h t := by
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (le_add_of_nonneg_right hT.le)) (hc.continuousOn (s := Icc a (a + T)))
  obtain ⟨t, ht, htt⟩ := hp.exists_mem_Ico hT t₀ a
  refine ⟨t, ht, fun s => ?_⟩
  obtain ⟨s', hs', hss'⟩ := hp.exists_mem_Ico hT s a
  rw [hss', ← htt]
  exact hmax ⟨hs'.1, hs'.2.le⟩

/-- A continuous periodic function attains its minimum at a point of any half-open period
interval `[a, a + T)`. -/
theorem exists_forall_ge_of_periodic (hc : Continuous h) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic h T) (a : ℝ) : ∃ t ∈ Ico a (a + T), ∀ s, h t ≤ h s := by
  obtain ⟨t, ht, hmax⟩ := exists_forall_le_of_periodic (h := fun s => -h s) hc.neg hT
    (fun s => by simp [hp s]) a
  exact ⟨t, ht, fun s => neg_le_neg_iff.1 (hmax s)⟩

end NondegenerateCritical


end

section

/-!
## Zero crossings of periodic functions

A periodic differentiable function `g` whose zeros are simple (the derivative does not vanish at
them) crosses zero downwards and upwards alternately: after each downward crossing the next zero
is an upward crossing, and before each upward crossing the last zero is a downward crossing.
Hence in a period there are as many crossings of each kind.  Applied to the derivative of a
periodic function with only non-degenerate critical points, this says that the function has as
many local maxima as local minima in a period.

* `NondegenerateCritical.IsNextCrossing g c d`: `c` is a downward crossing of zero, `d` is the
  next zero, and it is an upward crossing.
* `NondegenerateCritical.exists_isNextCrossing`, `NondegenerateCritical.exists_isNextCrossing_left`:
  existence of the next and of the previous crossing.
* `NondegenerateCritical.encard_down_eq_encard_up`: as many downward as upward crossings in a
  period.
* `NondegenerateCritical.encard_isLocalMax_eq_encard_isLocalMin`: as many local maxima as local
  minima in a period.
* `NondegenerateCritical.encard_critical_eq_two_mul`: twice as many critical points as local
  maxima in a period.
-/

open Set Filter Topology

namespace NondegenerateCritical

variable {g : ℝ → ℝ} {T : ℝ}

/-- A function vanishing at `c` with negative derivative there is negative just to the right
of `c`. -/
theorem eventually_neg_of_deriv_neg {c : ℝ} (hg : DifferentiableAt ℝ g c) (h0 : g c = 0)
    (h1 : deriv g c < 0) : ∀ᶠ s in 𝓝[>] c, g s < 0 := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt
  have hev : ∀ᶠ s in 𝓝[≠] c, slope g c s < 0 := hs.eventually (gt_mem_nhds h1)
  have hev' : ∀ᶠ s in 𝓝[>] c, slope g c s < 0 :=
    hev.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  filter_upwards [hev', self_mem_nhdsWithin] with s hs hsc
  rw [slope_def_field, h0, sub_zero] at hs
  have hpos : 0 < s - c := sub_pos.2 hsc
  by_contra hge
  rw [not_lt] at hge
  exact absurd hs (not_lt.2 (div_nonneg hge hpos.le))

/-- A function that is negative on an interval `(c, d)` and vanishes at `d` has non-negative
derivative at `d`. -/
theorem deriv_nonneg_of_neg_left {c d : ℝ} (hcd : c < d) (hg : DifferentiableAt ℝ g d)
    (h0 : g d = 0) (hneg : ∀ s ∈ Ioo c d, g s < 0) : 0 ≤ deriv g d := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt
  have hs' : Tendsto (slope g d) (𝓝[<] d) (𝓝 (deriv g d)) :=
    hs.mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt hs)
  refine ge_of_tendsto hs' ?_
  filter_upwards [Ioo_mem_nhdsLT hcd] with s hs
  rw [slope_def_field, h0, sub_zero]
  have h1 := hneg s hs
  have h2 : s - d < 0 := sub_neg.2 hs.2
  exact (div_pos_of_neg_of_neg h1 h2).le

/-- After a zero at which the derivative does not vanish, a periodic differentiable function has
a next zero. -/
theorem exists_next_zero (hg : Differentiable ℝ g) (hp : Function.Periodic g T) (hT : 0 < T)
    {c : ℝ} (h0 : g c = 0) (h1 : deriv g c ≠ 0) :
    ∃ d, c < d ∧ g d = 0 ∧ ∀ s ∈ Ioo c d, g s ≠ 0 := by
  have hev : ∀ᶠ s in 𝓝[>] c, g s ≠ 0 :=
    ((hg c).hasDerivAt.eventually_ne (c := 0) h1).filter_mono
      (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  obtain ⟨e, he, hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have he' : c < e := he
  have hbdd : BddBelow {s | e ≤ s ∧ g s = 0} := ⟨e, fun s hs => hs.1⟩
  have hne : {s | e ≤ s ∧ g s = 0}.Nonempty := by
    obtain ⟨n, hn⟩ := Archimedean.arch (e - c) hT
    refine ⟨c + n * T, ?_, ?_⟩
    · have : (n : ℝ) * T = n • T := by simp
      linarith
    · rw [hp.nat_mul n c, h0]
  have hclosed : IsClosed {s | e ≤ s ∧ g s = 0} :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq hg.continuous continuous_const)
  have hd := hclosed.csInf_mem hne hbdd
  refine ⟨sInf {s | e ≤ s ∧ g s = 0}, lt_of_lt_of_le he' hd.1, hd.2, ?_⟩
  intro s hs hzero
  by_cases hse : s < e
  · exact hε ⟨hs.1, hse⟩ hzero
  · exact absurd (csInf_le hbdd ⟨not_lt.1 hse, hzero⟩) (not_le.2 hs.2)

/-- A continuous function without zeros on an interval that is negative at one of its points is
negative on the interval. -/
theorem neg_of_forall_ne_zero {c d : ℝ} (hg : Continuous g) (hne : ∀ s ∈ Ioo c d, g s ≠ 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo c d) (h0 : g s₀ < 0) : ∀ s ∈ Ioo c d, g s < 0 := by
  intro s hs
  by_contra hge
  rw [not_lt] at hge
  have hsub : uIcc s₀ s ⊆ Ioo c d := ordConnected_Ioo.uIcc_subset hs₀ hs
  have hmem : (0 : ℝ) ∈ uIcc (g s₀) (g s) := by
    rw [uIcc_of_le (h0.le.trans hge)]
    exact ⟨h0.le, hge⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (hg.continuousOn) hmem
  exact hne z (hsub hz) hz0

/-- The function `g` crosses zero downwards at `c` and next vanishes at `d`, where it crosses zero
upwards. -/
def IsNextCrossing (g : ℝ → ℝ) (c d : ℝ) : Prop :=
  c < d ∧ g c = 0 ∧ g d = 0 ∧ deriv g c < 0 ∧ 0 < deriv g d ∧ ∀ s ∈ Ioo c d, g s ≠ 0

/-- After a downward crossing of zero, a periodic differentiable function whose zeros are simple
next vanishes at an upward crossing. -/
theorem exists_isNextCrossing (hg : Differentiable ℝ g) (hM : ∀ t, g t = 0 → deriv g t ≠ 0)
    (hp : Function.Periodic g T) (hT : 0 < T) {c : ℝ} (h0 : g c = 0) (h1 : deriv g c < 0) :
    ∃ d, IsNextCrossing g c d := by
  obtain ⟨d, hcd, hd0, hne⟩ := exists_next_zero hg hp hT h0 h1.ne
  obtain ⟨s₀, hs₀neg, hs₀⟩ :=
    ((eventually_neg_of_deriv_neg (hg c) h0 h1).and (Ioo_mem_nhdsGT hcd)).exists
  have hneg := neg_of_forall_ne_zero hg.continuous hne hs₀ hs₀neg
  have hnn := deriv_nonneg_of_neg_left hcd (hg d) hd0 hneg
  exact ⟨d, hcd, h0, hd0, h1, lt_of_le_of_ne hnn (hM d hd0).symm, hne⟩

/-- Before an upward crossing of zero, a periodic differentiable function whose zeros are simple
last vanished at a downward crossing. -/
theorem exists_isNextCrossing_left (hg : Differentiable ℝ g)
    (hM : ∀ t, g t = 0 → deriv g t ≠ 0) (hp : Function.Periodic g T) (hT : 0 < T) {d : ℝ}
    (h0 : g d = 0) (h1 : 0 < deriv g d) : ∃ c, IsNextCrossing g c d := by
  have hderiv : ∀ t, deriv (fun s => g (-s)) t = -deriv g (-t) := fun t =>
    deriv_comp_neg g t
  have hg' : Differentiable ℝ fun s => g (-s) := hg.comp differentiable_neg
  have hM' : ∀ t, g (-t) = 0 → deriv (fun s => g (-s)) t ≠ 0 := by
    intro t ht
    rw [hderiv]
    exact neg_ne_zero.2 (hM _ ht)
  have hp' : Function.Periodic (fun s => g (-s)) T := by
    intro t
    change g (-(t + T)) = g (-t)
    rw [neg_add, ← sub_eq_add_neg, hp.sub_eq]
  have h0' : (fun s => g (-s)) (-d) = 0 := by
    change g (- -d) = 0
    rw [neg_neg, h0]
  have h1' : deriv (fun s => g (-s)) (-d) < 0 := by
    rw [hderiv, neg_neg]
    exact neg_neg_of_pos h1
  obtain ⟨e, hde, -, he0, -, he1, hne⟩ := exists_isNextCrossing hg' hM' hp' hT h0' h1'
  rw [hderiv] at he1
  refine ⟨-e, by linarith, he0, h0, by linarith, h1, ?_⟩
  intro s hs
  have h2 := hne (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  change g (- -s) ≠ 0 at h2
  rwa [neg_neg] at h2

/-- The upward crossing that follows a downward crossing is unique. -/
theorem IsNextCrossing.right_unique {c d d' : ℝ} (h : IsNextCrossing g c d)
    (h' : IsNextCrossing g c d') : d = d' := by
  obtain ⟨hcd, -, hd, -, -, hne⟩ := h
  obtain ⟨hcd', -, hd', -, -, hne'⟩ := h'
  rcases lt_trichotomy d d' with hlt | heq | hgt
  · exact absurd hd (hne' d ⟨hcd, hlt⟩)
  · exact heq
  · exact absurd hd' (hne d' ⟨hcd', hgt⟩)

/-- The downward crossing that precedes an upward crossing is unique. -/
theorem IsNextCrossing.left_unique {c c' d : ℝ} (h : IsNextCrossing g c d)
    (h' : IsNextCrossing g c' d) : c = c' := by
  obtain ⟨hcd, hc, -, -, -, hne⟩ := h
  obtain ⟨hcd', hc', -, -, -, hne'⟩ := h'
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · exact absurd hc' (hne c' ⟨hlt, hcd'⟩)
  · exact heq
  · exact absurd hc (hne' c ⟨hgt, hcd⟩)

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv (hp : Function.Periodic g T) : Function.Periodic (deriv g) T := by
  intro t
  have h1 : deriv (fun s => g (s + T)) t = deriv g (t + T) := deriv_comp_add_const g T t
  have h2 : (fun s => g (s + T)) = g := funext hp
  rw [← h1, h2]

/-- Consecutive crossings of a periodic function stay consecutive after a shift by a multiple of
the period. -/
theorem IsNextCrossing.add_zsmul (hp : Function.Periodic g T) {c d : ℝ}
    (h : IsNextCrossing g c d) (k : ℤ) : IsNextCrossing g (c + k • T) (d + k • T) := by
  obtain ⟨hcd, hc, hd, hc', hd', hne⟩ := h
  have hpk : Function.Periodic g (k • T) := hp.zsmul k
  have hpk' : Function.Periodic (deriv g) (k • T) := (periodic_deriv hp).zsmul k
  refine ⟨by linarith, by rw [hpk c, hc], by rw [hpk d, hd], by rw [hpk' c]; exact hc',
    by rw [hpk' d]; exact hd', ?_⟩
  intro s hs
  have h2 := hne (s - k • T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rwa [hpk.sub_eq] at h2

/-- In a period, a periodic differentiable function whose zeros are simple crosses zero downwards
as many times as upwards. -/
theorem encard_down_eq_encard_up (hg : Differentiable ℝ g) (hM : ∀ t, g t = 0 → deriv g t ≠ 0)
    (hp : Function.Periodic g T) (hT : 0 < T) (a : ℝ) :
    {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ deriv g t < 0}.encard =
      {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ 0 < deriv g t}.encard := by
  classical
  have hex : ∀ c ∈ {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ deriv g t < 0},
      ∃ d, IsNextCrossing g c d :=
    fun c hc => exists_isNextCrossing hg hM hp hT hc.2.1 hc.2.2
  let N : ℝ → ℝ := fun c => if h : ∃ d, IsNextCrossing g c d then h.choose else c
  have hN : ∀ c ∈ {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ deriv g t < 0},
      IsNextCrossing g c (N c) := by
    intro c hc
    have h := hex c hc
    simp only [N, dif_pos h]
    exact h.choose_spec
  have hperd := periodic_deriv hp
  have himage : (fun c => toIcoMod hT a (N c)) ''
      {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ deriv g t < 0} =
      {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ 0 < deriv g t} := by
    ext d
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨-, -, hd0, -, hd1, -⟩ := hN c hc
      refine ⟨toIcoMod_mem_Ico hT a (N c), ?_, ?_⟩
      · change g (N c - toIcoDiv hT a (N c) • T) = 0
        rw [(hp.zsmul _).sub_eq]
        exact hd0
      · change 0 < deriv g (N c - toIcoDiv hT a (N c) • T)
        rw [(hperd.zsmul _).sub_eq]
        exact hd1
    · rintro ⟨hdmem, hd0, hd1⟩
      obtain ⟨c₀, hc₀⟩ := exists_isNextCrossing_left hg hM hp hT hd0 hd1
      have hcA : toIcoMod hT a c₀ ∈ {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ deriv g t < 0} := by
        refine ⟨toIcoMod_mem_Ico hT a c₀, ?_, ?_⟩
        · rw [toIcoMod, (hp.zsmul _).sub_eq]
          exact hc₀.2.1
        · rw [toIcoMod, (hperd.zsmul _).sub_eq]
          exact hc₀.2.2.2.1
      refine ⟨toIcoMod hT a c₀, hcA, ?_⟩
      have hshift : IsNextCrossing g (toIcoMod hT a c₀) (d + (-toIcoDiv hT a c₀) • T) := by
        have h := hc₀.add_zsmul hp (-toIcoDiv hT a c₀)
        have e : c₀ + (-toIcoDiv hT a c₀) • T = toIcoMod hT a c₀ := by
          rw [toIcoMod, neg_smul, ← sub_eq_add_neg]
        rwa [e] at h
      have hNeq : N (toIcoMod hT a c₀) = d + (-toIcoDiv hT a c₀) • T :=
        (hN _ hcA).right_unique hshift
      change toIcoMod hT a (N (toIcoMod hT a c₀)) = d
      rw [hNeq, toIcoMod_add_zsmul, (toIcoMod_eq_self hT).2 hdmem]
  have hinj : InjOn (fun c => toIcoMod hT a (N c))
      {t | t ∈ Ico a (a + T) ∧ g t = 0 ∧ deriv g t < 0} := by
    intro c hc c' hc' hff
    obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hT).1 hff
    have h1 : IsNextCrossing g (c + n • T) (N c') := by
      have h := (hN c hc).add_zsmul hp n
      have e : N c + n • T = N c' := by linarith
      rwa [e] at h
    have h2 : c + n • T = c' := h1.left_unique (hN c' hc')
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have h3 : n ≤ -1 := by omega
        have h4 : (n : ℝ) ≤ -1 := by exact_mod_cast h3
        have h5 : n • T ≤ -T := by
          rw [zsmul_eq_mul]
          nlinarith
        linarith [hc.1.2, hc'.1.1, hc.1.1, hc'.1.2]
      · have h3 : 1 ≤ n := by omega
        have h4 : (1 : ℝ) ≤ n := by exact_mod_cast h3
        have h5 : T ≤ n • T := by
          rw [zsmul_eq_mul]
          nlinarith
        linarith [hc.1.2, hc'.1.1, hc.1.1, hc'.1.2]
    rw [hn0, zero_smul, add_zero] at h2
    exact h2
  rw [← himage, hinj.encard_image]

/-- In a period, a periodic `C²` function with only non-degenerate critical points has as many
local maxima as local minima. -/
theorem encard_isLocalMax_eq_encard_isLocalMin {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hM : ∀ t, deriv h t = 0 → deriv (deriv h) t ≠ 0) (hp : Function.Periodic h T) (hT : 0 < T)
    (a : ℝ) :
    {t | t ∈ Ico a (a + T) ∧ IsLocalMax h t}.encard =
      {t | t ∈ Ico a (a + T) ∧ IsLocalMin h t}.encard := by
  have e1 : {t | t ∈ Ico a (a + T) ∧ IsLocalMax h t} =
      {t | t ∈ Ico a (a + T) ∧ deriv h t = 0 ∧ deriv (deriv h) t < 0} := by
    ext t
    simp only [mem_ofPred_eq, isLocalMax_iff hh hM]
  have e2 : {t | t ∈ Ico a (a + T) ∧ IsLocalMin h t} =
      {t | t ∈ Ico a (a + T) ∧ deriv h t = 0 ∧ 0 < deriv (deriv h) t} := by
    ext t
    simp only [mem_ofPred_eq, isLocalMin_iff hh hM]
  rw [e1, e2]
  exact encard_down_eq_encard_up (differentiable_deriv hh) hM (periodic_deriv hp) hT a

/-- In a period, a periodic `C²` function with only non-degenerate critical points has twice as
many critical points as local maxima. -/
theorem encard_critical_eq_two_mul {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hM : ∀ t, deriv h t = 0 → deriv (deriv h) t ≠ 0) (hp : Function.Periodic h T) (hT : 0 < T)
    (a : ℝ) :
    {t | t ∈ Ico a (a + T) ∧ deriv h t = 0}.encard =
      2 * {t | t ∈ Ico a (a + T) ∧ IsLocalMax h t}.encard := by
  have hunion : {t | t ∈ Ico a (a + T) ∧ deriv h t = 0} =
      {t | t ∈ Ico a (a + T) ∧ IsLocalMax h t} ∪ {t | t ∈ Ico a (a + T) ∧ IsLocalMin h t} := by
    ext t
    simp only [mem_ofPred_eq, mem_union, isLocalMax_iff hh hM, isLocalMin_iff hh hM]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne (hM t h2) with h3 | h3
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint {t | t ∈ Ico a (a + T) ∧ IsLocalMax h t}
      {t | t ∈ Ico a (a + T) ∧ IsLocalMin h t} := by
    rw [Set.disjoint_left]
    rintro t ⟨-, h1⟩ ⟨-, h2⟩
    have h3 := ((isLocalMax_iff hh hM t).1 h1).2
    have h4 := ((isLocalMin_iff hh hM t).1 h2).2
    linarith
  rw [hunion, Set.encard_union_eq hdisj, ← encard_isLocalMax_eq_encard_isLocalMin hh hM hp hT a,
    two_mul]

end NondegenerateCritical


end
