/-
The signed number of crossings of an axis by a path in the punctured plane, and its invariance
under homotopy.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Signed crossings of an axis

Let `s ↦ (D s, L s)` be a path in the plane which avoids the origin.  Where `D` vanishes the path
crosses the second axis; if the zero is simple, the crossing has the sign
`sign (L s) * sign (D' s)`, which is `-1` for a crossing in the counterclockwise sense and `1`
for a crossing in the clockwise sense.  The sum of these signs over an interval is read off a
continuous polar angle `φ` of the path: it is the number of the levels `π / 2 + k π` between the
angles at the two ends.  Hence it does not change in a homotopy of the path through paths
avoiding the origin which keeps the two ends fixed, or which consists of closed paths.

## Main statements

* `Complex.exists_continuous_log_of_simplyConnected`: a continuous nowhere vanishing complex
  function on a simply connected, locally path connected space has a continuous logarithm.
* `AxisCrossings.floor_eq_of_forall_ne_intCast`: the integer part of a continuous function on an
  interval which takes no integer value is constant.
* `AxisCrossings.sum_sign_eq_floor_sub`: the sum of the signs of the crossings through the polar
  angle.
* `AxisCrossings.sum_sign_eq_of_homotopy`: the sum of the signs of the crossings is the same at
  the two ends of a homotopy.
-/

open Set Filter Topology

open scoped Real

/-- A continuous nowhere vanishing complex function on a simply connected, locally path connected
space has a continuous logarithm. -/
theorem Complex.exists_continuous_log_of_simplyConnected {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {w : X → ℂ}
    (hw : Continuous w) (hne : ∀ x, w x ≠ 0) :
    ∃ F : X → ℂ, Continuous F ∧ ∀ x, Complex.exp (F x) = w x := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hbase : Complex.exp (Complex.log (w x₀)) = (⟨w, hw⟩ : C(X, ℂ)) x₀ :=
    Complex.exp_log (hne _)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨w, hw⟩ : C(X, ℂ))
      (a₀ := x₀) (e₀ := Complex.log (w x₀)) hbase (fun a => by simpa using hne a)
  exact ⟨F, F.continuous, fun s => congrFun hF s⟩

namespace AxisCrossings

/-- The integer part of a continuous function on an interval which takes no integer value is the
same at the two ends. -/
theorem floor_eq_of_forall_ne_intCast {f : ℝ → ℝ} {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂)
    (hf : ContinuousOn f (Icc s₁ s₂)) (hne : ∀ s ∈ Icc s₁ s₂, ∀ m : ℤ, f s ≠ m) :
    ⌊f s₁⌋ = ⌊f s₂⌋ := by
  have h1 : (⌊f s₁⌋ : ℝ) < f s₁ :=
    lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hne s₁ ⟨le_rfl, h12⟩ _))
  have h2 : f s₁ < ⌊f s₁⌋ + 1 := Int.lt_floor_add_one _
  symm
  rw [Int.floor_eq_iff]
  constructor
  · by_contra hcon
    obtain ⟨s, hs, hsm⟩ := intermediate_value_Icc' h12 hf ⟨(not_le.1 hcon).le, h1.le⟩
    exact hne s hs _ hsm
  · by_contra hcon
    obtain ⟨s, hs, hsm⟩ := intermediate_value_Icc h12 hf ⟨h2.le, not_lt.1 hcon⟩
    exact hne s hs (⌊f s₁⌋ + 1) (by push_cast; exact hsm)

/-- Between the levels `π / 2 + k π` and `π / 2 + (k + 1) π` the cosine is positive exactly if
`k` is odd. -/
theorem cos_pos_iff_odd_floor {φ : ℝ} (h : Real.cos φ ≠ 0) :
    0 < Real.cos φ ↔ Odd ⌊φ / π - 1 / 2⌋ := by
  set k := ⌊φ / π - 1 / 2⌋ with hk
  have hπ := Real.pi_pos
  have h1 : (k : ℝ) ≤ φ / π - 1 / 2 := Int.floor_le _
  have h2 : φ / π - 1 / 2 < k + 1 := Int.lt_floor_add_one _
  have e : (φ / π - 1 / 2) * π = φ - π / 2 := by field_simp
  have hψ0 : 0 ≤ φ - π / 2 - k * π := by
    have := mul_le_mul_of_nonneg_right h1 hπ.le
    linarith
  have hψπ : φ - π / 2 - k * π < π := by
    have := mul_lt_mul_of_pos_right h2 hπ
    linarith
  have hcos : Real.cos φ = -((-1 : ℝ) ^ k * Real.sin (φ - π / 2 - k * π)) := by
    have hφ : φ = φ - π / 2 - k * π + π / 2 + k * π := by ring
    conv_lhs => rw [hφ]
    rw [Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]
    ring
  have hsin : 0 < Real.sin (φ - π / 2 - k * π) := by
    rcases hψ0.eq_or_lt with h0 | h0
    · exfalso
      apply h
      rw [hcos, ← h0, Real.sin_zero]
      ring
    · exact Real.sin_pos_of_pos_of_lt_pi h0 hψπ
  rcases Int.even_or_odd k with hev | hodd
  · rw [hcos, hev.neg_one_zpow]
    constructor
    · intro h'
      linarith
    · intro h'
      exact absurd hev (Int.not_even_iff_odd.2 h')
  · rw [hcos, hodd.neg_one_zpow]
    constructor
    · intro _
      exact hodd
    · intro _
      linarith

/-- At a level `π / 2 + k π` the sine is positive exactly if `k` is even, and it is not zero. -/
theorem exists_int_of_cos_eq_zero {φ : ℝ} (h : Real.cos φ = 0) :
    ∃ k : ℤ, φ / π - 1 / 2 = k ∧ Real.sin φ ≠ 0 ∧ (0 < Real.sin φ ↔ Even k) := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
  have hπ := Real.pi_pos
  have hsin : Real.sin φ = (-1 : ℝ) ^ k := by
    have hφ : φ = π / 2 + k * π := by rw [hk]; ring
    rw [hφ, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
  refine ⟨k, by rw [hk]; field_simp; ring, ?_, ?_⟩
  · rw [hsin]
    exact zpow_ne_zero _ (by norm_num)
  · rcases Int.even_or_odd k with hev | hodd
    · rw [hsin, hev.neg_one_zpow]
      exact ⟨fun _ => hev, fun _ => one_pos⟩
    · rw [hsin, hodd.neg_one_zpow]
      constructor
      · intro h'
        linarith
      · intro h'
        exact absurd h' (Int.not_even_iff_odd.2 hodd)

/-- Near a simple zero `x` a function has the sign of `(s - x)` times its derivative at `x`. -/
theorem eventually_mul_pos_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h0 : f x = 0) (hf' : f' ≠ 0) : ∀ᶠ s in 𝓝 x, s ≠ x → 0 < f s * ((s - x) * f') := by
  have ho := hasDerivAt_iff_isLittleO.1 hf
  filter_upwards [ho.def (half_pos (abs_pos.2 hf'))] with s hs hne
  simp only [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hs
  have hsx : 0 < |s - x| := abs_pos.2 (sub_ne_zero.2 hne)
  have hf0 : 0 < |f'| := abs_pos.2 hf'
  have h1 : f s * ((s - x) * f') =
      ((s - x) * f') ^ 2 + (f s - (s - x) * f') * ((s - x) * f') := by ring
  have h2 : |(f s - (s - x) * f') * ((s - x) * f')| ≤ |f'| / 2 * |s - x| * (|s - x| * |f'|) := by
    rw [abs_mul, abs_mul (s - x) f']
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have h3 : ((s - x) * f') ^ 2 = (|s - x| * |f'|) ^ 2 := by rw [← abs_mul, sq_abs]
  have h4 := neg_abs_le ((f s - (s - x) * f') * ((s - x) * f'))
  have h5 : 0 < (|s - x| * |f'|) ^ 2 := by positivity
  rw [h1, h3]
  nlinarith

section Count

variable {D L ρ φ : ℝ → ℝ}

/-- If `D = ρ cos φ` has no zero on an interval, the polar angle `φ` stays between two
consecutive levels `π / 2 + k π`. -/
theorem floor_eq_of_forall_ne_zero {x y : ℝ} (hxy : x ≤ y) (hφ : ContinuousOn φ (Icc x y))
    (hD : ∀ s ∈ Icc x y, D s = ρ s * Real.cos (φ s)) (hne : ∀ s ∈ Icc x y, D s ≠ 0) :
    ⌊φ x / π - 1 / 2⌋ = ⌊φ y / π - 1 / 2⌋ := by
  refine floor_eq_of_forall_ne_intCast (f := fun s => φ s / π - 1 / 2) hxy
    ((hφ.div_const π).sub continuousOn_const) (fun s hs m hm => hne s hs ?_)
  have hπ := Real.pi_pos
  have h1 : φ s = π / 2 + m * π := by
    have h2 : φ s / π = m + 1 / 2 := by linarith
    rw [div_eq_iff hπ.ne'] at h2
    rw [h2]
    ring
  rw [hD s hs, h1, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]
  ring

/-- **One crossing.**  If `(D, L) = ρ (cos φ, sin φ)` on an interval and `D` has exactly one
zero there, a simple zero in the interior, then the polar angle `φ` passes exactly one level
`π / 2 + k π`, downwards or upwards as `sign L * sign D'` at the zero is `1` or `-1`. -/
theorem floor_sub_floor_eq_of_unique_zero {x y z : ℝ} (hxz : x < z) (hzy : z < y)
    (hφ : ContinuousOn φ (Icc x y)) (hρ : ∀ s ∈ Icc x y, 0 < ρ s)
    (hD : ∀ s ∈ Icc x y, D s = ρ s * Real.cos (φ s))
    (hL : ∀ s ∈ Icc x y, L s = ρ s * Real.sin (φ s))
    (hz : D z = 0) (hz' : deriv D z ≠ 0) (huniq : ∀ s ∈ Icc x y, D s = 0 → s = z) :
    ⌊φ x / π - 1 / 2⌋ - ⌊φ y / π - 1 / 2⌋ =
      (SignType.sign (L z) : ℤ) * (SignType.sign (deriv D z) : ℤ) := by
  have hzI : z ∈ Icc x y := ⟨hxz.le, hzy.le⟩
  have hπ := Real.pi_pos
  -- the level of the zero
  have hcos : Real.cos (φ z) = 0 := by
    have h0 := hD z hzI
    rw [hz] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (hρ z hzI).ne'
  obtain ⟨k, hk, hsin0, hsin⟩ := exists_int_of_cos_eq_zero hcos
  -- near the zero
  have hcont : ContinuousAt φ z := hφ.continuousAt (Icc_mem_nhds hxz hzy)
  have hd : HasDerivAt D (deriv D z) z := (differentiableAt_of_deriv_ne_zero hz').hasDerivAt
  have hev1 := eventually_mul_pos_of_hasDerivAt hd hz hz'
  have hev2 : ∀ᶠ s in 𝓝 z, |φ s - φ z| < π := by
    filter_upwards [hcont.tendsto.eventually (Metric.ball_mem_nhds (φ z) hπ)] with s hs
    rwa [Real.dist_eq] at hs
  have hev3 : ∀ᶠ s in 𝓝 z, s ∈ Icc x y := Icc_mem_nhds hxz hzy
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev1.and (hev2.and hev3))
  -- the points beside the zero
  have key : ∀ s, dist s z < ε → s ≠ z →
      (⌊φ s / π - 1 / 2⌋ = k - 1 ∨ ⌊φ s / π - 1 / 2⌋ = k) ∧
        (0 < D s ↔ Odd ⌊φ s / π - 1 / 2⌋) ∧ 0 < D s * ((s - z) * deriv D z) ∧ s ∈ Icc x y := by
    intro s hs hsz
    obtain ⟨h1, h2, h3⟩ := hball hs
    have hDs : D s ≠ 0 := fun h0 => hsz (huniq s h3 h0)
    have hcs : Real.cos (φ s) ≠ 0 := by
      intro h0
      apply hDs
      rw [hD s h3, h0, mul_zero]
    refine ⟨?_, ?_, h1 hsz, h3⟩
    · have ha : (k : ℝ) - 1 < φ s / π - 1 / 2 := by
        have h4 : φ z - π < φ s := by linarith [(abs_lt.1 h2).1]
        have h5 : (φ z - π) / π < φ s / π := div_lt_div_of_pos_right h4 hπ
        have e : (φ z - π) / π = φ z / π - 1 := by field_simp
        linarith
      have hb : φ s / π - 1 / 2 < k + 1 := by
        have h4 : φ s < φ z + π := by linarith [(abs_lt.1 h2).2]
        have h5 : φ s / π < (φ z + π) / π := div_lt_div_of_pos_right h4 hπ
        have e : (φ z + π) / π = φ z / π + 1 := by field_simp
        linarith
      rcases lt_or_ge (φ s / π - 1 / 2) k with hlt | hge
      · left
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨ha.le, by linarith⟩
      · right
        rw [Int.floor_eq_iff]
        exact ⟨hge, hb⟩
    · rw [hD s h3, mul_pos_iff_of_pos_left (hρ s h3)]
      exact cos_pos_iff_odd_floor hcs
  have hm : dist (z - ε / 2) z < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hp : dist (z + ε / 2) z < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨hKm, hoddm, hsgnm, hIm⟩ := key (z - ε / 2) hm (by linarith)
  obtain ⟨hKp, hoddp, hsgnp, hIp⟩ := key (z + ε / 2) hp (by linarith)
  -- no zero on the left and on the right
  have hleft : ⌊φ x / π - 1 / 2⌋ = ⌊φ (z - ε / 2) / π - 1 / 2⌋ :=
    floor_eq_of_forall_ne_zero hIm.1 (hφ.mono (Icc_subset_Icc_right hIm.2))
      (fun s hs => hD s ⟨hs.1, hs.2.trans hIm.2⟩) (fun s hs h0 => by
        have h1 := huniq s ⟨hs.1, hs.2.trans hIm.2⟩ h0
        have h2 := hs.2
        linarith)
  have hright : ⌊φ (z + ε / 2) / π - 1 / 2⌋ = ⌊φ y / π - 1 / 2⌋ :=
    floor_eq_of_forall_ne_zero hIp.2 (hφ.mono (Icc_subset_Icc_left hIp.1))
      (fun s hs => hD s ⟨hIp.1.trans hs.1, hs.2⟩) (fun s hs h0 => by
        have h1 := huniq s ⟨hIp.1.trans hs.1, hs.2⟩ h0
        have h2 := hs.1
        linarith)
  rw [hleft, ← hright]
  -- the sign of `L` at the zero
  have hLz : L z = ρ z * Real.sin (φ z) := hL z hzI
  have hLpos : 0 < L z ↔ Even k := by
    rw [hLz, mul_pos_iff_of_pos_left (hρ z hzI)]
    exact hsin
  have hLne : L z ≠ 0 := by
    rw [hLz]
    exact mul_ne_zero (hρ z hzI).ne' hsin0
  have hm' : D (z - ε / 2) * deriv D z < 0 := by
    have e : z - ε / 2 - z = -(ε / 2) := by ring
    rw [e] at hsgnm
    by_contra hcon
    nlinarith [mul_nonneg (not_lt.1 hcon) (half_pos hε).le]
  have hp' : 0 < D (z + ε / 2) * deriv D z := by
    have e : z + ε / 2 - z = ε / 2 := by ring
    rw [e] at hsgnp
    by_contra hcon
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hcon)) (half_pos hε).le]
  rw [Int.odd_iff] at hoddm hoddp
  rw [Int.even_iff] at hLpos
  rcases lt_or_gt_of_ne hz' with hneg | hpos
  · have hDm : 0 < D (z - ε / 2) := by
      by_contra hcon
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hcon) hneg.le]
    have hDp : ¬ 0 < D (z + ε / 2) := fun hcon => by
      nlinarith [mul_neg_of_pos_of_neg hcon hneg]
    have h1 := hoddm.1 hDm
    have h2 : ¬ ⌊φ (z + ε / 2) / π - 1 / 2⌋ % 2 = 1 := fun h => hDp (hoddp.2 h)
    rw [sign_neg hneg]
    rcases lt_or_gt_of_ne hLne with hLn | hLp
    · have h3 : ¬ k % 2 = 0 := fun h => absurd (hLpos.2 h) (not_lt.2 hLn.le)
      rw [sign_neg hLn]
      simp only [SignType.coe_neg_one]
      omega
    · have h3 := hLpos.1 hLp
      rw [sign_pos hLp]
      simp only [SignType.coe_neg_one, SignType.coe_one]
      omega
  · have hDm : ¬ 0 < D (z - ε / 2) := fun hcon => by
      nlinarith [mul_pos hcon hpos]
    have hDp : 0 < D (z + ε / 2) := by
      by_contra hcon
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hpos.le]
    have h1 : ¬ ⌊φ (z - ε / 2) / π - 1 / 2⌋ % 2 = 1 := fun h => hDm (hoddm.2 h)
    have h2 := hoddp.1 hDp
    rw [sign_pos hpos]
    rcases lt_or_gt_of_ne hLne with hLn | hLp
    · have h3 : ¬ k % 2 = 0 := fun h => absurd (hLpos.2 h) (not_lt.2 hLn.le)
      rw [sign_neg hLn]
      simp only [SignType.coe_neg_one, SignType.coe_one]
      omega
    · have h3 := hLpos.1 hLp
      rw [sign_pos hLp]
      simp only [SignType.coe_one]
      omega

/-- **The signed number of crossings through the polar angle.**  Let
`(D, L) = ρ (cos φ, sin φ)` on the interval `[x, y]`, with `ρ` positive and `φ` continuous, and
let the zeros of `D` in the interval be simple and different from `x` and `y`.  Then the sum
over the zeros of `sign L * sign D'` is the number of the levels `π / 2 + k π` below `φ x` minus
the number of those below `φ y`. -/
theorem sum_sign_eq_floor_sub {x y : ℝ} (hxy : x ≤ y) (hφ : ContinuousOn φ (Icc x y))
    (hρ : ∀ s ∈ Icc x y, 0 < ρ s) (hD : ∀ s ∈ Icc x y, D s = ρ s * Real.cos (φ s))
    (hL : ∀ s ∈ Icc x y, L s = ρ s * Real.sin (φ s))
    (hsimple : ∀ s ∈ Icc x y, D s = 0 → deriv D s ≠ 0) (hx : D x ≠ 0) (hy : D y ≠ 0)
    {Z : Finset ℝ} (hZ : ∀ s, s ∈ Z ↔ s ∈ Icc x y ∧ D s = 0) :
    ∑ s ∈ Z, (SignType.sign (L s) : ℤ) * (SignType.sign (deriv D s) : ℤ) =
      ⌊φ x / π - 1 / 2⌋ - ⌊φ y / π - 1 / 2⌋ := by
  induction hn : Z.card generalizing x Z with
  | zero =>
    have hZe : Z = ∅ := Finset.card_eq_zero.1 hn
    rw [hZe, Finset.sum_empty, floor_eq_of_forall_ne_zero hxy hφ hD (fun s hs h0 => ?_), sub_self]
    have h1 : s ∈ Z := (hZ s).2 ⟨hs, h0⟩
    rw [hZe] at h1
    exact absurd h1 (Finset.notMem_empty s)
  | succ n ih =>
    have hne : Z.Nonempty := Finset.card_pos.1 (by omega)
    set z := Z.min' hne with hzdef
    have hzZ : z ∈ Z := Finset.min'_mem Z hne
    obtain ⟨hzI, hz0⟩ := (hZ z).1 hzZ
    have hxz : x < z := lt_of_le_of_ne hzI.1 (fun h => hx (h ▸ hz0))
    have hzy : z < y := lt_of_le_of_ne hzI.2 (fun h => hy (h ▸ hz0))
    -- the next zero, or the end of the interval
    obtain ⟨z₂, hz₂, hz₂y, hbetween⟩ : ∃ z₂, z < z₂ ∧ z₂ ≤ y ∧ ∀ s ∈ Z, z < s → z₂ ≤ s := by
      by_cases h : (Z.erase z).Nonempty
      · refine ⟨(Z.erase z).min' h, ?_, ?_, ?_⟩
        · have h1 := Finset.mem_erase.1 (Finset.min'_mem _ h)
          exact lt_of_le_of_ne (Finset.min'_le Z _ h1.2) (Ne.symm h1.1)
        · exact ((hZ _).1 (Finset.mem_erase.1 (Finset.min'_mem _ h)).2).1.2
        · intro s hs hzs
          exact Finset.min'_le _ s (Finset.mem_erase.2 ⟨hzs.ne', hs⟩)
      · exact ⟨y, hzy, le_rfl, fun s hs hzs =>
          absurd ⟨s, Finset.mem_erase.2 ⟨hzs.ne', hs⟩⟩ h⟩
    set t := (z + z₂) / 2 with ht
    have hzt : z < t := by rw [ht]; linarith
    have htz₂ : t < z₂ := by rw [ht]; linarith
    have hty : t ≤ y := htz₂.le.trans hz₂y
    have htI : t ∈ Icc x y := ⟨(hxz.trans hzt).le, hty⟩
    have hDt : D t ≠ 0 := fun h0 => by
      have h1 := hbetween t ((hZ t).2 ⟨htI, h0⟩) hzt
      linarith
    -- the first zero
    have h1 := floor_sub_floor_eq_of_unique_zero hxz hzt (hφ.mono (Icc_subset_Icc_right hty))
      (fun s hs => hρ s ⟨hs.1, hs.2.trans hty⟩) (fun s hs => hD s ⟨hs.1, hs.2.trans hty⟩)
      (fun s hs => hL s ⟨hs.1, hs.2.trans hty⟩) hz0 (hsimple z hzI hz0) (fun s hs h0 => by
        have hsZ : s ∈ Z := (hZ s).2 ⟨⟨hs.1, hs.2.trans hty⟩, h0⟩
        by_contra hsz
        have hzs : z < s := lt_of_le_of_ne (Finset.min'_le Z s hsZ) (Ne.symm hsz)
        have h2 := hbetween s hsZ hzs
        have h3 := hs.2
        linarith)
    -- the other zeros
    have hZ' : ∀ s, s ∈ Z.erase z ↔ s ∈ Icc t y ∧ D s = 0 := by
      intro s
      rw [Finset.mem_erase, hZ]
      constructor
      · rintro ⟨hsz, hsI, hs0⟩
        have hsZ : s ∈ Z := (hZ s).2 ⟨hsI, hs0⟩
        have hzs : z < s := lt_of_le_of_ne (Finset.min'_le Z s hsZ) (Ne.symm hsz)
        have h2 := hbetween s hsZ hzs
        exact ⟨⟨by linarith, hsI.2⟩, hs0⟩
      · rintro ⟨hsI, hs0⟩
        refine ⟨fun h => ?_, ⟨htI.1.trans hsI.1, hsI.2⟩, hs0⟩
        have h2 := hsI.1
        rw [h] at h2
        linarith
    have h2 := ih hty (hφ.mono (Icc_subset_Icc_left htI.1))
      (fun s hs => hρ s ⟨htI.1.trans hs.1, hs.2⟩) (fun s hs => hD s ⟨htI.1.trans hs.1, hs.2⟩)
      (fun s hs => hL s ⟨htI.1.trans hs.1, hs.2⟩)
      (fun s hs => hsimple s ⟨htI.1.trans hs.1, hs.2⟩) hDt hZ'
      (by rw [Finset.card_erase_of_mem hzZ, hn]; rfl)
    rw [← Finset.add_sum_erase Z _ hzZ, h2, ← h1]
    ring

end Count

/-- **The signed number of crossings is a homotopy invariant.**  Let `(D u s, L u s)`, for times
`a ≤ u ≤ b` and parameters `x ≤ s ≤ y`, be a continuous family of paths in the plane avoiding the
origin, such that either the two ends of the paths do not move, or every path is closed.  If at
the two times `a` and `b` the zeros of `D` in `[x, y]` are simple and different from `x` and
`y`, then the sum over these zeros of `sign L * sign D'` is the same at the two times. -/
theorem sum_sign_eq_of_homotopy {D L : ℝ → ℝ → ℝ} {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y)
    (hD : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Icc a b ×ˢ Icc x y))
    (hL : ContinuousOn (fun q : ℝ × ℝ => L q.1 q.2) (Icc a b ×ˢ Icc x y))
    (hne : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, D u s = 0 → L u s ≠ 0)
    (hends : (∀ u ∈ Icc a b, (D u x = D a x ∧ L u x = L a x) ∧ D u y = D a y ∧ L u y = L a y) ∨
      ∀ u ∈ Icc a b, D u y = D u x ∧ L u y = L u x)
    (hsa : ∀ s ∈ Icc x y, D a s = 0 → deriv (D a) s ≠ 0)
    (hsb : ∀ s ∈ Icc x y, D b s = 0 → deriv (D b) s ≠ 0)
    (hxa : D a x ≠ 0) (hya : D a y ≠ 0) (hxb : D b x ≠ 0) (hyb : D b y ≠ 0)
    {Za Zb : Finset ℝ} (hZa : ∀ s, s ∈ Za ↔ s ∈ Icc x y ∧ D a s = 0)
    (hZb : ∀ s, s ∈ Zb ↔ s ∈ Icc x y ∧ D b s = 0) :
    ∑ s ∈ Za, (SignType.sign (L a s) : ℤ) * (SignType.sign (deriv (D a) s) : ℤ) =
      ∑ s ∈ Zb, (SignType.sign (L b s) : ℤ) * (SignType.sign (deriv (D b) s) : ℤ) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hxI : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have hyI : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  -- the family on the whole plane, by clamping
  set cl : ℝ × ℝ → ℝ × ℝ := fun q => (max a (min b q.1), max x (min y q.2)) with hcl
  have hclc : Continuous cl :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hclmem : ∀ q, cl q ∈ Icc a b ×ˢ Icc x y := fun q =>
    ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hxy (min_le_left _ _)⟩⟩
  have hcleq : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, cl (u, s) = (u, s) := fun u hu s hs => by
    simp only [hcl, min_eq_right hu.2, max_eq_right hu.1, min_eq_right hs.2, max_eq_right hs.1]
  set w : ℝ × ℝ → ℂ := fun q =>
    (D (cl q).1 (cl q).2 : ℂ) + (L (cl q).1 (cl q).2 : ℂ) * Complex.I with hw
  have hwc : Continuous w :=
    (Complex.continuous_ofReal.comp (hD.comp_continuous hclc hclmem)).add
      ((Complex.continuous_ofReal.comp (hL.comp_continuous hclc hclmem)).mul continuous_const)
  have hwne : ∀ q, w q ≠ 0 := by
    intro q h0
    have hre : D (cl q).1 (cl q).2 = 0 := by simpa [hw] using congrArg Complex.re h0
    have him : L (cl q).1 (cl q).2 = 0 := by simpa [hw] using congrArg Complex.im h0
    exact hne _ (hclmem q).1 _ (hclmem q).2 hre him
  have hweq : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, w (u, s) = (D u s : ℂ) + (L u s : ℂ) * Complex.I :=
    fun u hu s hs => by simp only [hw, hcleq u hu s hs]
  -- a continuous logarithm
  obtain ⟨F, hFc, hF⟩ := Complex.exists_continuous_log_of_simplyConnected hwc hwne
  have hDF : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y,
      D u s = Real.exp (F (u, s)).re * Real.cos (F (u, s)).im := by
    intro u hu s hs
    have h1 := congrArg Complex.re (hF (u, s))
    rw [Complex.exp_re, hweq u hu s hs] at h1
    simpa using h1.symm
  have hLF : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y,
      L u s = Real.exp (F (u, s)).re * Real.sin (F (u, s)).im := by
    intro u hu s hs
    have h1 := congrArg Complex.im (hF (u, s))
    rw [Complex.exp_im, hweq u hu s hs] at h1
    simpa using h1.symm
  -- the sums through the polar angle
  have key : ∀ u ∈ Icc a b, ∀ Z : Finset ℝ, (∀ s ∈ Icc x y, D u s = 0 → deriv (D u) s ≠ 0) →
      D u x ≠ 0 → D u y ≠ 0 → (∀ s, s ∈ Z ↔ s ∈ Icc x y ∧ D u s = 0) →
      ∑ s ∈ Z, (SignType.sign (L u s) : ℤ) * (SignType.sign (deriv (D u) s) : ℤ) =
        ⌊(F (u, x)).im / π - 1 / 2⌋ - ⌊(F (u, y)).im / π - 1 / 2⌋ := by
    intro u hu Z hs hx hy hZ
    exact sum_sign_eq_floor_sub (D := D u) (L := L u) (ρ := fun s => Real.exp (F (u, s)).re)
      (φ := fun s => (F (u, s)).im) hxy
      (Complex.continuous_im.comp (hFc.comp (continuous_const.prodMk continuous_id))).continuousOn
      (fun s _ => Real.exp_pos _) (hDF u hu) (hLF u hu) hs hx hy hZ
  rw [key a haI Za hsa hxa hya hZa, key b hbI Zb hsb hxb hyb hZb]
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  rcases hends with h | h
  · -- the ends do not move
    have hfix : ∀ s ∈ Icc x y, (∀ u ∈ Icc a b, D u s = D a s ∧ L u s = L a s) →
        F (b, s) = F (a, s) := by
      intro s hs hconst
      have h1 := Complex.eq_of_forall_exp_eq_exp (X := Icc a b) (f := fun u => F ((u : ℝ), s))
        (g := fun _ => F (a, s)) (hFc.comp (continuous_subtype_val.prodMk continuous_const))
        continuous_const (fun u => by
          rw [hF, hF, hweq u u.2 s hs, hweq a haI s hs, (hconst u u.2).1, (hconst u u.2).2])
        (x₀ := ⟨a, haI⟩) rfl
      exact congrFun h1 ⟨b, hbI⟩
    rw [hfix x hxI (fun u hu => (h u hu).1), hfix y hyI (fun u hu => (h u hu).2)]
  · -- the paths are closed
    have hwxy : ∀ u ∈ Icc a b, w (u, y) = w (u, x) := fun u hu => by
      rw [hweq u hu y hyI, hweq u hu x hxI, (h u hu).1, (h u hu).2]
    have hone : ∀ u ∈ Icc a b, Complex.exp (F (u, y) - F (u, x)) = 1 := fun u hu => by
      rw [Complex.exp_sub, hF, hF, hwxy u hu, div_self (hwne _)]
    have h1 := Complex.eq_of_forall_exp_eq_exp (X := Icc a b)
      (f := fun u => F ((u : ℝ), y) - F ((u : ℝ), x)) (g := fun _ => F (a, y) - F (a, x))
      ((hFc.comp (continuous_subtype_val.prodMk continuous_const)).sub
        (hFc.comp (continuous_subtype_val.prodMk continuous_const)))
      continuous_const (fun u => by rw [hone u u.2, hone a haI]) (x₀ := ⟨a, haI⟩) rfl
    have hper : F (b, y) - F (b, x) = F (a, y) - F (a, x) := congrFun h1 ⟨b, hbI⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hone a haI)
    have hima : (F (a, y)).im = (F (a, x)).im + 2 * π * n := by
      have h2 := congrArg Complex.im hn
      simp at h2
      linarith
    have himb : (F (b, y)).im = (F (b, x)).im + 2 * π * n := by
      have h2 := congrArg Complex.im (hper.trans hn)
      simp at h2
      linarith
    have hfl : ∀ φ : ℝ, ⌊(φ + 2 * π * n) / π - 1 / 2⌋ = ⌊φ / π - 1 / 2⌋ + 2 * n := by
      intro φ
      have e : (φ + 2 * π * n) / π - 1 / 2 = φ / π - 1 / 2 + ((2 * n : ℤ) : ℝ) := by
        push_cast
        field_simp
        ring
      rw [e, Int.floor_add_intCast]
    rw [hima, himb, hfl, hfl]
    ring

end AxisCrossings
