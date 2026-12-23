/-
The Weierstrass functions of the hexagonal lattice.
-/
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Weierstrass functions of the hexagonal lattice

For the lattice `ℤ + ℤω`, `ω = exp (2πi/3)`, multiplication by `ω` turns `℘` into `ω ℘` and fixes
`℘′`.  So `g₂ = 0` and `℘′ ^ 2 = 4 ℘ ^ 3 - g₃` with `g₃ ≠ 0`, and off the lattice
`z ↦ (℘ z, ℘′ z)` is an immersion onto this cubic, injective modulo the lattice.

## Main definitions

* `Knot.CassonGordon.Hex.omega`, `Knot.CassonGordon.Hex.periods`,
  `Knot.CassonGordon.Hex.hexLattice`.

## Main results

* `Knot.CassonGordon.Hex.deriv_sq`, `Knot.CassonGordon.Hex.g₃_ne_zero`.
* `Knot.CassonGordon.Hex.deriv_ne_zero_or`: the values are an immersion.
-/

open Set Filter Topology Complex
open scoped Real PeriodPair

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The cube root of unity `exp (2πi/3)`. -/
def omega : ℂ := Complex.exp ((2 * π / 3 : ℝ) * Complex.I)

theorem omega_re : omega.re = -1 / 2 := by
  rw [omega, Complex.exp_ofReal_mul_I_re, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  norm_num

theorem omega_im_pos : 0 < omega.im := by
  rw [omega, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem omega_pow_three : omega ^ 3 = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

theorem omega_ne_one : omega ≠ 1 := fun h => by
  have := omega_re
  rw [h, one_re] at this
  norm_num at this

theorem omega_ne_zero : omega ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem norm_omega : ‖omega‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem omega_sq : omega ^ 2 = -1 - omega := by
  have h : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by linear_combination omega_pow_three
  linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 omega_ne_one)

/-- The periods `1` and `ω`. -/
def periods : PeriodPair where
  ω₁ := 1
  ω₂ := omega
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have ht : t = 0 := by
      have h2 := congrArg Complex.im h
      simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, one_im, zero_mul, mul_zero,
        add_zero, zero_im, zero_add, mul_eq_zero] at h2
      exact h2.resolve_right omega_im_pos.ne'
    subst ht
    simpa using h

/-- The hexagonal lattice `ℤ + ℤω`. -/
abbrev hexLattice : Submodule ℤ ℂ := periods.lattice

theorem mem_lattice_iff {z : ℂ} : z ∈ hexLattice ↔ ∃ a b : ℤ, z = a + b * omega := by
  rw [PeriodPair.mem_lattice]
  simp only [periods, mul_one]
  exact exists_congr fun a => exists_congr fun b => eq_comm

theorem omega_mul_mem {z : ℂ} (hz : z ∈ hexLattice) : omega * z ∈ hexLattice := by
  obtain ⟨a, b, rfl⟩ := mem_lattice_iff.1 hz
  exact mem_lattice_iff.2 ⟨-b, a - b, by push_cast; linear_combination (b : ℂ) * omega_sq⟩

/-- Multiplication by `ω` as a permutation of the lattice. -/
def turnLattice : hexLattice ≃ hexLattice where
  toFun l := ⟨omega * l, omega_mul_mem l.2⟩
  invFun l := ⟨omega * (omega * l), omega_mul_mem (omega_mul_mem l.2)⟩
  left_inv l := Subtype.ext (by
    show omega * (omega * (omega * (l : ℂ))) = l
    linear_combination (l : ℂ) * omega_pow_three)
  right_inv l := Subtype.ext (by
    show omega * (omega * (omega * (l : ℂ))) = l
    linear_combination (l : ℂ) * omega_pow_three)

@[simp] theorem coe_turnLattice (l : hexLattice) : (turnLattice l : ℂ) = omega * l := rfl

/-- `℘ (ω z) = ω ℘ z`. -/
theorem weierstrassP_omega_mul (z : ℂ) : ℘[periods] (omega * z) = omega * ℘[periods] z := by
  have hinv : (omega ^ 2)⁻¹ = omega :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ, omega_pow_three])
  simp only [PeriodPair.weierstrassP]
  rw [← turnLattice.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [coe_turnLattice, ← mul_sub, mul_pow, one_div, mul_inv, hinv]

/-- `℘′ (ω z) = ℘′ z`. -/
theorem derivWeierstrassP_omega_mul (z : ℂ) :
    periods.derivWeierstrassP (omega * z) = periods.derivWeierstrassP z := by
  simp only [PeriodPair.derivWeierstrassP]
  rw [← turnLattice.tsum_eq]
  simp only [coe_turnLattice, ← mul_sub, mul_pow, omega_pow_three, one_mul]

theorem g₂_eq_zero : periods.g₂ = 0 := by
  have h : periods.G 4 = omega⁻¹ * periods.G 4 := by
    conv_lhs => rw [PeriodPair.G, ← turnLattice.tsum_eq]
    rw [PeriodPair.G, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [coe_turnLattice, mul_pow, mul_inv, show omega ^ 4 = omega by
      rw [pow_succ, omega_pow_three, one_mul]]
  have h0 : periods.G 4 = 0 := by
    by_contra hne
    exact omega_ne_one (inv_eq_one.1 ((mul_eq_right₀ hne).1 h.symm))
  rw [PeriodPair.g₂, h0, mul_zero]

/-- The differential equation. -/
theorem deriv_sq {z : ℂ} (hz : z ∉ hexLattice) :
    periods.derivWeierstrassP z ^ 2 = 4 * ℘[periods] z ^ 3 - periods.g₃ := by
  rw [periods.derivWeierstrassP_sq z hz, g₂_eq_zero]
  ring

theorem hasDerivAt {z : ℂ} (hz : z ∉ hexLattice) :
    HasDerivAt ℘[periods] (periods.derivWeierstrassP z) z := by
  have h : DifferentiableAt ℂ ℘[periods] z :=
    (periods.analyticOnNhd_weierstrassP z hz).differentiableAt
  simpa [periods.deriv_weierstrassP] using h.hasDerivAt

theorem differentiableAt_deriv {z : ℂ} (hz : z ∉ hexLattice) :
    DifferentiableAt ℂ periods.derivWeierstrassP z :=
  (periods.analyticOnNhd_derivWeierstrassP z hz).differentiableAt

theorem eventually_notMem {z : ℂ} (hz : z ∉ hexLattice) : ∀ᶠ w in 𝓝 z, w ∉ hexLattice :=
  periods.isClosed_lattice.isOpen_compl.mem_nhds hz

/-- Differentiating the differential equation. -/
theorem two_mul_deriv_mul {z : ℂ} (hz : z ∉ hexLattice) :
    2 * periods.derivWeierstrassP z * deriv periods.derivWeierstrassP z = 12 * ℘[periods] z ^ 2 *
        periods.derivWeierstrassP z := by
  have h1 := ((differentiableAt_deriv hz).hasDerivAt.fun_pow 2)
  have h2 := ((((hasDerivAt hz).fun_pow 3).const_mul 4).sub_const periods.g₃)
  have h := (h1.congr_of_eventuallyEq
    ((eventually_notMem hz).mono fun w hw => (deriv_sq hw).symm)).unique h2
  push_cast at h
  linear_combination h

/-- `℘` is not constant near a point off the lattice. -/
theorem not_eventually_const {z : ℂ} (hz : z ∉ hexLattice) (c : ℂ) :
    ¬ ∀ᶠ w in 𝓝 z, ℘[periods] w = c := by
  intro h
  have han : AnalyticOnNhd ℂ ℘[periods] (hexLattice : Set ℂ)ᶜ := periods.analyticOnNhd_weierstrassP
  have hcount : (hexLattice : Set ℂ).Countable := by
    have := periods.latticeEquivProd.toEquiv.countable_iff.2 inferInstance
    exact Set.countable_coe_iff.1 this
  have hpre : IsPreconnected (hexLattice : Set ℂ)ᶜ :=
    (hcount.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have hall : EqOn ℘[periods] (fun _ => c) (hexLattice : Set ℂ)ᶜ :=
    han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpre hz h
  have hmem : (0 : ℂ) ∈ hexLattice := zero_mem _
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ℘[periods] w = c := by
    have hnhds := periods.compl_lattice_sdiff_singleton_mem_nhds 0
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with w hw hw0
    exact hall fun hl => hw ⟨hl, hw0⟩
  have h2 : meromorphicOrderAt ℘[periods] (0 : ℂ) = meromorphicOrderAt (fun _ => c) (0 : ℂ) :=
    meromorphicOrderAt_congr hev
  rw [periods.order_weierstrassP 0 hmem] at h2
  have h3 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ => c) (0 : ℂ) :=
    analyticAt_const.meromorphicOrderAt_nonneg
  rw [← h2] at h3
  norm_cast at h3

/-- `g₃` is not zero: else `℘` would have zeros of order at most zero and be constant. -/
theorem g₃_ne_zero : periods.g₃ ≠ 0 := by
  intro h
  set e : ℂ := periods.ω₁ / 2
  have he : e ∉ hexLattice := periods.ω₁_div_two_notMem_lattice
  have hd : periods.derivWeierstrassP e = 0 := by
    have h1 := periods.derivWeierstrassP_add_coe (-e) ⟨periods.ω₁, periods.ω₁_mem_lattice⟩
    rw [show -e + periods.ω₁ = e by simp [e]; ring, periods.derivWeierstrassP_neg] at h1
    exact CharZero.eq_neg_self_iff.1 h1
  have hp : ℘[periods] e = 0 := by
    have h1 := deriv_sq he
    rw [hd, h] at h1
    simpa using h1.symm
  -- near `e` the function `℘` vanishes to a finite order `k ≥ 1`
  have han := periods.analyticOnNhd_weierstrassP e he
  have hne : analyticOrderAt ℘[periods] e ≠ ⊤ := fun htop =>
    not_eventually_const he 0 (analyticOrderAt_eq_top.1 htop)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
  have hk1 : k ≠ 0 := fun h0 => by
    subst h0
    exact (han.analyticOrderAt_eq_zero.1 hk.symm) hp
  have hderiv : analyticOrderAt periods.derivWeierstrassP e + 1 = k := by
    have := han.analyticOrderAt_deriv_add_one
    rw [periods.deriv_weierstrassP] at this
    rw [this]
    simpa [hp] using hk.symm
  have hsq : (fun w => periods.derivWeierstrassP w ^ 2) =ᶠ[𝓝 e] fun w => 4 * ℘[periods] w ^ 3 :=
    (eventually_notMem he).mono fun w hw => by simpa [h] using deriv_sq hw
  have h1 := analyticOrderAt_congr hsq
  rw [show (fun w => periods.derivWeierstrassP w ^ 2) = periods.derivWeierstrassP ^ 2 from rfl,
    analyticOrderAt_pow (periods.analyticOnNhd_derivWeierstrassP e he),
    show (fun w => 4 * ℘[periods] w ^ 3) = (fun _ => (4 : ℂ)) * (℘[periods] ^ 3) from rfl,
    analyticOrderAt_mul analyticAt_const (han.pow 3), analyticOrderAt_pow han,
    analyticAt_const.analyticOrderAt_eq_zero.2 (by norm_num), zero_add, ← hk] at h1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, analyticOrderAt periods.derivWeierstrassP e = j := by
    refine ⟨k - 1, ?_⟩
    cases hq : analyticOrderAt periods.derivWeierstrassP e with
    | top => rw [hq] at hderiv; simp at hderiv
    | coe j => rw [hq] at hderiv; norm_cast at hderiv ⊢; omega
  rw [hj] at h1 hderiv
  simp only [nsmul_eq_mul] at h1
  norm_cast at h1 hderiv
  omega

/-- Off the lattice `℘′` and its derivative have no common zero. -/
theorem deriv_ne_zero_or {z : ℂ} (hz : z ∉ hexLattice) :
    periods.derivWeierstrassP z ≠ 0 ∨ deriv periods.derivWeierstrassP z ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  -- where `℘′` does not vanish its derivative is `6 ℘ ^ 2`, so this holds at its zeros too
  have hev : ∀ᶠ w in 𝓝[≠] z, deriv periods.derivWeierstrassP w = 6 * ℘[periods] w ^ 2 := by
    rcases ((periods.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero)
      with hzero | hne
    · exfalso
      refine not_eventually_const hz (℘[periods] z) ?_
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hzero.and (eventually_notMem hz))
      filter_upwards [Metric.ball_mem_nhds z hε] with w hw
      refine (convex_ball z ε).is_const_of_fderivWithin_eq_zero
        (fun v hv => (hasDerivAt (hball v hv).2).differentiableAt.differentiableWithinAt)
        (fun v hv => ?_) hw (Metric.mem_ball_self hε)
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hv,
        (hasDerivAt (hball v hv).2).hasFDerivAt.fderiv, (hball v hv).1]
      ext
      simp
    · filter_upwards [hne, nhdsWithin_le_nhds (eventually_notMem hz)] with w hw hw'
      have := two_mul_deriv_mul hw'
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hw) (by linear_combination this)
  have hc : ContinuousAt (deriv periods.derivWeierstrassP) z :=
    ((periods.analyticOnNhd_derivWeierstrassP z hz).deriv).continuousAt
  have hd : ContinuousAt (fun w => 6 * ℘[periods] w ^ 2) z :=
    continuousAt_const.mul ((hasDerivAt hz).continuousAt.pow 2)
  have heq : deriv periods.derivWeierstrassP z = 6 * ℘[periods] z ^ 2 :=
    tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (hd.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hsq := deriv_sq hz
  rw [h1, eq_comm, mul_eq_zero, or_iff_right (by norm_num : (6 : ℂ) ≠ 0),
    pow_eq_zero_iff two_ne_zero] at heq
  rw [h0, heq] at hsq
  exact g₃_ne_zero (by simpa using hsq.symm)

/-- The ratio `℘ / ℘′`, with the junk value `0` on the lattice and at the zeros of `℘′`. -/
def ratio (z : ℂ) : ℂ := ℘[periods] z / periods.derivWeierstrassP z

theorem ratio_add_coe (z : ℂ) (l : hexLattice) : ratio (z + l) = ratio z := by
  rw [ratio, periods.weierstrassP_add_coe, periods.derivWeierstrassP_add_coe, ratio]

/-- Near the origin the ratio is `z (1 + z²P) / (-2 + z³Q)` with the regular parts `P`, `Q`. -/
theorem ratio_eventuallyEq_zero : ratio =ᶠ[𝓝 0] fun z => z * ((1 + z ^ 2 * ℘[periods - (0 : ℂ)] z) /
    (-2 + z ^ 3 * (periods.derivWeierstrassPExcept 0) z)) := by
  filter_upwards [periods.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
  by_cases hz0 : z = 0
  · simp [ratio, hz0]
  have hP := (periods.weierstrassPExcept_add ⟨0, zero_mem _⟩ z).symm
  have hQ := (periods.derivWeierstrassPExcept_sub ⟨0, zero_mem _⟩ z).symm
  simp only [sub_zero, zero_pow two_ne_zero, div_zero] at hP hQ
  rw [ratio, hP, hQ,
    show (periods.derivWeierstrassPExcept 0) z - 2 / z ^ 3 =
      (-2 + z ^ 3 * (periods.derivWeierstrassPExcept 0) z) / z ^ 3 by field_simp; ring,
    show ℘[periods - (0 : ℂ)] z + 1 / z ^ 2 =
      (1 + z ^ 2 * ℘[periods - (0 : ℂ)] z) / z ^ 2 by field_simp; ring,
    div_div_div_eq, ← mul_div_assoc, show z ^ 3 = z * z ^ 2 by ring, ← mul_assoc,
    mul_comm _ z, mul_comm (z ^ 2) (-2 + _), mul_div_mul_right _ _ (pow_ne_zero 2 hz0)]

/-- On the lattice and off the zeros of `℘′` the ratio is analytic. -/
theorem analyticAt_ratio {z : ℂ} (hz : z ∈ hexLattice ∨ periods.derivWeierstrassP z ≠ 0) :
    AnalyticAt ℂ ratio z := by
  by_cases hzΛ : z ∈ hexLattice
  · have h0 : AnalyticAt ℂ ratio 0 := by
      have hP : AnalyticAt ℂ ℘[periods - (0 : ℂ)] 0 := periods.analyticAt_weierstrassPExcept 0
      have hQ : AnalyticAt ℂ (periods.derivWeierstrassPExcept 0) 0 :=
          periods.analyticAt_derivWeierstrassPExcept 0
      exact (analyticAt_id.mul ((analyticAt_const.add ((analyticAt_id.pow 2).mul hP)).div
        (analyticAt_const.add ((analyticAt_id.pow 3).mul hQ)) (by simp))).congr
          ratio_eventuallyEq_zero.symm
    refine (h0.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self z)).congr
      (Eventually.of_forall fun w => ?_)
    simpa using (ratio_add_coe (w - z) ⟨z, hzΛ⟩).symm
  · exact (periods.analyticOnNhd_weierstrassP z hzΛ).div
      (periods.analyticOnNhd_derivWeierstrassP z hzΛ) (hz.resolve_left hzΛ)

/-- At the lattice and at the zeros of `℘` the ratio has a simple zero. -/
theorem deriv_ratio_ne_zero {z : ℂ} (hz : z ∈ hexLattice ∨ ℘[periods] z = 0) :
    deriv ratio z ≠ 0 := by
  by_cases hzΛ : z ∈ hexLattice
  · have hP : AnalyticAt ℂ ℘[periods - (0 : ℂ)] 0 := periods.analyticAt_weierstrassPExcept 0
    have hQ : AnalyticAt ℂ (periods.derivWeierstrassPExcept 0) 0 :=
        periods.analyticAt_derivWeierstrassPExcept 0
    have hq : DifferentiableAt ℂ (fun z => (1 + z ^ 2 * ℘[periods - (0 : ℂ)] z) /
        (-2 + z ^ 3 * (periods.derivWeierstrassPExcept 0) z)) (0 : ℂ) :=
      ((analyticAt_const.add ((analyticAt_id.pow 2).mul hP)).div
        (analyticAt_const.add ((analyticAt_id.pow 3).mul hQ)) (by simp)).differentiableAt
    have h0 : deriv ratio 0 = -1 / 2 := by
      rw [ratio_eventuallyEq_zero.deriv_eq, ((hasDerivAt_id' (0 : ℂ)).fun_mul hq.hasDerivAt).deriv]
      simp
      ring
    have hs : ∀ w, ratio w = ratio (w - z) := fun w => by
      simpa using ratio_add_coe (w - z) ⟨z, hzΛ⟩
    rw [funext hs, deriv_comp_sub_const, sub_self, h0]
    norm_num
  · have hp : ℘[periods] z = 0 := hz.resolve_left hzΛ
    have hd : periods.derivWeierstrassP z ≠ 0 := fun h => g₃_ne_zero (by
      have := deriv_sq hzΛ
      rw [h, hp] at this
      simpa using this.symm)
    rw [show ratio = fun w => ℘[periods] w / periods.derivWeierstrassP w from rfl,
      ((hasDerivAt hzΛ).fun_div (differentiableAt_deriv hzΛ).hasDerivAt hd).deriv, hp]
    simp [hd]

end Knot.CassonGordon.Hex

end
