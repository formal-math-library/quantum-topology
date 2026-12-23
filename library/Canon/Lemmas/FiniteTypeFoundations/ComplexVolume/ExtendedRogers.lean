/-
The extended Rogers dilogarithm: continuity across the cuts and the five-term equation.
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Lemmas.ExtendedBloch.RegulatorHom

/-!
# The extended Rogers dilogarithm as a function of the log-parameters

Near the log-parameters of a flattening the dilogarithm is the continuous value of the Rogers
dilogarithm on the curve `exp a + exp b = 1`, shifted for the parities. It is therefore continuous
there, and it satisfies the five-term equation on lifted configurations of any parities.

## Main results

* `FiniteTypeFoundations.continuousAt_extendedRogers`: continuity in the two log-parameters.
* `FiniteTypeFoundations.nonReal_neBot`: non-real shapes occur near every real one.
* `FiniteTypeFoundations.extendedRogers_fiveTerm`: the five-term equation.
-/

noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace FiniteTypeFoundations

open FlattenedBloch RogersSheets

/-- An integral multiple of `π i` exponentiates to the sign of its parity. -/
theorem exp_int_pi (n : ℤ) : exp (n * π * I) = (-1 : ℂ) ^ (n : ZMod 2).val := by
  have h : ((n : ℂ) * π * I) = n * (π * I) := mul_assoc _ _ _
  rw [h, exp_int_mul, exp_pi_mul_I]
  rcases Int.even_or_odd n with hn | hn
  · rw [hn.neg_one_zpow, (ZMod.intCast_eq_zero_iff_even).2 hn]; simp
  · rw [hn.neg_one_zpow, (ZMod.intCast_eq_one_iff_odd).2 hn]; simp [ZMod.val_one]

/-- The elements of `ZMod 2`. -/
theorem zmodTwo_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- The first log-parameter is a logarithm of the shape up to the sign of its parity. -/
theorem exp_logParam_zero (F : Flattening) :
    exp (F.logParam 0) = (-1 : ℂ) ^ (F.parity 0).val * F.z.1 := by
  show exp (log F.z.1 + F.p * π * I) = _
  rw [exp_add, exp_log F.z.2.1, exp_int_pi, mul_comm]
  rfl

/-- The second log-parameter is a logarithm of `1 / (1 - z)` up to the sign of its parity. -/
theorem exp_logParam_one (F : Flattening) :
    exp (F.logParam 1) = (-1 : ℂ) ^ (F.parity 1).val * (1 - F.z.1)⁻¹ := by
  show exp (-log (1 - F.z.1) + F.q * π * I) = _
  rw [exp_add, exp_neg, exp_log (sub_ne_zero.2 F.z.2.2.symm), exp_int_pi, mul_comm]
  rfl

/-- The parities of a lifted five-term configuration are determined by five of them. -/
theorem parity_fiveTerm (F : Fin 5 → Flattening) (hF : IsLiftedFiveTerm F) :
    ((F 2).p : ZMod 2) = (F 1).p + (F 0).p ∧
      ((F 3).p : ZMod 2) = (F 1).p + (F 0).p + (F 1).q + (F 0).q ∧
      ((F 3).q : ZMod 2) = (F 2).q + (F 1).q ∧ ((F 4).p : ZMod 2) = (F 1).q + (F 0).q ∧
      ((F 4).q : ZMod 2) = (F 2).q + (F 1).q + (F 0).p := by
  obtain ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, h⟩, h₂, h₃, k₃, h₄, k₄⟩ := hF
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 hx₁.symm
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 hy₁.symm
  have ey' : y - 1 ≠ 0 := sub_ne_zero.2 hy₁
  have exy : x - y ≠ 0 := sub_ne_zero.2 hxy
  have sgn : ∀ a b : ZMod 2, ∀ c : ℂ, c ≠ 0 → (-1 : ℂ) ^ a.val * c = (-1) ^ b.val * c → a = b := by
    intro a b c hc he
    have := mul_right_cancel₀ hc he
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
      first | rfl | (norm_num [ZMod.val_one] at this)
  have mul : ∀ a b : ZMod 2, (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
    intro a b
    rw [← pow_add, ZMod.val_add, neg_one_pow_eq_pow_mod_two (R := ℂ) (n := a.val + b.val)]
  have inv : ∀ a : ZMod 2, ((-1 : ℂ) ^ a.val)⁻¹ = (-1) ^ a.val := by
    intro a
    rcases zmodTwo_cases a with rfl | rfl <;> norm_num [ZMod.val_one]
  have E := fun i => exp_logParam_zero (F i)
  have E' := fun i => exp_logParam_one (F i)
  refine ⟨sgn _ _ (y / x) (div_ne_zero hy₀ hx₀) ?_,
    sgn _ _ ((1 - x⁻¹) / (1 - y⁻¹)) ?_ ?_, sgn _ _ ((x * (1 - y)) / (x - y))
      (div_ne_zero (mul_ne_zero hx₀ ey) exy) ?_,
    sgn _ _ ((1 - x) / (1 - y)) (div_ne_zero ex ey) ?_,
    sgn _ _ ((1 - y) / (x - y)) (div_ne_zero ey exy) ?_⟩
  · have := congrArg exp h₂
    rw [E, exp_sub, E, E] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    rw [this, div_eq_mul_inv, mul_inv, inv]
    ring
  · refine div_ne_zero ?_ ?_
    · rwa [ne_eq, sub_eq_zero, eq_comm, inv_eq_one]
    · rwa [ne_eq, sub_eq_zero, eq_comm, inv_eq_one]
  · have := congrArg exp h₃
    simp only [exp_sub, exp_add, E, E'] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    rw [this, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, inv, inv, inv_inv]
    field_simp
    ring
  · have := congrArg exp k₃
    simp only [exp_sub, E'] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    have e : (1 - (1 - x⁻¹) / (1 - y⁻¹))⁻¹ = x * (1 - y) / (x - y) := by
      rw [← inv_inj, inv_inv, inv_div]
      field_simp
      ring
    rw [e] at this
    rw [this, div_eq_mul_inv, mul_inv, inv, inv_inv]
    field_simp
  · have := congrArg exp h₄
    simp only [exp_sub, E, E'] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    rw [this, div_eq_mul_inv, mul_inv, inv, inv_inv]
    field_simp
  · have := congrArg exp k₄
    simp only [exp_sub, E, E'] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    have e : (1 - (1 - x) / (1 - y))⁻¹ = (1 - y) / (x - y) := by
      rw [← inv_inj, inv_inv, inv_div]
      field_simp
      ring
    rw [e] at this
    rw [this, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, inv, inv, inv_inv]
    field_simp

/-- Two numbers differing by an integer multiple of `π²` have one class. -/
theorem mk_eq_mk_piSq {u v : ℂ} (k : ℤ) (h : u - v = k * (π : ℂ) ^ 2) :
    (QuotientAddGroup.mk u : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) = QuotientAddGroup.mk v := by
  rw [QuotientAddGroup.eq]
  exact AddSubgroup.mem_zmultiples_iff.2
    ⟨-k, by rw [zsmul_eq_mul, Int.cast_neg]; linear_combination h⟩

/-- The continuous value of the Rogers dilogarithm at the logarithms `a`, `b`, shifted for the
parities `s`, `t`, modulo `π²`. -/
def shiftedValue (s t : ℤ) (a b : ℂ) : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2) :=
  ExtendedBloch.modPiSq (value (a, b)) + QuotientAddGroup.mk (π * I / 2 * (t * a + s * b))

/-- With any integers `s`, `t` of the parities of `p`, `q`, the logarithms `w₀ - s π i` and
`-w₁ + t π i` lie on the curve and give the value. -/
theorem eq_shiftedValue (G : Flattening) (s t : ℤ) (hs : Even (G.p - s)) (ht : Even (G.q - t)) :
    (G.logParam 0 - s * π * I, -G.logParam 1 + t * π * I) ∈ curve ∧
      extendedRogers G =
        shiftedValue s t (G.logParam 0 - s * π * I) (-G.logParam 1 + t * π * I) := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  have hk' : (G.p : ℂ) = s + (k + k) := by
    rw [show G.p = s + (k + k) by omega]; push_cast; ring
  have hl' : (G.q : ℂ) = t + (l + l) := by
    rw [show G.q = t + (l + l) by omega]; push_cast; ring
  have hz : G.z.1 ≠ 0 := G.z.2.1
  have hz' : 1 - G.z.1 ≠ 0 := sub_ne_zero.2 G.z.2.2.symm
  have e : (G.logParam 0 - s * π * I, -G.logParam 1 + t * π * I) =
      (log G.z.1 + k * (2 * π * I), log (1 - G.z.1) + (-l : ℤ) * (2 * π * I)) := by
    simp only [Flattening.logParam, Matrix.cons_val_zero, Matrix.cons_val_one, hk', hl',
      Prod.mk.injEq]
    constructor <;> push_cast <;> ring
  have h0 : (log G.z.1, log (1 - G.z.1)) ∈ curve := by
    simp [curve, exp_log hz, exp_log hz']
  refine ⟨e ▸ add_periods_mem_curve h0 k (-l), ?_⟩
  rw [Prod.mk.injEq] at e
  rw [shiftedValue, e.1, e.2, value_add_periods h0 k (-l), value_eq_mk_sheet h0,
    ← QuotientAddGroup.mk_add]
  show _ = QuotientAddGroup.mk _ + _
  rw [← QuotientAddGroup.mk_add, extendedRogers]
  refine mk_eq_mk_piSq ((t * k - s * l) + 2 * (k * l)) ?_
  simp only [sheet, exp_log hz]
  push_cast
  simp only [hk', hl', AddMonoidHom.id_apply]
  linear_combination (-(((t : ℂ) * k - s * l) * (π : ℂ) ^ 2)) * I_sq

/-- Near the log-parameters of a flattening only log-parameters of its parities occur. -/
theorem eventually_even (F : Flattening) :
    ∀ᶠ G in (𝓝 (F.logParam 0, F.logParam 1)).comap
      (fun G : Flattening => (G.logParam 0, G.logParam 1)),
      Even (G.p - F.p) ∧ Even (G.q - F.q) := by
  obtain ⟨hc, -⟩ := eq_shiftedValue F F.p F.q (by simp) (by simp)
  set g : ℂ × ℂ → ℂ × ℂ := fun w => (w.1 - F.p * π * I, -w.2 + F.q * π * I) with hg
  set u := g (F.logParam 0, F.logParam 1) with hu
  replace hc : Complex.exp u.1 + Complex.exp u.2 = 1 := hc
  have h0 : Complex.exp u.1 ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp u.2 ≠ 0 := Complex.exp_ne_zero _
  have hev : ∀ᶠ w in 𝓝 (F.logParam 0, F.logParam 1),
      -Complex.exp (g w).1 + Complex.exp (g w).2 ≠ 1 ∧
        Complex.exp (g w).1 - Complex.exp (g w).2 ≠ 1 ∧
          -Complex.exp (g w).1 - Complex.exp (g w).2 ≠ 1 := by
    refine ((ContinuousAt.eventually_ne ?_ ?_).and ((ContinuousAt.eventually_ne ?_ ?_).and
      (ContinuousAt.eventually_ne ?_ ?_)))
    · fun_prop
    · intro h
      exact h0 (by linear_combination (hc - h) / 2)
    · fun_prop
    · intro h
      exact h1 (by linear_combination (hc - h) / 2)
    · fun_prop
    · intro h
      have : (0 : ℂ) = 2 := by linear_combination hc + h
      norm_num at this
  filter_upwards [tendsto_comap.eventually hev] with G hG
  obtain ⟨ha, hb, hab⟩ := hG
  have e0 : Complex.exp (G.logParam 0 - F.p * π * I) =
      (-1 : ℂ) ^ ((G.p - F.p : ℤ) : ZMod 2).val * G.z.1 := by
    rw [show G.logParam 0 - F.p * π * I = log G.z.1 + ((G.p - F.p : ℤ) : ℂ) * π * I by
      simp [Flattening.logParam]; ring, exp_add, exp_log G.z.2.1,
      exp_int_pi, mul_comm]
  have e1 : Complex.exp (-G.logParam 1 + F.q * π * I) =
      (-1 : ℂ) ^ ((F.q - G.q : ℤ) : ZMod 2).val * (1 - G.z.1) := by
    rw [show -G.logParam 1 + F.q * π * I =
        log (1 - G.z.1) + ((F.q - G.q : ℤ) : ℂ) * π * I by
      simp [Flattening.logParam]; ring, exp_add, exp_log (sub_ne_zero.2 G.z.2.2.symm),
      exp_int_pi, mul_comm]
  simp only [hg, e0, e1] at ha hb hab
  rcases zmodTwo_cases ((G.p - F.p : ℤ) : ZMod 2) with hp | hp <;>
    rcases zmodTwo_cases ((F.q - G.q : ℤ) : ZMod 2) with hq | hq <;>
    simp only [hp, hq, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, neg_mul,
      neg_neg] at ha hb hab
  · exact ⟨(ZMod.intCast_eq_zero_iff_even).1 hp,
      (by simpa using ((ZMod.intCast_eq_zero_iff_even).1 hq).neg)⟩
  · exact absurd (by ring : G.z.1 - -(1 - G.z.1) = (1 : ℂ)) hb
  · exact absurd (by ring : - -G.z.1 + (1 - G.z.1) = (1 : ℂ)) (by simp at ha)
  · exact absurd (by ring : G.z.1 + (1 - G.z.1) = (1 : ℂ)) (by simp at hab)

/-- The extended Rogers dilogarithm is continuous in the two log-parameters. -/
theorem continuousAt_extendedRogers (F : Flattening) :
    Tendsto extendedRogers
      ((𝓝 (F.logParam 0, F.logParam 1)).comap
        fun G : Flattening => (G.logParam 0, G.logParam 1))
      (𝓝 (extendedRogers F)) := by
  obtain ⟨hc, hF⟩ := eq_shiftedValue F F.p F.q (by simp) (by simp)
  rw [hF]
  set L := (𝓝 (F.logParam 0, F.logParam 1)).comap
    fun G : Flattening => (G.logParam 0, G.logParam 1)
  have hto : Tendsto (fun G : Flattening =>
      (G.logParam 0 - F.p * π * I, -G.logParam 1 + F.q * π * I)) L
      (𝓝[curve] (F.logParam 0 - F.p * π * I, -F.logParam 1 + F.q * π * I)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      ((eventually_even F).mono fun G hG => (eq_shiftedValue G F.p F.q hG.1 hG.2).1)
    exact ((by fun_prop : Continuous fun w : ℂ × ℂ =>
      (w.1 - F.p * π * I, -w.2 + F.q * π * I)).tendsto _).comp tendsto_comap
  have hcont : ContinuousWithinAt (fun w : ℂ × ℂ => shiftedValue F.p F.q w.1 w.2) curve
      (F.logParam 0 - F.p * π * I, -F.logParam 1 + F.q * π * I) := by
    refine ContinuousWithinAt.add
      (f := fun w : ℂ × ℂ => ExtendedBloch.modPiSq (value w)) ?_ ?_
    · exact (ExtendedBloch.continuous_modPiSq.continuousAt).comp_continuousWithinAt
        (continuousOn_value _ hc)
    · exact (continuous_quotient_mk'.comp (by fun_prop :
        Continuous fun w : ℂ × ℂ => π * I / 2 * (F.q * w.1 + F.p * w.2))).continuousWithinAt
  exact (hcont.tendsto.comp hto).congr'
    ((eventually_even F).mono fun G hG => (eq_shiftedValue G F.p F.q hG.1 hG.2).2.symm)

/-- Flattenings of non-real shape lie arbitrarily near a flattening of real shape. -/
theorem nonReal_neBot (F : Flattening) (hF : F.z.1.im = 0) :
    ((𝓝 (F.logParam 0, F.logParam 1)).comap
        fun G : Flattening => (G.logParam 0, G.logParam 1)) ⊓
      𝓟 {G | G.z.1.im ≠ 0} ≠ ⊥ := by
  have hz : F.z.1 ≠ 0 := F.z.2.1
  have hz' : 1 - F.z.1 ≠ 0 := sub_ne_zero.2 F.z.2.2.symm
  let γ : ℝ → ℂ × ℂ := fun ε => (F.logParam 0 + log ((F.z.1 + ε * I) / F.z.1),
    F.logParam 1 - log ((1 - F.z.1 - ε * I) / (1 - F.z.1)))
  have hγ : Tendsto γ (𝓝[≠] 0) (𝓝 (F.logParam 0, F.logParam 1)) := by
    have hc : ContinuousAt γ 0 := by
      refine (continuousAt_const.add (ContinuousAt.clog (by fun_prop) ?_)).prodMk
        (continuousAt_const.sub (ContinuousAt.clog (by fun_prop) ?_))
      · simp [div_self hz]
      · simp [div_self hz']
    simpa [γ, div_self hz, div_self hz'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  intro hbot
  obtain ⟨U, hU, hdisj⟩ : ∃ U ∈ 𝓝 (F.logParam 0, F.logParam 1),
      ∀ G : Flattening, (G.logParam 0, G.logParam 1) ∈ U → G.z.1.im = 0 := by
    have h := empty_mem_iff_bot.2 hbot
    rw [mem_inf_principal, mem_comap] at h
    obtain ⟨U, hU, hsub⟩ := h
    exact ⟨U, hU, fun G hG => by simpa using hsub hG⟩
  obtain ⟨ε, hεU, hε⟩ := ((hγ.eventually_mem hU).and self_mem_nhdsWithin).exists
  replace hε : ε ≠ 0 := hε
  set z' : ℂ := F.z.1 + ε * I with hzdef
  have him : z'.im = ε := by simp [hzdef, hF]
  have hn0 : z' ≠ 0 := fun h => hε (by rw [← him, h, zero_im])
  have hn1 : z' ≠ 1 := fun h => hε (by rw [← him, h, one_im])
  have hn1' : 1 - z' ≠ 0 := sub_ne_zero.2 hn1.symm
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1
    (show Complex.exp (log F.z.1 + log (z' / F.z.1)) = Complex.exp (log z') by
      rw [exp_add, exp_log hz, exp_log (div_ne_zero hn0 hz), exp_log hn0, mul_div_cancel₀ _ hz])
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1
    (show Complex.exp (log (1 - F.z.1) + log ((1 - z') / (1 - F.z.1))) =
        Complex.exp (log (1 - z')) by
      rw [exp_add, exp_log hz', exp_log (div_ne_zero hn1' hz'), exp_log hn1',
        mul_div_cancel₀ _ hz'])
  have key := hdisj ⟨⟨z', hn0, hn1⟩, F.p + 2 * k, F.q - 2 * l⟩ ?_
  · exact hε (him ▸ key)
  · convert hεU using 1
    simp only [Flattening.logParam, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.mk.injEq]
    rw [show (1 - F.z.1 - ε * I) = 1 - z' by rw [hzdef]; ring]
    constructor <;> push_cast
    · linear_combination -hk
    · linear_combination hl

/-- The functional equation: the alternating sum over a lifted five-term configuration, whatever
the parities, vanishes modulo `π²`. -/
theorem extendedRogers_fiveTerm (F : Fin 5 → Flattening) (hF : IsLiftedFiveTerm F) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • extendedRogers (F i) = 0 := by
  obtain ⟨e2, e3, f3, e4, f4⟩ := parity_fiveTerm F hF
  have hsub : ∀ a b : ZMod 2, a + b = a - b := by decide
  obtain ⟨-, h₂, h₃, k₃, h₄, k₄⟩ := hF
  have ev : ∀ a b : ℤ, (a : ZMod 2) = (b : ZMod 2) → Even (a - b) := fun a b h =>
    ZMod.intCast_eq_zero_iff_even.1 (by push_cast; rw [h, sub_self])
  set p0 := (F 0).p
  set p1 := (F 1).p
  set q0 := (F 0).q
  set q1 := (F 1).q
  set q2 := (F 2).q
  obtain ⟨c0, v0⟩ := eq_shiftedValue (F 0) p0 q0 (by simp [p0]) (by simp [q0])
  obtain ⟨c1, v1⟩ := eq_shiftedValue (F 1) p1 q1 (by simp [p1]) (by simp [q1])
  obtain ⟨c2, v2⟩ := eq_shiftedValue (F 2) (p1 - p0) q2
    (ev _ _ (by push_cast; rw [e2, hsub])) (by simp [q2])
  obtain ⟨-, v3⟩ := eq_shiftedValue (F 3) (p1 - p0 + q1 - q0) (q2 - q1)
    (ev _ _ (by push_cast; rw [e3]; simp only [← hsub]))
    (ev _ _ (by push_cast; rw [f3, hsub]))
  obtain ⟨-, v4⟩ := eq_shiftedValue (F 4) (q1 - q0) (q2 - q1 - p0)
    (ev _ _ (by push_cast; rw [e4, hsub]))
    (ev _ _ (by push_cast; rw [f4]; simp only [← hsub]))
  set a := (F 0).logParam 0 - p0 * π * I with ha
  set b := -(F 0).logParam 1 + q0 * π * I with hb
  set c := (F 1).logParam 0 - p1 * π * I with hc
  set d := -(F 1).logParam 1 + q1 * π * I with hd
  set e := -(F 2).logParam 1 + q2 * π * I with he
  have r2 : (F 2).logParam 0 - ((p1 - p0 : ℤ) : ℂ) * π * I = c - a := by
    rw [h₂, ha, hc]; push_cast; ring
  have r3 : (F 3).logParam 0 - ((p1 - p0 + q1 - q0 : ℤ) : ℂ) * π * I = c - a + b - d := by
    rw [h₃, ha, hb, hc, hd]; push_cast; ring
  have r3' : -(F 3).logParam 1 + ((q2 - q1 : ℤ) : ℂ) * π * I = e - d := by
    rw [k₃, he, hd]; push_cast; ring
  have r4 : (F 4).logParam 0 - ((q1 - q0 : ℤ) : ℂ) * π * I = b - d := by
    rw [h₄, hb, hd]; push_cast; ring
  have r4' : -(F 4).logParam 1 + ((q2 - q1 - p0 : ℤ) : ℂ) * π * I = e - d + a := by
    rw [k₄, he, hd, ha]; push_cast; ring
  rw [r2] at c2 v2
  rw [r3, r3'] at v3
  rw [r4, r4'] at v4
  have hsum := congrArg ExtendedBloch.modPiSq (fiveSum_eq_zero c0 c1 c2)
  rw [fiveSum, map_add, map_sub, map_add, map_sub, map_zero] at hsum
  simp only [Fin.sum_univ_five, v0, v1, v2, v3, v4, shiftedValue]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    pow_zero, pow_one, one_smul, neg_one_zsmul, even_two, Even.neg_pow, one_pow,
    show ((-1 : ℤ)) ^ 3 = -1 by norm_num, show ((-1 : ℤ)) ^ 4 = 1 by norm_num]
  refine Eq.trans ?_ (hsum.trans rfl)
  set V0 := ExtendedBloch.modPiSq (value (a, b))
  set V1 := ExtendedBloch.modPiSq (value (c, d))
  set V2 := ExtendedBloch.modPiSq (value (c - a, e))
  set V3 := ExtendedBloch.modPiSq (value (c - a + b - d, e - d))
  set V4 := ExtendedBloch.modPiSq (value (b - d, e - d + a))
  refine (show _ = V0 - V1 + V2 - V3 + V4 + QuotientAddGroup.mk
      (π * I / 2 * (q0 * a + p0 * b) - π * I / 2 * (q1 * c + p1 * d) +
        π * I / 2 * ((q2 : ℂ) * (c - a) + ((p1 - p0 : ℤ) : ℂ) * e) -
        π * I / 2 * (((q2 - q1 : ℤ) : ℂ) * (c - a + b - d) +
          ((p1 - p0 + q1 - q0 : ℤ) : ℂ) * (e - d)) +
        π * I / 2 * (((q2 - q1 - p0 : ℤ) : ℂ) * (b - d) +
          ((q1 - q0 : ℤ) : ℂ) * (e - d + a)) : ℂ) from ?_).trans ?_
  · simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub]
    abel
  · rw [add_eq_left]
    convert QuotientAddGroup.mk_zero (AddSubgroup.zmultiples ((π : ℂ) ^ 2)) using 2
    push_cast
    ring

end FiniteTypeFoundations

end
