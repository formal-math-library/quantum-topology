import Canon.AlgebraicGeometry.Perfectoid.Disc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace Padic.DiscSanity

open Filter Topology

variable (p : ℕ)

section Points

variable (R : Type) [CommRing R] [TopologicalSpace R]

/-- Non-instance: `1` (the point `2 ∈ 𝔾_m`, on the boundary circle) is not in the open disc over
any nonzero test ring.
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
theorem one_not_mem_openUnitDisc [T2Space R] [Nontrivial R] : (1 : R) ∉ openUnitDisc R := by
  intro h
  have h' : Tendsto (fun n : ℕ => (1 : R) ^ n) atTop (𝓝 0) := h
  simp only [one_pow] at h'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

/-- Agreement with Mathlib: on a linearly topologised ring the points of the open disc are the
topologically nilpotent ideal `topologicalNilradical R`. (Fails for the closed disc `R⁺`.)
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
theorem openUnitDisc_eq_topologicalNilradical [IsLinearTopology R R] :
    openUnitDisc R = (topologicalNilradical R : Set R) :=
  rfl

/-- The open disc is closed under the group law: `x, y ∈ D ⇒ x + y + xy ∈ D`.
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
theorem openUnitDisc_add_mem [IsLinearTopology R R] {x y : R} (hx : x ∈ openUnitDisc R)
    (hy : y ∈ openUnitDisc R) : openUnitDisc.add R x y ∈ openUnitDisc R :=
  (IsTopologicallyNilpotent.add hx hy).add (hx.mul_right y)

/-- Degenerate: the zero sequence is a point of `D̃_ℚp`.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
theorem zero_mem_perfectoidOpenDisc : (0 : ℕ → R) ∈ perfectoidOpenDisc p R := by
  refine ⟨fun _ => IsTopologicallyNilpotent.zero, fun n => ?_⟩
  simp

/-- Degenerate: `0 ∉ D̃*_ℚp` over any test ring in which `p` is not nilpotent (`Spa` nonempty).
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
theorem zero_not_mem_perfectoidPuncturedDisc (h : ¬IsNilpotent (p : R)) :
    (0 : ℕ → R) ∉ perfectoidPuncturedDisc p R := by
  rintro ⟨-, n, m, hm⟩
  simp only [Pi.zero_apply, zero_dvd_iff] at hm
  exact h ⟨m, hm⟩

end Points

variable [hp : Fact p.Prime]

section Generic

variable (R : Type) [CommRing R] [UniformSpace R] [Algebra ℤ_[p] R]

/-- Test (multiplication by `n`, in particular by `p`): `n · x = (1 + x)^n - 1` on `D_ℚp`.
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
theorem openUnitDisc_smul_natCast (n : ℕ) (x : R) :
    openUnitDisc.smul p R (n : ℤ_[p]) x = (1 + x) ^ n - 1 := by
  unfold openUnitDisc.smul
  rw [PowerSeries.binomialSeries_nat]
  have h : ((1 : PowerSeries R) + PowerSeries.X) ^ n =
      (((1 + Polynomial.X) ^ n : Polynomial R) : PowerSeries R) := by simp
  rw [h, PowerSeries.eval₂_coe]
  simp [Polynomial.eval₂_pow]

/-- The action fixes the origin: `a · 0 = 0` for every `a ∈ ℤ_p`.
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
theorem openUnitDisc_smul_zero [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsLinearTopology R R] [CompleteSpace R] [T2Space R] (a : ℤ_[p]) :
    openUnitDisc.smul p R a (0 : R) = 0 := by
  have h := PowerSeries.hasSum_eval₂ (φ := RingHom.id R) (by exact continuous_id)
    PowerSeries.HasEval.zero (PowerSeries.binomialSeries R a)
  have h' : HasSum (fun d : ℕ => (RingHom.id R)
      (PowerSeries.coeff d (PowerSeries.binomialSeries R a)) * (0 : R) ^ d) 1 := by
    have := hasSum_single (f := fun d : ℕ => (RingHom.id R)
      (PowerSeries.coeff d (PowerSeries.binomialSeries R a)) * (0 : R) ^ d) 0
      (fun d hd => by simp only [zero_pow hd, mul_zero])
    simpa using this
  unfold openUnitDisc.smul
  rw [h.unique h', sub_self]

/-- The group law and the action agree: `x +_D x = 2 · x`, i.e. `x + x + x² = (1 + x)² - 1`.
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
theorem openUnitDisc_add_self (x : R) :
    openUnitDisc.add R x x = openUnitDisc.smul p R ((2 : ℕ) : ℤ_[p]) x := by
  rw [openUnitDisc_smul_natCast]
  unfold openUnitDisc.add
  ring

/-- The `ℚ_p`-vector space structure: `p⁻¹` acts on `D̃_ℚp` as the shift `(x_n) ↦ (x_{n+1})`.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
theorem perfectoidOpenDisc_smul_inv_p (x : ℕ → R) :
    perfectoidOpenDisc.smul p R (p : ℚ_[p])⁻¹ x = fun n => x (n + 1) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hv : (-Padic.valuation (p : ℚ_[p])⁻¹).toNat = 1 := by
    rw [Padic.valuation_inv, Padic.valuation_p]; rfl
  have hs : scaleToInt p (p : ℚ_[p])⁻¹ = ((1 : ℕ) : ℤ_[p]) := by
    apply PadicInt.ext
    show (p : ℚ_[p]) ^ (-Padic.valuation (p : ℚ_[p])⁻¹).toNat * (p : ℚ_[p])⁻¹ = _
    rw [hv, pow_one, mul_inv_cancel₀ hp0, PadicInt.coe_natCast, Nat.cast_one]
  funext n
  simp only [perfectoidOpenDisc.smul, hv, hs, openUnitDisc_smul_natCast, pow_one,
    add_sub_cancel_left]

/-- `scaleToInt` is the identity on `ℤ_p`: `k = max(0, -v_p(a)) = 0` for `a ∈ ℤ_p`.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
theorem scaleToInt_coe (a : ℤ_[p]) : scaleToInt p (a : ℚ_[p]) = a := by
  have hv : (-Padic.valuation (a : ℚ_[p])).toNat = 0 := by
    have := PadicInt.valuation_coe_nonneg (x := a)
    omega
  apply PadicInt.ext
  show (p : ℚ_[p]) ^ (-Padic.valuation (a : ℚ_[p])).toNat * (a : ℚ_[p]) = _
  rw [hv, pow_zero, one_mul]

/-- `scaleToInt p p⁻¹ = p · p⁻¹ = 1` (`k = 1`).
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
theorem scaleToInt_inv_p : scaleToInt p (p : ℚ_[p])⁻¹ = 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hv : (-Padic.valuation (p : ℚ_[p])⁻¹).toNat = 1 := by
    rw [Padic.valuation_inv, Padic.valuation_p]; rfl
  apply PadicInt.ext
  show (p : ℚ_[p]) ^ (-Padic.valuation (p : ℚ_[p])⁻¹).toNat * (p : ℚ_[p])⁻¹ = _
  rw [hv, pow_one, mul_inv_cancel₀ hp0, PadicInt.coe_one]

/-- `a ∈ ℤ_p` acts on `D̃_ℚp` coordinatewise through `D_ℚp`, without a shift.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
theorem perfectoidOpenDisc_smul_intCast (a : ℤ_[p]) (x : ℕ → R) :
    perfectoidOpenDisc.smul p R (a : ℚ_[p]) x = fun n => openUnitDisc.smul p R a (x n) := by
  have hv : (-Padic.valuation (a : ℚ_[p])).toNat = 0 := by
    have := PadicInt.valuation_coe_nonneg (x := a)
    omega
  funext n
  simp only [perfectoidOpenDisc.smul, hv, add_zero, scaleToInt_coe]

/-- `ℤ_p^×` preserves the vanishing of each coordinate at every point of `Spa(R⁺[1/p], R⁺)`: it
acts coordinatewise, without shifting. (A relation that also allowed `p⁻¹`, the shift, would not.)
Catalogue: nt-def-spa-qp-spa-qp. -/
theorem spaQpProdSpaQp_rel_apply_eq_zero [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsLinearTopology R R] [CompleteSpace R] [T2Space R] {x y : ℕ → R}
    (h : SpaQpProdSpaQp.Rel p R x y) (n : ℕ) (hx : x n = 0)
    (v : {v : AlgebraicGeometry.Cont R // (∀ a, v.1.vle a 1) ∧ ¬ v.1.vle (p : R) 0}) :
    v.1.1.vle (y n) 0 := by
  obtain ⟨u, hu⟩ := h
  have hv : 0 ≤ Padic.valuation ((u v : ℤ_[p]) : ℚ_[p]) :=
    (Padic.norm_le_one_iff_val_nonneg _).1 (PadicInt.norm_le_one (u v : ℤ_[p]))
  have hk : (-Padic.valuation ((u v : ℤ_[p]) : ℚ_[p])).toNat = 0 := by omega
  have h := hu v n
  simp only [perfectoidOpenDisc.smul, hk, add_zero, hx, openUnitDisc_smul_zero, sub_zero] at h
  exact h

/-- The relation identifies: `x ~ u · x` for every constant `u ∈ ℤ_p^×` (for `u = 1` reflexivity,
for `u = -1` the point `x` and `(-1) · x`).
Catalogue: nt-def-spa-qp-spa-qp. -/
theorem spaQpProdSpaQp_rel_smul (u : ℤ_[p]ˣ) (x : ℕ → R) :
    SpaQpProdSpaQp.Rel p R x (perfectoidOpenDisc.smul p R ((u : ℤ_[p]) : ℚ_[p]) x) :=
  ⟨ContinuousMap.const _ u, fun v n => by
    rw [ContinuousMap.const_apply, sub_self]
    exact @ValuativeRel.vle_refl R _ v.1.1 0⟩

/-- In `Spa ℚ_p × Spa ℚ_p` a point of `D̃*_ℚp` and its image under `u ∈ ℤ_p^×` are identified.
Catalogue: nt-def-spa-qp-spa-qp. -/
theorem spaQpProdSpaQp_mk_smul (x y : perfectoidPuncturedDisc p R) (u : ℤ_[p]ˣ)
    (h : y.1 = perfectoidOpenDisc.smul p R ((u : ℤ_[p]) : ℚ_[p]) x.1) :
    (Quot.mk _ x : SpaQpProdSpaQp p R) = Quot.mk _ y :=
  Quot.sound (h ▸ spaQpProdSpaQp_rel_smul p R u x.1)

/-- In `Spa ℚ_p × Spa ℚ_p` a point `x` of `D̃*_ℚp` and `(-1) · x` are identified.
Catalogue: nt-def-spa-qp-spa-qp. -/
theorem spaQpProdSpaQp_mk_neg_one (x y : perfectoidPuncturedDisc p R)
    (h : y.1 = perfectoidOpenDisc.smul p R (-1 : ℚ_[p]) x.1) :
    (Quot.mk _ x : SpaQpProdSpaQp p R) = Quot.mk _ y := by
  refine spaQpProdSpaQp_mk_smul p R x y (-1) ?_
  rw [h, Units.val_neg, Units.val_one, PadicInt.coe_neg, PadicInt.coe_one]

/-- The orbit of `0` is `{0}`: a point related to `0` vanishes at every point of
`Spa(R⁺[1/p], R⁺)` (on a uniform test object, it is `0`).
Catalogue: nt-def-spa-qp-spa-qp. -/
theorem spaQpProdSpaQp_rel_zero [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsLinearTopology R R] [CompleteSpace R] [T2Space R] {y : ℕ → R}
    (h : SpaQpProdSpaQp.Rel p R 0 y)
    (v : {v : AlgebraicGeometry.Cont R // (∀ a, v.1.vle a 1) ∧ ¬ v.1.vle (p : R) 0}) (n : ℕ) :
    v.1.1.vle (y n) 0 :=
  spaQpProdSpaQp_rel_apply_eq_zero p R h n rfl v

/-- The `ℚ_p^×`-orbit relation identifies a sequence with its shift, its image under
`p⁻¹ = ϕ⁻¹` (constant section `p⁻¹`).
Catalogue: nt-def-the-space-x-d-qp-qp-and-its-fundamental-group-1-x. -/
theorem spaQpProdSpaQpModPhi_rel_shift (x : ℕ → R) :
    SpaQpProdSpaQpModPhi.Rel p R x (fun n => x (n + 1)) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨ContinuousMap.const _ (Units.mk0 ((p : ℚ_[p])⁻¹) (inv_ne_zero hp0)), fun v n => ?_⟩
  rw [ContinuousMap.const_apply, Units.val_mk0, perfectoidOpenDisc_smul_inv_p, sub_self]
  exact @ValuativeRel.vle_refl R _ v.1.1 0

/-- In `X = D̃*_ℚp / ℚ_p^×` a point and its shift (its image under `p⁻¹ = ϕ⁻¹`) are
identified.
Catalogue: nt-def-the-space-x-d-qp-qp-and-its-fundamental-group-1-x. -/
theorem spaQpProdSpaQpModPhi_mk_shift (x y : perfectoidPuncturedDisc p R)
    (h : y.1 = fun n => x.1 (n + 1)) :
    (Quot.mk _ x : SpaQpProdSpaQpModPhi p R) = Quot.mk _ y :=
  Quot.sound (h ▸ spaQpProdSpaQpModPhi_rel_shift p R x.1)

/-- `X` is a quotient of `Spa ℚ_p × Spa ℚ_p`: a `ℤ_p^×`-orbit lies in a `ℚ_p^×`-orbit.
Catalogue: nt-def-the-space-x-d-qp-qp-and-its-fundamental-group-1-x. -/
theorem spaQpProdSpaQpModPhi_rel_of_rel {x y : ℕ → R} (h : SpaQpProdSpaQp.Rel p R x y) :
    SpaQpProdSpaQpModPhi.Rel p R x y := by
  obtain ⟨u, hu⟩ := h
  exact ⟨(⟨Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom,
    Continuous.units_map _ continuous_subtype_val⟩ : C(ℤ_[p]ˣ, ℚ_[p]ˣ)).comp u, hu⟩

/-- The orbit of `0` under `ℚ_p^×` is `{0}`: a point related to `0` vanishes at every point of
`Spa(R⁺[1/p], R⁺)` (on a uniform test object, it is `0`).
Catalogue: nt-def-the-space-x-d-qp-qp-and-its-fundamental-group-1-x. -/
theorem spaQpProdSpaQpModPhi_rel_zero [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsLinearTopology R R] [CompleteSpace R] [T2Space R] {y : ℕ → R}
    (h : SpaQpProdSpaQpModPhi.Rel p R 0 y)
    (v : {v : AlgebraicGeometry.Cont R // (∀ a, v.1.vle a 1) ∧ ¬ v.1.vle (p : R) 0})
    (n : ℕ) : v.1.1.vle (y n) 0 := by
  obtain ⟨a, ha⟩ := h
  have h := ha v n
  simp only [perfectoidOpenDisc.smul, Pi.zero_apply, openUnitDisc_smul_zero, sub_zero] at h
  exact h

end Generic

section Zp

/-- `p ∈ D(ℚ_p, ℤ_p)`, since `|p| < 1`.
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
theorem natCast_p_mem_openUnitDisc : (p : ℤ_[p]) ∈ openUnitDisc ℤ_[p] :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))

/-- On `D(ℚ_p, ℤ_p)`, `p +_D p = 2p + p² = p (p + 2)` (the additive law would give `2p`).
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
theorem openUnitDisc_add_p_p :
    openUnitDisc.add ℤ_[p] (p : ℤ_[p]) (p : ℤ_[p]) = (p : ℤ_[p]) * ((p : ℤ_[p]) + 2) := by
  unfold openUnitDisc.add
  ring

/-- Non-instance (`p` odd): the constant sequence `-2` satisfies `(1 + x_{n+1})^p - 1 = x_n`,
because `(-1)^p = -1`. It is still not a point of `D̃(ℚ_p, ℤ_p)`, since `|-2| = 1`.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
theorem neg_two_const_not_mem_perfectoidOpenDisc (hp2 : p ≠ 2) :
    (∀ n : ℕ, (1 + (fun _ : ℕ => (-2 : ℤ_[p])) (n + 1)) ^ p - 1 = (fun _ : ℕ => (-2 : ℤ_[p])) n) ∧
      (fun _ : ℕ => (-2 : ℤ_[p])) ∉ perfectoidOpenDisc p ℤ_[p] := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h2 : ‖((2 : ℕ) : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 hp2)
  rw [Nat.cast_ofNat] at h2
  refine ⟨fun n => ?_, fun h => ?_⟩
  · show (1 + (-2 : ℤ_[p])) ^ p - 1 = -2
    rw [show (1 + (-2 : ℤ_[p])) = -1 by norm_num, hodd.neg_one_pow]
    norm_num
  · have ht : Tendsto (fun n : ℕ => (-2 : ℤ_[p]) ^ n) atTop (𝓝 0) := h.1 0
    have hn := tendsto_zero_iff_norm_tendsto_zero.1 ht
    simp only [norm_pow, norm_neg, h2, one_pow] at hn
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn)

end Zp

section Real

/-- Instance: `x_n = exp(1 / (2 p^n)) - 1` is a point of `D̃*_ℚp(ℝ)` (the points sets take any
topological ring): `|x_n| < 1`, `(1 + x_{n+1})^p - 1 = x_n`, and `x_0 = e^{1/2} - 1` is a unit.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
theorem exp_sub_one_mem_perfectoidPuncturedDisc :
    (fun n : ℕ => Real.exp (1 / (2 * (p : ℝ) ^ n)) - 1) ∈ perfectoidPuncturedDisc p ℝ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨⟨fun n => ?_, fun n => ?_⟩, 0, 0, ?_⟩
  · have h0 : 0 ≤ 1 / (2 * (p : ℝ) ^ n) := by positivity
    have h1 : 1 / (2 * (p : ℝ) ^ n) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
      linarith
    have hlt : |Real.exp (1 / (2 * (p : ℝ) ^ n)) - 1| < 1 := by
      have e1 : 1 ≤ Real.exp (1 / (2 * (p : ℝ) ^ n)) := Real.one_le_exp h0
      have e2 : Real.exp (1 / (2 * (p : ℝ) ^ n)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h1
      have e3 : Real.exp (1 / 2) < 2 := by
        have := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos (1 / 2), Real.add_one_le_exp (1 / 2 : ℝ),
          Real.exp_add (1 / 2 : ℝ) (1 / 2), Real.exp_pos 1]
      rw [abs_of_nonneg (by linarith)]; linarith
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt
  · show (1 + (Real.exp (1 / (2 * (p : ℝ) ^ (n + 1))) - 1)) ^ p - 1 = _
    rw [add_sub_cancel, ← Real.exp_nat_mul]
    congr 2
    rw [pow_succ]; field_simp
  · simp only [pow_zero]
    exact (isUnit_iff_ne_zero.2 (by
      have := Real.add_one_lt_exp (show (1 / (2 * (1 : ℝ))) ≠ 0 by norm_num)
      linarith)).dvd

end Real

end Padic.DiscSanity
