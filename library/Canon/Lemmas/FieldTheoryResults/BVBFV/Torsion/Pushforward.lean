/-
Pushforwards of the torsion half-density with the free action.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.FieldTheoryResults.BVBFV.Torsion.Components

/-!
# Pushforwards of the torsion half-density

The half-density of a space of residual fields, times the exponential of the free action, is pushed
forward to that of any smaller space, whatever the reduction and the Lagrangian subspace.  For
cohomological residual fields the free action is zero and the half-density is the torsion `T_M`,
which determines the half-density of the larger space.

## Main results

* `Supplements.ResidualTorsion.isTorsionFactor_mul`: the half-density times the constant of a
  fibre integral of the free action is that of the smaller space.
* `Supplements.ResidualTorsion.exists_of_isPushforward`: **the pushforward to a smaller space.**
* `Supplements.ResidualTorsion.forall_isPushforward_iff`: **the half-density whose pushforwards to
  cohomological residual fields are `T_M`.**
-/

open scoped Manifold ContDiff
open Module BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.ResidualTorsion

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {ι : Type} [Fintype ι] [hd : DecidableEq ι]

/-- **The half-density times the constant of a fibre integral of the free action** is that of the
smaller space. -/
theorem isTorsionFactor_mul (hM : IsResidualReduction W W' M)
    {Ψ : List (W'.fields ι).Point → StateRing} {κ κ₀ : LaurentSeries ℂ}
    (hκ : W.IsTorsionFactor ι κ)
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
      (exp W.residualAction) Ψ κ₀) : W'.IsTorsionFactor ι (κ * κ₀) := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨gf, c, Mc, Ψc, κc, hMc, hc, hτ⟩ := hκ
  obtain ⟨M', hM'⟩ := exists_isResidualReduction_ofBases W' c
  obtain ⟨Ψ', κ', h'⟩ := exists_isFibreIntegral_exp (ι := ι) hM'
  refine ⟨gf, c, M', Ψ', κ', hM', h', ?_⟩
  suffices e : κc = κ₀ * κ' by rwa [mul_assoc, ← e]
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, horth, hdual, -, hpar, hev, hqs, hdet, -, hg, hFg, -,
    rfl⟩ := h
  obtain ⟨_, m', de', e', f', σ', q', g', -, hdeg', horth', hdual', -, hpar', hev', hqs', hdet', -,
    hg', hFg', -, rfl⟩ := h'
  obtain ⟨_, mc, dec, ec, fc, σc, qc, gc, -, hdegc, horthc, hdualc, -, hparc, -, -, hdetc, -, hgc,
    hFgc, -, rfl⟩ := hc
  obtain rfl := quadraticExponent_eq (fun r y => (hdeg r y).1) hg hFg
  obtain rfl := quadraticExponent_eq (fun r y => (hdeg' r y).1) hg' hFg'
  obtain rfl := quadraticExponent_eq (fun r y => (hdegc r y).1) hgc hFgc
  refine (gaussianFactor_frame_eq (isResidualReduction_composeReduction hM hM') hMc
    (compositeMatch σ σ') σc (compositeLines_eq_zero hM hdeg hdeg')
    (coordinatePairing_compositeLines_image hM horth horth')
    (coordinatePairing_compositeLines hM horth hdual hdual') (parity_compositeMatch σ σ' hpar hpar')
    (det_actionMatrix_compositeLines hM hdeg horth hdet hdet') hdegc horthc hdualc hparc
      hdetc).trans ?_
  rw [basisFactor_self, one_pow, Complex.ofReal_one, HahnSeries.single_zero_one, one_mul]
  exact gaussianFactor_composite σ σ' hM hM' hdeg horth hdeg' hpar' ⟨hev, even_card_odd hqs hdet⟩
    ⟨hev', even_card_odd hqs' hdet'⟩

omit hd in
/-- A torsion factor is a monomial and not zero. -/
theorem exists_eq_single {κ : LaurentSeries ℂ} (h : W.IsTorsionFactor ι κ) :
    ∃ (e : ℤ) (z : ℂ), z ≠ 0 ∧ κ = HahnSeries.single e z := by
  obtain ⟨gf, c, M, Ψ₀, κ₀, hM, ⟨L, hL⟩, hτ⟩ := h
  have h0 := fibreConstant_ne_zero (isSymplecticEmbedding_componentMatrix hM).1 ⟨L, hL⟩
  obtain ⟨d₀, z₀, rfl⟩ : ∃ d₀ z₀, κ₀ = HahnSeries.single d₀ z₀ := by
    obtain ⟨m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hL
    exact ⟨_, _, h⟩
  obtain ⟨e, z, hz, h⟩ := exists_single_of_isTorsionFactor hτ
  have hz₀ : z₀ ≠ 0 := fun h => h0 (by rw [h, map_zero])
  refine ⟨e - d₀, z / z₀, div_ne_zero hz hz₀, mul_right_cancel₀ h0 (h.trans ?_)⟩
  rw [HahnSeries.single_mul_single, div_mul_cancel₀ _ hz₀, sub_add_cancel]

omit hd in
/-- The coefficient of a torsion factor is not zero. -/
theorem ne_zero_of_isTorsionFactor {z : ℂ} {e : ℤ}
    (h : W.IsTorsionFactor ι (HahnSeries.single e z)) : z ≠ 0 := by
  obtain ⟨e₀, z₀, hz₀, h₀⟩ := exists_eq_single h
  rwa [((single_eq_single_iff hz₀).1 h₀).2]

/-- **The half-density with the free action is pushed forward to that of any smaller space**, along
every reduction and over every Lagrangian subspace. -/
theorem exists_of_isPushforward {z : ℂ} {e : ℤ}
    (hκ : W.IsTorsionFactor ι (HahnSeries.single e z)) {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {Φ : List (W'.fields ι).Point → StateRing}
    (h : W.IsPushforward W' M L
      (PowerSeries.C (hbarMonomial z e) • exponential _ (residualAction_nil W)) Φ) :
    ∃ z' e', W'.IsTorsionFactor ι (HahnSeries.single e' z') ∧
      Φ = PowerSeries.C (hbarMonomial z' e') • exponential _ (residualAction_nil W') := by
  have hz₀ := ne_zero_of_isTorsionFactor hκ
  obtain ⟨hM, -, Ψ₀, z₁, d₁, hL, rfl⟩ := isPushforward_iff.1 h
  have hL' := hL.smul (hbarMonomial z⁻¹ (-e))
  rw [monomial_smul_cancel hz₀, exponential_eq_exp] at hL'
  refine ⟨z * z₁, e + d₁, ?_, ?_⟩
  · rw [← HahnSeries.single_mul_single]
    exact isTorsionFactor_mul hM hκ ⟨L, hL'⟩
  · have h1 := monomial_smul_cancel (inv_ne_zero hz₀) (-e) Ψ₀
    rw [eq_exp_of_isFibreIntegral_exp hM hL', inv_inv, neg_neg] at h1
    rw [exponential_eq_exp, ← h1, monomial_smul_smul]

/-- **The free action has a fibre integral along every reduction**, a multiple of that of the
smaller space. -/
theorem exists_isFibreIntegral (hM : IsResidualReduction W W' M) :
    ∃ (L : Submodule ℝ (Bool × ι × W.Res → ℝ)) (z : ℂ) (d : ℤ), z ≠ 0 ∧
      IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (exp W.residualAction)
        (exp W'.residualAction) (HahnSeries.single d z) := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨Ψ₀, κ₀, L, hL⟩ := exists_isFibreIntegral_exp (ι := ι) hM
  have h0 := fibreConstant_ne_zero (isSymplecticEmbedding_componentMatrix hM).1 ⟨L, hL⟩
  obtain ⟨d, z, rfl⟩ : ∃ d z, κ₀ = HahnSeries.single d z := by
    obtain ⟨m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hL
    exact ⟨_, _, h⟩
  obtain rfl := eq_exp_of_isFibreIntegral_exp hM hL
  exact ⟨L, z, d, fun h => h0 (by rw [h, map_zero]), hL⟩

/-- A torsion factor from any fibre integral of the free action to cohomological residual fields. -/
theorem isTorsionFactor_of_isFibreIntegral {gf : GaugeFixing P} {c : ResidualBases gf}
    {M : Bool → (ResidualSpace.ofBases c).Res → W.Res → ℝ}
    (hM : IsResidualReduction W (ResidualSpace.ofBases c) M)
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {Ψ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing} {κ κ₀ : LaurentSeries ℂ}
    (h : IsFibreIntegral n P.aPart W.deg (ResidualSpace.ofBases c).deg (componentMatrix ι M) L
      (exp W.residualAction) Ψ κ₀) (hκ : IsTorsionFactor c (Fintype.card ι) (κ * κ₀)) :
    W.IsTorsionFactor ι κ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact ⟨gf, c, M, Ψ, κ₀, hM, ⟨L, h⟩, hκ⟩

omit [Fintype ι] in
/-- Cohomological residual fields have no free action. -/
theorem exponential_residualAction_ofBases {gf : GaugeFixing P} (c : ResidualBases gf) :
    exponential _ (residualAction_nil (ι := ι) (ResidualSpace.ofBases c)) = one := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  rw [exponential_eq_exp, show (ResidualSpace.ofBases c).residualAction = 0 from
    funext fun l => residualAction_ofBases_eq_zero c l, exp_zero']

/-- **The half-density whose pushforwards to cohomological residual fields are `T_M`**, for fields
with one component, is the torsion factor. -/
theorem forall_isPushforward_iff {T : LaurentPolynomial ℂ} [hd₁ : DecidableEq Unit] :
    (∀ (gf : GaugeFixing P) (c : ResidualBases gf)
      (M : Bool → (ResidualSpace.ofBases c).Res → W.Res → ℝ)
      (L : Submodule ℝ (Bool × Unit × W.Res → ℝ))
      (Φ : List ((ResidualSpace.ofBases c).fields Unit).Point → StateRing),
      W.IsPushforward (ResidualSpace.ofBases c) M L
          (PowerSeries.C T • exponential _ (residualAction_nil W)) Φ →
        ∃ z e, IsTorsionMonomial c.basisA (HahnSeries.single e z) ∧
          Φ = PowerSeries.C (hbarMonomial z e) • one) ↔
    ∃ z e, T = hbarMonomial z e ∧ W.IsTorsionFactor Unit (HahnSeries.single e z) := by
  constructor
  · intro h
    obtain ⟨gf⟩ := nonempty_gaugeFixing P
    obtain ⟨c⟩ := nonempty_residualBases gf
    obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases W c
    obtain ⟨L, z₀, d₀, hz₀, hL⟩ := exists_isFibreIntegral (ι := Unit) hM
    have hL' := hL.smul T
    rw [← exponential_eq_exp (residualAction_nil W),
      ← exponential_eq_exp (residualAction_nil (ResidualSpace.ofBases c)),
      exponential_residualAction_ofBases] at hL'
    have hmem : exponential _ (residualAction_nil (ι := Unit) W) ∈
        formalFunctions (W.fields Unit) StateRing := by
      rw [exponential_eq_exp]
      exact exp_mem (residualAction_mem W)
    obtain ⟨z, e, hT, h1⟩ := h gf c M L _
      (isPushforward_iff.2 ⟨hM, Submodule.smul_mem _ _ hmem, _, z₀, d₀, hL', rfl⟩)
    have h2 := congrFun
      (congrArg ((PowerSeries.C (hbarMonomial z₀⁻¹ (-d₀)) : StateRing) • ·) h1) []
    rw [monomial_smul_cancel hz₀, monomial_smul_smul] at h2
    refine ⟨z * z₀⁻¹, e + -d₀, PowerSeries.C_injective (by simpa [one] using h2),
      isTorsionFactor_of_isFibreIntegral hM hL (isTorsionFactor_iff.2 ⟨_, hT, ?_⟩)⟩
    rw [HahnSeries.single_mul_single, inv_mul_cancel_right₀ hz₀, neg_add_cancel_right,
      Fintype.card_unit, pow_one]
  · rintro ⟨z, e, rfl, hκ⟩ gf c M L Φ hΦ
    obtain ⟨z', e', hκ', rfl⟩ := exists_of_isPushforward hκ hΦ
    obtain ⟨T, hT, hκ'⟩ := isTorsionFactor_iff.1 ((isTorsionFactor_ofBases_iff Unit).1 hκ')
    refine ⟨z', e', ?_, ?_⟩
    · rwa [hκ', Fintype.card_unit, pow_one]
    · rw [exponential_residualAction_ofBases]

end Supplements.ResidualTorsion
