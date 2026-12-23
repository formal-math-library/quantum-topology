/-
The constant terms of states, of their pushforwards and of their pairings along a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Bounds
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Constant

/-!
# The constant terms of states and of their pushforwards

At order zero in the vertices the only graph without variables is the empty one.  So the constant
term of a state is there its torsion factor, and that of a pushforward the torsion factor of the
space of residual fields it lives on.  In particular it is not zero, and neither is that of the
pairing of two of them along a seam.

## Main results

* `FieldTheoryResults.BVBFV.exists_coeff_zero_nil_of_isState`
* `FieldTheoryResults.BVBFV.exists_coeff_zero_nil_of_isPushforward`
* `BVBFV.IsSeriesSeamPairing.coeff_zero_nil_ne_zero`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV ResidualSpace Supplements.ResidualTorsion

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type}

/-- Without vertices the Feynman series vanishes on residual variables alone. -/
theorem vanishesBeyond_feynmanState (V : Interaction n P.M ι) :
    QuantisationTheory.BVBFV.VanishesBeyond 0 0 1
      (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) := by
  intro res k hres hk hlen j hj
  obtain rfl : j = 0 := Nat.le_zero.1 hj
  obtain rfl : k = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    have h0 := List.sum_eq_zero_iff.1 (Nat.le_zero.1 hk) _ (List.mem_map_of_mem hx)
    rcases x with ⟨y | ⟨b, I, q⟩, v⟩
    · exact one_ne_zero h0
    · exact I.2 (List.length_eq_zero_iff.1 h0)
  rw [List.append_nil, map_zero]
  exact coeff_zero_eq_zero_of_residual _ _ (List.length_pos_iff.1 hlen) hres

variable [Fintype ι]

/-- Contractions keep the constant term of the Feynman series without vertices. -/
theorem coeff_zero_contractionExp_nil (V : Interaction n P.M ι)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) {N : ℕ} (hN : 0 < N) :
    PowerSeries.coeff 0 (contractionExp c N
      (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) []) = 1 := by
  rw [contractionExp, Finset.sum_apply, map_sum, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.2 hN) fun j _ hj => ?_]
  · simp [coeff_zero_feynmanState_empty]
  · have h := (vanishesBeyond_feynmanState (W := W) V).iterate c j
    rw [Nat.sub_eq_zero_of_le (by omega)] at h
    exact ((h.smul _).eq_zero (k := []) le_rfl 0 le_rfl).trans (map_zero _)

/-- The monomial of a torsion factor is not zero. -/
theorem hbarMonomial_ne_zero_of_isTorsionFactor {z : ℂ} {e : ℤ}
    (h : W.IsTorsionFactor ι (HahnSeries.single e z)) : hbarMonomial z e ≠ 0 :=
  ((IsUnit.map _ (isUnit_iff_ne_zero.2 (ne_zero_of_isTorsionFactor h))).mul
    (LaurentPolynomial.isUnit_T e)).ne_zero

variable [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {Ψ : List (W.fields ι).Point → StateRing} {M : Bool → W'.Res → W.Res → ℝ}
  {K : Bool → Submodule ℝ (W.Res → ℝ)} {Φ : List (W'.fields ι).Point → StateRing}

/-- **The constant term of a state** is at order zero its torsion factor. -/
theorem exists_coeff_zero_nil_of_isState (hΨ : W.IsState V Ψ) :
    ∃ z e, W.IsTorsionFactor ι (HahnSeries.single e z) ∧
      PowerSeries.coeff 0 (Ψ []) = hbarMonomial z e := by
  obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 hΨ
  refine ⟨z, e, hz, ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, ResidualSpace.state, mul_nil, exp_nil,
    one_mul, coeff_zero_feynmanState_empty, mul_one]

/-- **The constant term of a pushforward of a state** is at order zero the torsion factor of the
space of residual fields it lives on. -/
theorem exists_coeff_zero_nil_of_isPushforward (hΨ : W.IsState V Ψ)
    (h : W.IsPushforward W' M (componentSubspace ι K) Ψ Φ) :
    ∃ z e, W'.IsTorsionFactor ι (HahnSeries.single e z) ∧
      PowerSeries.coeff 0 (Φ []) = hbarMonomial z e := by
  obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 hΨ
  have hz0 := ne_zero_of_isTorsionFactor hz
  obtain ⟨hM, -, Ψ₀, z₀, d₀, hL, rfl⟩ := isPushforward_iff.1 h
  have hL' := hL.smul (hbarMonomial z⁻¹ (-e))
  rw [monomial_smul_cancel hz0] at hL'
  refine ⟨z * z₀, e + d₀, ?_, ?_⟩
  · rw [← HahnSeries.single_mul_single]
    exact isTorsionFactor_mul_fibreConstant hM hz ⟨_, hL'⟩
  · obtain ⟨⟨c, -, -, hag⟩, -⟩ := exists_contraction_of_isFibreIntegral hM hL'
    obtain ⟨N, hN, hN0⟩ := (((hag true).apply [] 0).and (Filter.eventually_gt_atTop 0)).exists
    have h1 : PowerSeries.coeff 0 (comap (substitutionMap (componentMatrix ι M)) (contractionExp c N
        (feynmanState V.toInteraction W.gaugeData P.orientation P.boundaryOrientation)) []) = 1 :=
      by simp [comap, GradedMap.choices, coeff_zero_contractionExp_nil _ _ hN0]
    rw [mul_nil, exp_nil, one_mul, h1] at hN
    rw [← monomial_smul_cancel hz0 e Ψ₀, smul_comm (PowerSeries.C (hbarMonomial z⁻¹ (-e))),
      monomial_smul_smul, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, hN, mul_one]

/-- The constant term of a state is not zero. -/
theorem coeff_zero_nil_ne_zero_of_isState (hΨ : W.IsState V Ψ) :
    PowerSeries.coeff 0 (Ψ []) ≠ 0 := by
  obtain ⟨z, e, hz, h⟩ := exists_coeff_zero_nil_of_isState hΨ
  exact h ▸ hbarMonomial_ne_zero_of_isTorsionFactor hz

/-- The constant term of a pushforward of a state is not zero. -/
theorem coeff_zero_nil_ne_zero_of_isPushforward (hΨ : W.IsState V Ψ)
    (h : W.IsPushforward W' M (componentSubspace ι K) Ψ Φ) :
    PowerSeries.coeff 0 (Φ []) ≠ 0 := by
  obtain ⟨z, e, hz, h⟩ := exists_coeff_zero_nil_of_isPushforward hΨ h
  exact h ▸ hbarMonomial_ne_zero_of_isTorsionFactor hz

end FieldTheoryResults.BVBFV

namespace BVBFV

variable {n : ℕ} {M M₁ M₂ : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι : Type} [Fintype ι]
  {W₂ : FieldTheoryResults.BVBFV.ResidualSpace M₂} {W₁ : FieldTheoryResults.BVBFV.ResidualSpace M₁}
  {Ψ₂ : List (W₂.fields ι).Point → StateRing} {Ψ₁ : List (W₁.fields ι).Point → StateRing}
  {F : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart (Sum.elim W₂.deg W₁.deg)).Point →
    StateRing} {A : ℕ}

/-- **The constant term of a pairing along a seam is not zero** if those of the factors are not. -/
theorem IsSeriesSeamPairing.coeff_zero_nil_ne_zero (h : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    (hA : QuantisationTheory.BVBFV.HasLetterBound (W := W₂) A Ψ₂)
    (h₂ : PowerSeries.coeff 0 (Ψ₂ []) ≠ 0) (h₁ : PowerSeries.coeff 0 (Ψ₁ []) ≠ 0) :
    PowerSeries.coeff 0 (F []) ≠ 0 := by
  rw [h.coeff_zero_nil fun k hk i p β => hA.coeff_zero_sideVariables hk i β]
  exact mul_ne_zero h₂ h₁

end BVBFV
