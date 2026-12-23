/-
The torsion factors of a glued state.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Scaling
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.SeamConstant

/-!
# The torsion factors of a glued state

The states of the pieces are torsion factors times sums over graphs.  A glued state of them is the
torsion factor of the whole times a pushforward of the pairing of the sums over graphs.

## Main results

* `QuantisationTheory.BVBFV.isResidualPushforward_of_fibreIntegral`: a fibre integral along an
  identification of the residual fields is a pushforward.
* `QuantisationTheory.BVBFV.exists_pushforward_of_fibreIntegral`: **the torsion factors of the
  pieces.**
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- A product of monomials as one of them. -/
theorem constantCoefficient_mul_mul (z z' z'' : ℂ) (e e' e'' : ℤ) :
    constantCoefficient z e * constantCoefficient z' e' * constantCoefficient z'' e'' =
      constantCoefficient (z * z' * z'') (e + e' + e'') := by
  simp only [constantCoefficient, hbarMonomial, ← map_mul]
  refine congrArg _ ?_
  simp only [map_mul, LaurentPolynomial.T_add]
  ring

/-- Equal monomials give equal constants. -/
theorem constantCoefficient_eq_of_single_eq {z z' : ℂ} {e e' : ℤ}
    (h : HahnSeries.single e z = HahnSeries.single e' z') :
    constantCoefficient z e = constantCoefficient z' e' := by
  rcases eq_or_ne e e' with rfl | hne
  · rw [HahnSeries.single_injective _ h]
  · obtain rfl : z = 0 := by
      simpa [HahnSeries.coeff_single_of_ne hne] using
        congrArg (fun s : LaurentSeries ℂ => s.coeff e) h
    obtain rfl : z' = 0 := by
      simpa using (congrArg (fun s : LaurentSeries ℂ => s.coeff e') h).symm
    simp [constantCoefficient, hbarMonomial]

/-- The factor of a normalised state is not zero. -/
theorem ne_zero_of_isTorsionFactor_single {P : PolarisedManifold n} {gf : GaugeFixing P}
    {c : ResidualBases gf} {N : ℕ} {e : ℤ} {z : ℂ}
    (h : FieldTheoryResults.BVBFV.IsTorsionFactor c N (HahnSeries.single e z)) : z ≠ 0 := by
  rintro rfl
  obtain ⟨k, b, t, -, ht, hk⟩ := h
  rw [map_zero] at hk
  exact HahnSeries.single_ne_zero (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero ((Complex.cpow_ne_zero_iff).2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity))))
      ((Complex.cpow_ne_zero_iff).2 (Or.inl (by simp))))
    (Complex.ofReal_ne_zero.2 ht.pos.ne'))) hk.symm

section Seam

variable {A B C : PolarisedManifold n} (G : BoundaryGluing A B C) {g₁ : GaugeFixing A}
  {g₂ : GaugeFixing B} (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂) {g : GaugeFixing C}
  (c : ResidualBases g) {ι : Type} [Fintype ι]

/-- **A fibre integral along an identification of the residual fields is a pushforward.** -/
theorem isResidualPushforward_of_fibreIntegral {b₁ b₂ b Φ} (hb₁ : IsResidualPairing A b₁)
    (hb₂ : IsResidualPairing B b₂) (hb : IsResidualPairing C b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n C.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ κ) :
    IsResidualPushforward G c₁ c₂ c F Ψ₀ := by
  obtain ⟨_, m, de, e, f, σ, q, r, -, h1, h2, h3, h4, -, -, h5, h6, h7, h8, h9, h10, -⟩ := h
  have hL : fibreMap n C.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg de e
      (identificationMatrix c₁ c₂ c ι Φ) =
        reductionMap G c₁ c₂ c ι de e (identificationMatrix c₁ c₂ c ι Φ) := by
    unfold fibreMap reductionMap
    congr 1
    funext a
    rcases a with (x | a) | r <;> simp only [] <;> congr
  rw [hL] at h9
  exact ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, q, r, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10⟩

variable {c₁ c₂ c}

/-- **The torsion factors of the pieces** and the Gaussian factor of the fibre integral give that of
the whole: the fibre integral of the pairing of the states is the torsion factor times a pushforward
of the pairing of the sums over graphs. -/
theorem exists_pushforward_of_fibreIntegral (hn : n ≠ 0) {V₁ : Interaction n A.M ι}
    {V₂ : Interaction n B.M ι} {e₁ e₂ e₀ e : ℤ} {z₁ z₂ z₀ z : ℂ}
    (h₁ : IsTorsionFactor c₁ (Fintype.card ι) (HahnSeries.single e₁ z₁))
    (h₂ : IsTorsionFactor c₂ (Fintype.card ι) (HahnSeries.single e₂ z₂))
    (h₀ : IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e₀ z₀)) {b₁ b₂ b Φ}
    (hb₁ : IsResidualPairing A b₁) (hb₂ : IsResidualPairing B b₂) (hb : IsResidualPairing C b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G
      (constantCoefficient z₁ e₁ • feynmanState V₁ c₁.gaugeData A.orientation A.boundaryOrientation)
      (constantCoefficient z₂ e₂ • feynmanState V₂ c₂.gaugeData B.orientation B.boundaryOrientation)
      F)
    (h : ∃ L, IsFibreIntegral n C.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι Φ) L F Ψ (HahnSeries.single e z)) :
    ∃ (F₀ : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
      (Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing), IsCompositeSeamPairing G
        (feynmanState V₁ c₁.gaugeData A.orientation A.boundaryOrientation)
        (feynmanState V₂ c₂.gaugeData B.orientation B.boundaryOrientation) F₀ ∧
      IsResidualPushforward G c₁ c₂ c F₀ Ψ₀ ∧
        constantCoefficient z e • Ψ = constantCoefficient z₀ e₀ • Ψ₀ := by
  have hz₁ := ne_zero_of_isTorsionFactor_single h₁
  have hz₂ := ne_zero_of_isTorsionFactor_single h₂
  set a := constantCoefficient z₁⁻¹ (-e₁) * constantCoefficient z₂⁻¹ (-e₂) with hadef
  have hinv : a * (constantCoefficient z₁ e₁ * constantCoefficient z₂ e₂) = 1 := by
    rw [hadef, mul_mul_mul_comm, GluedState.constantCoefficient_inv_mul hz₁,
      GluedState.constantCoefficient_inv_mul hz₂, one_mul]
  have hF₀ := GluedState.isCompositeSeamPairing_smul G hF z₁⁻¹ z₂⁻¹ (-e₁) (-e₂)
  rw [smul_smul, smul_smul, GluedState.constantCoefficient_inv_mul hz₁,
    GluedState.constantCoefficient_inv_mul hz₂, one_smul, one_smul] at hF₀
  obtain ⟨q, hq⟩ : ∃ q, a = (PowerSeries.C q : StateRing) := ⟨_, (map_mul _ _ _).symm⟩
  have h' := GluedState.isFibreIntegral_smul h q
  rw [← hq] at h'
  refine ⟨_, _, hF₀, isResidualPushforward_of_fibreIntegral G c₁ c₂ c hb₁ hb₂ hb hΦ h', ?_⟩
  have ht := GluedState.torsionFactor_mul_of_seamPairing hn hb₁ hb₂ hb hΦ hF₀ h' h₁ h₂ h₀
  rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single] at ht
  refine Eq.trans (congrArg (· • Ψ) ?_) (smul_smul (constantCoefficient z₀ e₀) a Ψ).symm
  rw [← constantCoefficient_eq_of_single_eq ht, ← constantCoefficient_mul_mul]
  linear_combination (-constantCoefficient z e) * hinv

end Seam

end QuantisationTheory.BVBFV
