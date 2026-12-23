/-
The formulas of the Weil representation imply the rule for right translations.
-/
import Canon.Lemmas.ComplementaryLemmas.Weil.Uniqueness
import Canon.NumberTheory.Automorphic.JacquetLanglands.Measure

/-!
# The Weil representation and right translations

Let `K` be an algebra with involution over a local field `F`, and let `SL(2, F)` act on `S(K)`
through the formulas of Weil. The right translation by a unit `b` of `K` carries the operator of `g`
to the operator of `diag(a, 1) g diag(a, 1)⁻¹`, where `a` is the norm of `b`.

## Main results

* `ComplementaryLemmas.Weil.isCovariant_of_apply`
-/

open MeasureTheory Matrix WeilRep

noncomputable section

namespace ComplementaryLemmas.Weil

variable {F K : Type*} [Field F] [Ring K]

/-- The reduced trace satisfies `τ(xy) = τ(yx)`. -/
theorem trace_mul_comm_of_standardInvolution [Algebra F K] (ι : Algebra.StandardInvolution F K)
    (x y : K) : ι.trace (x * y) = ι.trace (y * x) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · rw [Subsingleton.elim (x * y) (y * x)]
  refine (algebraMap F K).injective ?_
  have hx := eq_sub_of_add_eq (ι.add_conj x)
  have hy := eq_sub_of_add_eq (ι.add_conj y)
  have h1 : x * y - y * x = ι.conj x * ι.conj y - ι.conj y * ι.conj x := by
    conv_lhs => rw [hx, hy]
    rw [sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub,
      Algebra.commutes (ι.trace x) (algebraMap F K (ι.trace y)),
      Algebra.commutes (ι.trace x) (ι.conj y), Algebra.commutes (ι.trace y) (ι.conj x)]
    abel
  rw [← ι.add_conj, ← ι.add_conj, ι.conj_mul, ι.conj_mul, ← sub_eq_zero]
  rw [← sub_eq_zero] at h1
  rw [← h1]
  abel

variable [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [SecondCountableTopology K]

/-- Right multiplication by a unit multiplies the integrals for a Haar measure by a constant. -/
theorem exists_integral_mul_right_eq (μ : Measure K) [μ.IsAddHaarMeasure] (b : Kˣ) :
    ∃ m : ℂ, ∀ f : K → ℂ, ∫ y, f (y * b) ∂μ = m * ∫ y, f y ∂μ := by
  let e : K ≃ₜ+ K := ContinuousAddEquiv.mulRight b
  have he : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  refine ⟨((μ.map e).addHaarScalarFactor μ : ℝ), fun f => ?_⟩
  have h1 : ∫ y, f (e y) ∂μ = ∫ y, f y ∂(μ.map e) :=
    (e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map f).symm
  refine h1.trans ?_
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) μ]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

variable [Algebra F K] {ι : Algebra.StandardInvolution F K} {ψ : AddChar F Circle}

/-- **The rule for right translations**: a representation of `SL(2, F)` on `S(K)` with the formulas
of Weil satisfies it. -/
theorem isCovariant_of_apply
    {r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K)} {χ : Fˣ → ℂ}
    (ht : ∀ a (Φ : schwartzBruhat K) x, (r (torus a) Φ : K → ℂ) x =
      χ a * (Φ : K → ℂ) (algebraMap F K a * x))
    (hu : ∀ z (Φ : schwartzBruhat K) x, (r (upper z) Φ : K → ℂ) x =
      ψ (z * ι.norm x) * (Φ : K → ℂ) x) {γ : ℂ}
    (hw : ∀ (Φ : schwartzBruhat K) x, (r (weyl F) Φ : K → ℂ) x =
      γ * fourierTransform ψ ι.trace (selfDualMeasure ψ ι.trace) Φ (ι.conj x)) :
    IsCovariant ι.norm r := by
  have hb (b : Kˣ) : ∃ m : ℂ, ∀ f : K → ℂ, ∫ y, f (y * b) ∂(selfDualMeasure ψ ι.trace) =
      m * ∫ y, f y ∂(selfDualMeasure ψ ι.trace) := by
    rw [selfDualMeasure]
    split_ifs with h
    · have := h.choose_spec.1
      exact exists_integral_mul_right_eq _ b
    · exact ⟨0, fun f => by simp⟩
  choose m hm using hb
  refine commutation_of_weyl_eq_smul (ν := Units.map ι.norm)
    (c := fun b => χ (Units.map ι.norm b) * m b) (fun b z => ?_) fun b => ?_
  · ext Φ x
    change (r (upper z) Φ : K → ℂ) (x * b) = (r (upper _) (rightTranslation b Φ) : K → ℂ) x
    rw [hu, hu]
    have h1 : z * ι.norm (x * b) = Units.map ι.norm b * z * ι.norm x := by
      rw [map_mul, Units.coe_map]
      change _ = ι.norm b * z * ι.norm x
      ring
    rw [h1]
    rfl
  · ext Φ x
    have h1 : ∀ y, ι.trace (ι.conj (x * b) * (y * b)) =
        ι.trace (ι.conj (algebraMap F K (ι.norm b) * x) * y) := fun y => by
      rw [← mul_assoc, trace_mul_comm_of_standardInvolution, ι.conj_mul, ← mul_assoc, ← mul_assoc,
        ι.mul_conj, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    have h2 := hm b fun y => (Φ : K → ℂ) y * (traceChar ψ ι.trace (ι.conj (x * b) * y) : ℂ)
    change (r (torus _) (r (weyl F) (rightTranslation b Φ)) : K → ℂ) x =
      _ * (r (weyl F) Φ : K → ℂ) (x * b)
    rw [ht, hw, hw, fourierTransform, fourierTransform, mul_assoc, mul_left_comm (m b), ← h2]
    congr 2
    refine integral_congr_ae (.of_forall fun y => ?_)
    change (Φ : K → ℂ) (y * b) * (ψ (ι.trace (ι.conj (algebraMap F K (ι.norm b) * x) * y)) : ℂ) =
      (Φ : K → ℂ) (y * b) * (ψ (ι.trace (ι.conj (x * b) * (y * b))) : ℂ)
    rw [h1]

end ComplementaryLemmas.Weil

end
