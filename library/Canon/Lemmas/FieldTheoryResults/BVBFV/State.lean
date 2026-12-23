/-
The states on spaces of residual fields in the words of the Feynman series and torsion factors.
-/
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.QuantisationTheory.BVBFV.FormalState
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphConvergence
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.TorsionMonomial
import Canon.FieldTheoryResults.BVBFV.State
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.States
import Canon.Lemmas.FieldTheoryResults.BVBFV.Torsion.Pushforward

/-!
# States as Feynman series times torsion factors

The torsion half-density of a space of residual fields is its torsion factor, and the state is this
factor times the Feynman series.  Its values with the vertex variable set to one and its
pushforwards are those of the Feynman series times the factor.

## Main results

* `FieldTheoryResults.BVBFV.hasTorsion_iff`, `FieldTheoryResults.BVBFV.isState_iff`, `FieldTheoryResults.BVBFV.exists_isState`
* `FieldTheoryResults.BVBFV.isSummedState_iff`, `FieldTheoryResults.BVBFV.isPushforwardState_iff`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV ResidualSpace Supplements.ResidualTorsion

section Monomials

variable {G : GradedSpace.{0}}

/-- A monomial as a Laurent series. -/
theorem laurentHom_hbarMonomial (z : ℂ) (e : ℤ) :
    laurentHom (hbarMonomial z e) = HahnSeries.single e z := by
  ext i
  show (hbarMonomial z e).coeff i = _
  rw [coeff_hbarMonomial, HahnSeries.coeff_single]
  congr

/-- The value at one of a multiple by a monomial. -/
theorem IsValueAtOne.monomial_smul {F : List G.Point → StateRing}
    {f : List G.Point → LaurentSeries ℂ} (h : IsValueAtOne F f) (z : ℂ) (e : ℤ) :
    IsValueAtOne ((PowerSeries.C (hbarMonomial z e) : StateRing) • F)
      (HahnSeries.single e z • f) := fun l k => by
  have h1 := coeff_finsum_C_mul (hbarMonomial z e) (fun k => (h l k).1) (fun k => (h l k).2) k
  rwa [laurentHom_hbarMonomial] at h1

/-- The powers of a monomial. -/
theorem hbarMonomial_pow (z : ℂ) (e : ℤ) (N : ℕ) :
    hbarMonomial z e ^ N = hbarMonomial (z ^ N) (N * e) := by
  simp [hbarMonomial, mul_pow, LaurentPolynomial.T_pow]

end Monomials

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- The free action of the residual fields. -/
theorem freeAction_eq [DecidableEq ι] (W : ResidualSpace P) :
    W.freeAction ι = W.residualAction := by
  funext l
  rcases l with _ | ⟨⟨x | x, v⟩, _ | ⟨⟨y | y, w⟩, _ | ⟨z, l⟩⟩⟩ <;> rfl

omit [Fintype ι] in
/-- The exponential of the free action. -/
theorem exponential_freeAction [DecidableEq ι] (W : ResidualSpace P) :
    exponential _ (W.freeAction_nil ι) = exp W.residualAction := by
  rw [exponential_eq_exp, freeAction_eq]

/-- **The torsion half-density is the torsion factor** for fields with one component. -/
theorem hasTorsion_iff {T : LaurentPolynomial ℂ} : W.HasTorsion T ↔
    ∃ z e, T = hbarMonomial z e ∧ W.IsTorsionFactor Unit (HahnSeries.single e z) := by
  rw [← forall_isPushforward_iff, exponential_eq_exp, ← exponential_freeAction]
  rfl

variable [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **The state is the Feynman series times the torsion factor.** -/
theorem isState_iff {Ψ : List (W.fields ι).Point → StateRing} :
    W.IsState V Ψ ↔ ∃ z e, W.IsTorsionFactor ι (HahnSeries.single e z) ∧
      Ψ = PowerSeries.C (hbarMonomial z e) • W.state V.toInteraction := by
  have h : mul (exponential _ (W.freeAction_nil ι)) (W.graphSum V) = W.state V.toInteraction := by
    rw [exponential_freeAction, graphSum_eq_feynmanState]
    rfl
  unfold ResidualSpace.IsState
  rw [h]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨z, e, rfl, hκ⟩ := hasTorsion_iff.1 hT
    refine ⟨_, _, isTorsionFactor_iff_pow.2 ⟨_, hκ, ?_⟩, by rw [hbarMonomial_pow]⟩
    rw [HahnSeries.single_pow, nsmul_eq_mul]
  · rintro ⟨z, e, hκ, rfl⟩
    obtain ⟨κ₁, hκ₁, h₁⟩ := isTorsionFactor_iff_pow.1 hκ
    obtain ⟨e₁, z₁, hz₁, rfl⟩ := exists_eq_single hκ₁
    rw [HahnSeries.single_pow, nsmul_eq_mul] at h₁
    obtain ⟨rfl, rfl⟩ := (single_eq_single_iff (pow_ne_zero _ hz₁)).1 h₁
    exact ⟨_, hasTorsion_iff.2 ⟨z₁, e₁, rfl, hκ₁⟩, by rw [hbarMonomial_pow]⟩

/-- **There is a state**, if the torsion exists in all bases. -/
theorem exists_isState (htorsion : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)),
    ∃ t, IsRelativeTorsion P h t) (gf : GaugeFixing P) : ∃ Ψ, W.IsState V Ψ := by
  obtain ⟨κ, hκ⟩ := exists_isTorsionFactor htorsion W gf ι
  obtain ⟨e, z, -, rfl⟩ := exists_eq_single hκ
  exact ⟨_, isState_iff.2 ⟨z, e, hκ, rfl⟩⟩

/-- **The state with the vertex variable set to one.** -/
theorem isSummedState_iff {ψ : List (W.fields ι).Point → LaurentSeries ℂ} :
    W.IsSummedState V ψ ↔ IsNormalisedState V.toInteraction W ψ := by
  constructor
  · rintro ⟨Ψ, hΨ, h⟩
    obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 hΨ
    have hz0 := ne_zero_of_isTorsionFactor hz
    refine ⟨_, HahnSeries.single (-e) z⁻¹ • ψ, hz, ?_, ?_⟩
    · have := h.monomial_smul z⁻¹ (-e)
      rwa [monomial_smul_cancel hz0] at this
    · rw [smul_smul, HahnSeries.single_mul_single, mul_inv_cancel₀ hz0, add_neg_cancel,
        HahnSeries.single_zero_one, one_smul]
  · rintro ⟨κ, f, hκ, hf, rfl⟩
    obtain ⟨e, z, hz, rfl⟩ := exists_eq_single hκ
    exact ⟨_, isState_iff.2 ⟨z, e, hκ, rfl⟩, hf.monomial_smul z e⟩

/-- **The pushforward of the state.** -/
theorem isPushforwardState_iff {M : Bool → W'.Res → W.Res → ℝ}
    {φ : List (W'.fields ι).Point → LaurentSeries ℂ} :
    (∃ L, W.IsPushforwardState V W' M L φ) ↔
      FieldTheoryResults.BVBFV.IsPushforwardState V.toInteraction W W' M φ := by
  constructor
  · rintro ⟨L, Ψ, Φ, hΨ, ⟨hM, h⟩, hφ⟩
    obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 hΨ
    obtain ⟨-, -, Ψ₀, z₀, d₀, hL, rfl⟩ := isSeriesPushforward_iff.1 h
    have hz0 := ne_zero_of_isTorsionFactor hz
    have hz₀ : z₀ ≠ 0 := by
      rintro rfl
      refine fibreConstant_ne_zero (fun x y hy => ?_) ⟨L, hL⟩ (map_zero _)
      rw [componentMatrix_eq]
      exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y hy
    obtain ⟨L', hL'⟩ := GluedState.isFibreIntegral_smul ⟨L, hL⟩ (hbarMonomial z⁻¹ (-e))
    rw [monomial_smul_cancel hz0] at hL'
    have hf := (hφ.monomial_smul z₀⁻¹ (-d₀)).monomial_smul z⁻¹ (-e)
    rw [monomial_smul_cancel hz₀] at hf
    refine ⟨_, _, _, _, hM, hz, ⟨L', hL'⟩, hf, ?_⟩
    simp only [smul_smul, HahnSeries.single_mul_single]
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hz0, mul_inv_cancel₀ hz₀, one_mul, add_add_add_comm,
      add_neg_cancel, add_neg_cancel, add_zero, HahnSeries.single_zero_one, one_smul]
  · rintro ⟨κ, κ₀, Ψ₀, f, hM, hκ, ⟨L, hL⟩, hf, rfl⟩
    obtain ⟨e, z, hz, rfl⟩ := exists_eq_single hκ
    obtain ⟨d₀, z₀, rfl⟩ : ∃ d₀ z₀, κ₀ = HahnSeries.single d₀ z₀ := by
      obtain ⟨m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hL
      exact ⟨_, _, h⟩
    obtain ⟨L', hL'⟩ := GluedState.isFibreIntegral_smul ⟨L, hL⟩ (hbarMonomial z e)
    refine ⟨L', _, _, isState_iff.2 ⟨z, e, hκ, rfl⟩, ⟨hM,
      isSeriesPushforward_iff.2 ⟨Submodule.smul_mem _ _ (state_mem_formalFunctionals _ W),
        isSymplecticEmbedding_componentMatrix hM, _, z₀, d₀, hL', rfl⟩⟩, ?_⟩
    rw [mul_comm (HahnSeries.single e z), mul_smul]
    exact (hf.monomial_smul z e).monomial_smul z₀ d₀

end FieldTheoryResults.BVBFV
