import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LogarithmDescent
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.OneVariable
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.ResidueData
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# Formal group laws over a Dedekind domain with local functional equations

Let `A` be a Dedekind domain with finite residue fields, of `q_v` elements, and with field of
fractions `K`, and let `f(X) ≡ X` modulo degree `2` be a series over `K`. If for every place `v`
there is an `s` of valuation `-1` at `v` such that the coefficients of `f(X) - s f(X^{q_v})` are
integral at `v`, then `f` is the logarithm of a formal group law over `A`.
-/

noncomputable section

open IsDedekindDomain IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

variable {A : Type*} [CommRing A] [IsDedekindDomain A] {K : Type*} [Field K] [Algebra A K]
  [IsFractionRing A K] (v : HeightOneSpectrum A)

variable (K) in
/-- The residue field of the valuation ring of `v` is `A/P_v`. -/
theorem nonempty_quotient_equiv_residueField_valuation :
    Nonempty (A ⧸ v.asIdeal ≃+* ResidueField (v.valuation K).valuationSubring) := by
  let φ : A →+* (v.valuation K).valuationSubring :=
    (algebraMap A K).codRestrict (v.valuation K).valuationSubring fun a ↦ v.valuation_le_one a
  refine nonempty_quotient_equiv_residueField φ (fun a ↦ ?_) fun x ↦ ?_
  · rw [Valuation.mem_maximalIdeal_iff, ← v.valuation_lt_one_iff_mem (K := K)]
    rfl
  · obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer x.2 1
    exact ⟨a, (v.valuation K).mem_maximalIdeal_iff.2 ha⟩

/-- If `f(X) ≡ X` modulo degree `2` satisfies a functional equation at every place of `A`, then it
is the logarithm of a formal group law over `A`. -/
theorem exists_fgl_isLogarithm_of_valuation {f : PowerSeries K} (h0 : f.constantCoeff = 0)
    (h1 : PowerSeries.coeff 1 f = 1) (hfin : ∀ v : HeightOneSpectrum A, Finite (A ⧸ v.asIdeal))
    (h : ∀ v : HeightOneSpectrum A, ∃ s : K, v.valuation K s = WithZero.exp 1 ∧
      ∀ n, v.valuation K (PowerSeries.coeff n f - s * if Nat.card (A ⧸ v.asIdeal) ∣ n then
        PowerSeries.coeff (n / Nat.card (A ⧸ v.asIdeal)) f else 0) ≤ 1) :
    ∃ F : FormalGroup.FGL A, FormalGroup.IsLogarithm (F.toFormalGroup.map (algebraMap A K)) f := by
  refine exists_fgl_isLogarithm (FaithfulSMul.algebraMap_injective A K) h0 h1 fun F hF hFf e ↦ ?_
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun v ↦ ?_
  obtain ⟨s, hs, hf⟩ := h v
  obtain ⟨ε⟩ := nonempty_quotient_equiv_residueField_valuation K v
  have := hfin v
  have : Finite (ResidueField (v.valuation K).valuationSubring) := .of_equiv _ ε.toEquiv
  have hq : (residueData (v.valuation K).valuationSubring K).q = Nat.card (A ⧸ v.asIdeal) :=
    (Nat.card_congr ε.toEquiv).symm
  have hs' (a) (ha : a ∈ maximalIdeal (v.valuation K).valuationSubring) :
      s * algebraMap _ K a ∈ (algebraMap (v.valuation K).valuationSubring K).range := by
    rw [Valuation.mem_maximalIdeal_iff] at ha
    refine ⟨⟨s * a, ?_⟩, rfl⟩
    rw [Valuation.mem_valuationSubring_iff, map_mul, hs]
    exact exp_one_mul_le_one ha
  have hf' : IsOfType (residueData (v.valuation K).valuationSubring K) (singleType s)
      fun _ : Unit ↦ f := isOfType_singleType h0 fun n ↦ by
    rw [hq]
    exact ⟨⟨_, hf n⟩, rfl⟩
  obtain ⟨x, hx⟩ := coeff_mem_of_subst_eq_add h0 h1 hs' hf' hF hFf e
  exact hx ▸ x.2

end ComplementaryLemmas.FunctionalEquation
