import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HeightOne
import Canon.RingTheory.FormalGroup.FormalAModule.RingOfCurves

/-!
# Global Lubin–Tate formal group laws

A formal group law over a Dedekind domain `A` whose logarithm `f` satisfies, at every place `v`, a
functional equation `f(X) - s f(X^{q_v})` with `s` of valuation `-1` and coefficients integral at
`v`, is a global Lubin–Tate formal group law.
-/

noncomputable section

open IsDedekindDomain IsLocalRing
open scoped WithZero

namespace ComplementaryLemmas.FunctionalEquation

/-- Base change of a logarithm. -/
theorem isLogarithm_baseChange {K L : Type*} [CommRing K] [CommRing L] {F : FormalGroup K}
    {f : PowerSeries K} (h : FormalGroup.IsLogarithm F f) (φ : K →+* L) :
    FormalGroup.IsLogarithm (F.map φ) (PowerSeries.map φ f) := by
  obtain ⟨h0, h1, h⟩ := h
  refine ⟨?_, by rw [PowerSeries.coeff_map, h1, map_one], ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  · have h' := congrArg (MvPowerSeries.map φ) h
    rwa [map_add, PowerSeries.map_subst (.of_constantCoeff_zero F.zero_constantCoeff),
      PowerSeries.map_subst (PowerSeries.HasSubst.X 0),
      PowerSeries.map_subst (PowerSeries.HasSubst.X 1), MvPowerSeries.map_X,
      MvPowerSeries.map_X] at h'

variable {A : Type*} [CommRing A] [IsDedekindDomain A] {K : Type*} [Field K] [Algebra A K]
  [IsFractionRing A K] (v : HeightOneSpectrum A)

variable (K) in
/-- The residue field of the completion at `v` is `A/P_v`. -/
theorem nonempty_quotient_equiv_residueField_completion :
    Nonempty (A ⧸ v.asIdeal ≃+* ResidueField (v.adicCompletionIntegers K)) := by
  refine nonempty_quotient_equiv_residueField (algebraMap A (v.adicCompletionIntegers K))
    (fun a ↦ ?_) fun x ↦ ?_
  · rw [← v.valuation_lt_one_iff_mem (K := K), ← v.valuedAdicCompletion_eq_valuation]
    exact (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).mem_maximalIdeal_iff
  · obtain ⟨k, hk⟩ := (HeightOneSpectrum.denseRange_algebraMap K v).mem_nhds
      (Valued.mem_nhds.2 ⟨1, subset_rfl⟩ : _ ∈ nhds (x : v.adicCompletion K))
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, Units.val_one, map_one] at hk
    have hk1 : v.valuation K k ≤ 1 := by
      rw [← v.valuedAdicCompletion_eq_valuation', ← sub_add_cancel (k : v.adicCompletion K) x]
      exact Valuation.map_add_le _ hk.le x.2
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hk1 1
    refine ⟨a, (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).mem_maximalIdeal_iff.2 ?_⟩
    have ha' : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap A K a - k)) < 1 :=
      (v.valuedAdicCompletion_eq_valuation' _).trans_lt ha
    rw [map_sub] at ha'
    have h := Valuation.map_add_lt _ ha' hk
    rwa [sub_add_sub_cancel] at h

/-- A formal group law over `A` whose logarithm satisfies a functional equation at every place of
`A` is a global Lubin–Tate formal group law. -/
theorem isGlobalLubinTate_of_valuation {f : PowerSeries K}
    (hfin : ∀ v : HeightOneSpectrum A, Finite (A ⧸ v.asIdeal))
    (h : ∀ v : HeightOneSpectrum A, ∃ s : K, v.valuation K s = WithZero.exp 1 ∧
      ∀ n, v.valuation K (PowerSeries.coeff n f - s * if Nat.card (A ⧸ v.asIdeal) ∣ n then
        PowerSeries.coeff (n / Nat.card (A ⧸ v.asIdeal)) f else 0) ≤ 1) {F : FormalGroup.FGL A}
    (hF : FormalGroup.IsLogarithm (F.toFormalGroup.map (algebraMap A K)) f) :
    F.IsGlobalLubinTate K := by
  intro v
  obtain ⟨s, hs, hf⟩ := h v
  obtain ⟨ε⟩ := nonempty_quotient_equiv_residueField_completion K v
  have := hfin v
  have : Finite (ResidueField (v.adicCompletionIntegers K)) := .of_equiv _ ε.toEquiv
  have hq : Nat.card (ResidueField (v.adicCompletionIntegers K)) = Nat.card (A ⧸ v.asIdeal) :=
    (Nat.card_congr ε.toEquiv).symm
  have hv (x : K) : Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
    v.valuedAdicCompletion_eq_valuation' x
  have hs1 (a) (ha : a ∈ maximalIdeal (v.adicCompletionIntegers K)) :
      algebraMap K (v.adicCompletion K) s * a ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, hv, hs]
    exact exp_one_mul_le_one
      ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).mem_maximalIdeal_iff.1 ha)
  have hs2 : algebraMap K (v.adicCompletion K) s ∉ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.notMem_adicCompletionIntegers, hv, hs]
    exact WithZero.exp_lt_exp.2 one_pos
  have hf' (n : ℕ) : PowerSeries.coeff n (PowerSeries.map (algebraMap K (v.adicCompletion K)) f) -
      algebraMap K (v.adicCompletion K) s *
        (if Nat.card (ResidueField (v.adicCompletionIntegers K)) ∣ n then
          PowerSeries.coeff (n / Nat.card (ResidueField (v.adicCompletionIntegers K)))
            (PowerSeries.map (algebraMap K (v.adicCompletion K)) f) else 0) ∈
      v.adicCompletionIntegers K := by
    have := hf n
    rw [← hv, map_sub, map_mul, apply_ite (algebraMap K (v.adicCompletion K)), map_zero] at this
    rwa [hq, PowerSeries.coeff_map, PowerSeries.coeff_map]
  have hF' : FormalGroup.IsLogarithm (((FormalGroup.FGL.baseChange
      (algebraMap A (v.adicCompletionIntegers K))).obj F).toFormalGroup.map
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)))
      (PowerSeries.map (algebraMap K (v.adicCompletion K)) f) := by
    have := isLogarithm_baseChange hF (algebraMap K (v.adicCompletion K))
    exact this
  obtain ⟨M, hM, -, hht⟩ := exists_formalAModule_aHeight_eq_one hs1 hs2 hf' hF'
  exact ⟨M, hM, hht⟩

end ComplementaryLemmas.FunctionalEquation
