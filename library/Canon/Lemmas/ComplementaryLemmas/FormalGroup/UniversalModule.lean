import Canon.Lemmas.ComplementaryLemmas.FormalGroup.Integrality
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.MvLogarithmModule
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.PolynomialData
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.ResidueData
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UniversalLogarithm
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The universal formal `A`-module is defined over `A[S]`

Let `A` be a discrete valuation ring with finite residue field of `q` elements, contained in a field
`K`. The law `F^S` and the endomorphisms `ρ^S(a)`, formed over `K[S]`, have their coefficients in
`A[S]`.
-/

noncomputable section

open MvPowerSeries IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K] {π : A} {q : ℕ}

/-- The ingredients over `A[I] ⊂ K[I]`: `σ(X) = X ^ q`, the ideal is that of `𝔪`. -/
abbrev polynomialResidueData (A : Type*) [CommRing A] [IsLocalRing A] [Finite (ResidueField A)]
    (K : Type*) [CommRing K] [Algebra A K] [FaithfulSMul A K] (I : Type*) :
    FunctionalEquationData (MvPolynomial I A) (MvPolynomial I K) :=
  mvPolynomialData (residueData A K) I

/-- The endomorphism of `polynomialResidueData`. -/
theorem σ_polynomialResidueData (hcard : Nat.card (ResidueField A) = q) (I : Type*) :
    (polynomialResidueData A K I).σ = (MvPolynomial.expand q).toRingHom := by
  subst hcard
  refine RingHom.ext fun f ↦ ?_
  change MvPolynomial.map (RingHom.id K) _ = _
  rw [MvPolynomial.map_id]
  rfl

/-- The image of `a ∈ A ⊂ A[I]` in `K[I]`. -/
theorem algebraMap_C {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {I : Type*} (a : A) :
    algebraMap (MvPolynomial I A) (MvPolynomial I K) (MvPolynomial.C a) =
      algebraMap A (MvPolynomial I K) a := by
  rw [algebraMap_mvPolynomial, MvPolynomial.map_C]
  rfl

/-- The endomorphism of `polynomialResidueData` fixes `A`. -/
theorem σ_C (I : Type*) (a : A) :
    (polynomialResidueData A K I).σ (algebraMap (MvPolynomial I A) _ (MvPolynomial.C a)) =
      algebraMap (MvPolynomial I A) _ (MvPolynomial.C a) := by
  rw [σ_polynomialResidueData K rfl, algebraMap_mvPolynomial, MvPolynomial.map_C]
  exact MvPolynomial.expand_C _ _

/-- `π⁻¹ v 𝔪 A[I] ⊂ A[I]` for `v ∈ A[I]`. -/
theorem C_inv_mul_mul_mem (hπ : Irreducible π) {I : Type*} {v : MvPolynomial I K}
    (hv : v ∈ (algebraMap (MvPolynomial I A) (MvPolynomial I K)).range) {a : MvPolynomial I A}
    (ha : a ∈ (polynomialResidueData A K I).𝔞) :
    MvPolynomial.C (algebraMap A K π)⁻¹ * v * algebraMap _ (MvPolynomial I K) a ∈
      (algebraMap (MvPolynomial I A) (MvPolynomial I K)).range := by
  have hπ0 : algebraMap A K π ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact hπ.ne_zero
  rw [mul_right_comm]
  refine mul_mem (mem_range_algebraMap_iff.2 fun n ↦ ?_) hv
  have h := MvPolynomial.mem_map_C_iff.1 ha n
  change _ ∈ maximalIdeal A at h
  rw [hπ.maximalIdeal_eq] at h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 h
  rw [MvPolynomial.coeff_C_mul, algebraMap_mvPolynomial, MvPolynomial.coeff_map, hb, map_mul,
    inv_mul_cancel_left₀ hπ0]
  exact ⟨b, rfl⟩

variable (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q) (m : ℕ)

include hπ in
/-- `π⁻¹ S_{qⁱ} 𝔪 A[S] ⊂ A[S]`. -/
theorem sharpType_mul_mem (i : ℕ+) (j k : Fin m) (a : MvPolynomial (SIdx m) A)
    (ha : a ∈ (polynomialResidueData A K (SIdx m)).𝔞) :
    sharpType K π hq m i j k * algebraMap _ _ a ∈
      (algebraMap (MvPolynomial (SIdx m) A) (MvPolynomial (SIdx m) K)).range :=
  C_inv_mul_mul_mem K hπ ⟨MvPolynomial.X _, MvPolynomial.map_X _ _⟩ ha

include hπ hcard in
/-- `f^{S#}` satisfies the functional equation of `f^#`. -/
theorem isOfType_logSSharp :
    IsOfType (polynomialResidueData A K (SIdx m)) (sharpType K π hq m)
      (logSSharp A K π hq m) := by
  obtain ⟨G, hG⟩ := exists_map_eq_logS A K m
  have hG0 (j : Fin m) : constantCoeff (G j) = 0 :=
    (polynomialResidueData A K (SIdx m)).injective <| by
      rw [← constantCoeff_map, hG, map_zero,
        constantCoeff_of_modEqDegree (modEqDegree_two_logS K m)]
  have := (isOfType_functionalEquationSeries (σ_polynomialResidueData K hcard _) hcard hq
    (sharpType K π hq m) (sharpBase A q m)).subst (sharpType_mul_mem K hπ hq m) hG0
  simp only [hG] at this
  exact this

include hπ hcard in
/-- `F^S` has its coefficients in `A[S]`. -/
theorem exists_map_eq_lawS (i : Fin m) :
    ∃ w, MvPowerSeries.map (MvPolynomial.map (algebraMap A K)) w = lawS A K π hq m i := by
  have h := (isOfType_logSSharp K hπ hcard hq m).coeff_lawOfLog_mem (sharpType_mul_mem K hπ hq m)
    (modEqDegree_two_logSSharp K π hq m) i
  exact ⟨fun n ↦ (h n).choose, MvPowerSeries.ext fun n ↦ (h n).choose_spec⟩

include hπ hcard in
/-- `ρ^S(a)` has its coefficients in `A[S]`. -/
theorem exists_map_eq_smulS (a : A) (i : Fin m) :
    ∃ w, MvPowerSeries.map (MvPolynomial.map (algebraMap A K)) w = smulS A K π hq m a i := by
  have hf := isOfType_logSSharp K hπ hcard hq m
  have hg := hf.C_mul (σ_C K (SIdx m) a)
  simp only [algebraMap_C, ← smul_eq_C_mul] at hg
  have h := hf.coeff_compInv_subst_mem (sharpType_mul_mem K hπ hq m)
    (modEqDegree_two_logSSharp K π hq m) hg i
  exact ⟨fun n ↦ (h n).choose, MvPowerSeries.ext fun n ↦ (h n).choose_spec⟩

include hπ hcard in
/-- The universal formal `A`-module `(F^S, ρ^S)` over `A[S]`. -/
theorem exists_universalModule : ∃ M : MvFormalAModule A (MvPolynomial (SIdx m) A) m,
    (∀ i, MvPowerSeries.map (MvPolynomial.map (algebraMap A K)) (M.law.toFun i) =
      lawS A K π hq m i) ∧
    ∀ a i, MvPowerSeries.map (MvPolynomial.map (algebraMap A K)) (M.smul a i) =
      smulS A K π hq m a i := by
  have hsmul (a : A) (i : Fin m) (e : Fin m →₀ ℕ) : coeff e (smulOfLog (logSSharp A K π hq m)
      (algebraMap (MvPolynomial (SIdx m) A) _ (MvPolynomial.C a)) i) ∈
        (algebraMap (MvPolynomial (SIdx m) A) (MvPolynomial (SIdx m) K)).range := by
    obtain ⟨w, hw⟩ := exists_map_eq_smulS K hπ hcard hq m a i
    rw [algebraMap_C, show smulOfLog (logSSharp A K π hq m) _ i = _ from hw.symm, coeff_map]
    exact ⟨_, rfl⟩
  obtain ⟨M, h1, h2⟩ := exists_mvFormalAModule (A := A)
    (polynomialResidueData A K (SIdx m)).injective (modEqDegree_two_logSSharp K π hq m)
    ((isOfType_logSSharp K hπ hcard hq m).coeff_lawOfLog_mem (sharpType_mul_mem K hπ hq m)
      (modEqDegree_two_logSSharp K π hq m)) hsmul
  exact ⟨M, h1, fun a i ↦ (h2 a i).trans (by rw [MvPolynomial.algebraMap_eq, algebraMap_C]; rfl)⟩

end ComplementaryLemmas.FunctionalEquation
