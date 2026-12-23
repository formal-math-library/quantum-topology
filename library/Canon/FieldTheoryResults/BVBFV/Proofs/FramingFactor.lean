/-
The framing factor of the singularity of the propagator.
-/
import Canon.Lemmas.StatementNotions.BVBFV.QuotientConstants
import Canon.Lemmas.StatementNotions.BVBFV.SmoothClosedClusters
import Canon.FieldTheoryResults.BVBFV.Proofs.SingularChange

/-!
# Framing factors

On closed manifolds the states of two data with different singularities of the propagator agree up
to a constant and an exact term.  The constant is given by the clusters without fields, which see
the singularities only, so it serves all data with these.  Such constants can be multiplied and
inverted, so they are quotients of a function of the singularity, the framing factor.

## Main definitions

* `StatementNotions.BVBFV.singularStates`: the states of all data with one singularity.
* `StatementNotions.BVBFV.changeFactors`: the constants between the data with two singularities.

## Main results

* `StatementNotions.BVBFV.nonempty_changeFactors`: the constant of a change serves all data.
* `StatementNotions.BVBFV.exists_framingFactor_model`: **pushforwards up to framing factors.**
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Potential

/-- A series that starts with one is one or differs from it by terms of positive order. -/
theorem eq_one_or_order_sub_one_pos {z : LaurentSeries ℂ} (h₀ : z.order = 0)
    (h₁ : z.coeff 0 = 1) : z = 1 ∨ 0 < (z - 1).order := by
  refine or_iff_not_imp_left.2 fun hz => lt_of_not_ge fun hle => ?_
  refine HahnSeries.coeff_order_eq_zero.not.2 (sub_ne_zero.2 hz) ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_one]
  rcases hle.lt_or_eq with h | h
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (h.trans_eq h₀.symm), if_neg h.ne, sub_zero]
  · rw [h, h₁, if_pos rfl, sub_self]

end Potential

section Reduction

variable {n : ℕ} {P : PolarisedManifold n} {U W W' : ResidualSpace P}
  {N : Bool → W'.Res → U.Res → ℝ} {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}

/-- **A reduction to a space goes to every reduced space with its fields**, too. -/
theorem isResidualReduction_reducedSpace_of (hN : IsResidualReduction U W' N)
    (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K) :
    IsResidualReduction U (reducedSpace hM hK) N := by
  have hA : ∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedA q), (∀ t, W'.deg t ≠ q → a t = 0) →
      (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        β'.1.1 x w = ∑ t, a t * wedgeValue [⟨W'.deg t, ((reducedSpace hM hK).chi t).1 x⟩] w ∧
        β.1.1 x w = ∑ r, (∑ t, a t * N true t r) * wedgeValue [⟨U.deg r, (U.chi r).1 x⟩] w) →
      P.classA q β = P.classA q β' := by
    intro q a β' β ha hval
    have hform : formA (reducedSpace hM hK) q a = β'.1 := Subtype.ext <| funext fun x =>
      ContinuousAlternatingMap.ext fun w =>
        (formA_apply (reducedSpace hM hK) q a x w).trans (hval x w).1.symm
    have hz : differentialA (reducedSpace hM hK) a = 0 := by
      refine eq_zero_of_formA_eq_zero _ (isHomogeneous_differentialA _ ha) (Subtype.ext ?_)
      rw [← extDeriv_formA (reducedSpace hM hK) q a ha, hform]
      exact β'.2
    have hcyc : a ∈ cycles W' q := ⟨ha, hz⟩
    exact (hN.2.2.2.2.1 q a (cycleForm W' q ⟨a, hcyc⟩) β ha fun x w =>
      ⟨formA_apply W' q a x w, (hval x w).2⟩).trans
        ((isSameComplex_reducedSpace hM hK).class_eq q a (cycleForm W' q ⟨a, hcyc⟩) β' ha
          fun x w => ⟨formA_apply W' q a x w, (hval x w).1⟩).symm
  exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hA, fun q b β' β _ hval => classB_eq_of_classA_eq
    (W' := reducedSpace hM hK) N (hN.1 true) hN.2.1 hN.2.2.1 hA q b β' β hval⟩

end Reduction

section Factors

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]

variable [DecidableEq ι] (V : Interaction n P.M ι)

/-- **The states of a singularity**: those on the residual fields of `X` of all data without hidden
faces whose propagators have the singularity of `η`. -/
def singularStates (η : P.PairForm n) (X : ResidualSpace P) :
    Set (List (X.gaugeData.variables ι).Point → LaurentSeries ℂ) :=
  {φ | ∃ (U : ResidualSpace P) (M : Bool → X.Res → U.Res → ℝ) (K : U.Res → U.Res → ℝ)
    (hM : IsResidualReduction U X M) (hK : IsReducedKernel U X M K),
      HiddenFacesVanish V U.gaugeData ∧ AgreeUpToSmooth U.propagator η ∧
        IsNormalisedState V (reducedSpace hM hK) φ}

/-- **The constants of a change of the singularity**, on closed manifolds: those up to which all
states of the one are those of the other. -/
def changeFactors (η η' : P.PairForm n) : Set (LaurentSeries ℂ) :=
  {t | t ∈ framingConstants ∧ t.coeff 0 = 1 ∧ ∀ X : ResidualSpace P,
    ((singularStates V η X).Nonempty ↔ (singularStates V η' X).Nonempty) ∧
      ∀ φ ∈ singularStates V η X, ∀ ψ ∈ singularStates V η' X, IsExactState V X (t • ψ - φ)}

variable {V} {η η₁ η₂ : P.PairForm n} {t s : LaurentSeries ℂ}

/-- Forms with one singularity have the same states. -/
theorem singularStates_congr (h : AgreeUpToSmooth η η₁) :
    singularStates V η = singularStates V η₁ :=
  funext fun _ => Set.ext fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ =>
      ⟨(·.trans h), (·.trans h.symm)⟩

end Factors

section Models

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [hι : Fintype ι]
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}
  {U W W' : ResidualSpace P} {N : Bool → W'.Res → U.Res → ℝ} {M : Bool → W'.Res → W.Res → ℝ}
  {L : U.Res → U.Res → ℝ} {K : W.Res → W.Res → ℝ} {η η₁ η₂ : P.PairForm (m + 1)}
  {t s : LaurentSeries ℂ}

/-- The propagator of a reduced space has the singularity of the given one. -/
theorem agreeUpToSmooth_reducedSpace (hM : IsResidualReduction W W' M)
    (hK : IsReducedKernel W W' M K) :
    AgreeUpToSmooth (reducedSpace hM hK).propagator W.propagator :=
  ⟨univ, univ_mem, kernelShift W K, isSmoothForm_kernelShift W K, fun _ _ _ => rfl⟩

open Classical in
/-- **The states of reduced spaces with the same singularity** change into each other. -/
theorem isStateChange_reducedSpace_of_agree (h : IsBFOrSplitChernSimons V S C)
    (hU : HiddenFacesVanish (V P) U.gaugeData) (hη : AgreeUpToSmooth U.propagator W.propagator)
    (hN : IsResidualReduction U W' N) (hL : IsReducedKernel U W' N L)
    (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsNormalisedState (V P) (reducedSpace hN hL) φ)
    (hψ : IsNormalisedState (V P) (reducedSpace hM hK) ψ) :
    IsStateChange (V P) (reducedSpace hM hK) (reducedSpace hN hL).propagator
      (reducedSpace hM hK).propagator φ ψ := by
  have hs := (agreeUpToSmooth_reducedSpace hM hK).trans hη.symm
  obtain ⟨γ, hγ, he⟩ := hs.exists_eq_add
  exact (isStateChange_of_smooth (W' := reducedSpace hM hK)
    (isResidualReduction_reducedSpace_of hN hM hK)
    ⟨hL.deg_eq, hL.homotopy, hL.image_true, hL.image_false⟩ h hU
    (hiddenFacesVanish_of_agree h hU hs) hγ he hφ hψ).2

/-- Combinations of exact functionals of the two models are exact. -/
theorem isExactState_smul_add_smul (h : IsBFOrSplitChernSimons V S C)
    {y y' : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ} (hy : IsExactState (V P) W y)
    (hy' : IsExactState (V P) W y') (a b : LaurentSeries ℂ) :
    IsExactState (V P) W (a • y + b • y') :=
  hy.smul_add_smul m.succ_ne_zero (three_le_arity_of_isBFOrSplitChernSimons h P)
    (hasBoundedWords_of_isBFOrSplitChernSimons h P _) hy' a b

open Classical in
/-- Constants of changes can be inverted. -/
theorem inv_mem_changeFactors (h : IsBFOrSplitChernSimons V S C)
    (ht : t ∈ changeFactors (V P) η η₁) : t⁻¹ ∈ changeFactors (V P) η₁ η := by
  obtain ⟨hf, h₁, hX⟩ := ht
  have hne := (ne_zero_and_order_eq_zero hf).1
  refine ⟨inv_mem_framingConstants hf, ?_, fun X => ⟨(hX X).1.symm, fun ψ hψ φ hφ => ?_⟩⟩
  · have hinv := coeff_zero_mul hf.1 (inv_mem_framingConstants hf).1
    rw [mul_inv_cancel₀ hne, h₁, one_mul, HahnSeries.coeff_one, if_pos rfl] at hinv
    exact hinv.symm
  · have hy := isExactState_smul_add_smul h ((hX X).2 φ hφ ψ hψ) ((hX X).2 φ hφ ψ hψ) (-t⁻¹) 0
    rwa [zero_smul, add_zero, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hne, neg_one_smul,
      neg_smul, sub_neg_eq_add, neg_add_eq_sub] at hy

open Classical in
/-- Constants of changes can be multiplied. -/
theorem mul_mem_changeFactors (h : IsBFOrSplitChernSimons V S C)
    (ht : t ∈ changeFactors (V P) η η₁) (hs : s ∈ changeFactors (V P) η₁ η₂) :
    t * s ∈ changeFactors (V P) η η₂ := by
  obtain ⟨hf, h₁, hX⟩ := ht
  obtain ⟨hf', h₁', hX'⟩ := hs
  refine ⟨mul_mem_framingConstants hf hf', by rw [coeff_zero_mul hf.1 hf'.1, h₁, h₁', one_mul],
    fun X => ⟨(hX X).1.trans (hX' X).1, fun φ hφ χ hχ => ?_⟩⟩
  obtain ⟨ψ, hψ⟩ := (hX X).1.1 ⟨φ, hφ⟩
  have hy := isExactState_smul_add_smul h ((hX' X).2 ψ hψ χ hχ) ((hX X).2 φ hφ ψ hψ) t 1
  rwa [one_smul, smul_sub, smul_smul, sub_add_sub_cancel] at hy

open Classical in
/-- **The clusters without fields see the singularity only.** -/
theorem closedClusterSeries_eq_of_agree (h : IsBFOrSplitChernSimons V S C) {θ : P.PairForm m}
    (hθ : IsSmoothOnTwoPoints P θ) (hlocal : LocalFacesVanish (V P) W.gaugeData θ)
    (hη : AgreeUpToSmooth U.propagator W.propagator) :
    closedClusterSeries (V P) U.gaugeData θ = closedClusterSeries (V P) W.gaugeData θ := by
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hV := isUnimodular_of_isBFOrSplitChernSimons h P
  cases h with
  | @bf _ _ i₁ hn 𝔤 _ _ b htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    rw [closedClusterSeries_bf b (isStokesGaugeData U) hθ rfl,
      closedClusterSeries_bf b (isStokesGaugeData W) hθ rfl]
  | @splitChernSimons _ i₁ i₂ 𝔤 _ _ B e hB he htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    obtain rfl : i₂ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    obtain ⟨γ, hγ, he'⟩ := hη.exists_eq_add
    refine closedClusterSeries_eq_of_smooth B e hB (fun z => ?_) hcme hV hθ hlocal hγ he'
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_bilin_lie_eq_zero B e
      (fun i j => (he i j).2.1) (fun i j => (he i j).2.2) htr z)
    rw [(hB _ _ 0).1, (hB _ _ _).2, (hB _ _ 0).1]



open Classical in
/-- Data without hidden faces that reduce to the fields of a space have a state there. -/
theorem exists_mem_singularStates (h : IsBFOrSplitChernSimons V S C)
    (hU : HiddenFacesVanish (V P) U.gaugeData) (hη : AgreeUpToSmooth U.propagator η)
    (hN : IsResidualReduction U W' N) : (singularStates (V P) η W').Nonempty := by
  obtain ⟨L, hL⟩ := exists_isReducedKernel hN
  obtain ⟨φ, hφ⟩ := exists_isNormalisedState_model (reducedSpace hN hL) h
  exact ⟨φ, U, N, L, hN, hL, hU, hη, hφ⟩

variable [IsEmpty P.N]

open Classical in
/-- **The constant of a change of the singularity serves all data**, on closed manifolds. -/
theorem nonempty_changeFactors (h : IsBFOrSplitChernSimons V S C)
    (hchange : ChangesTo (V P) W η) : (changeFactors (V P) W.propagator η).Nonempty := by
  obtain ⟨θ, hθ, hparts, hlocal, hη⟩ := hchange
  have hW := hiddenFacesVanish_of_localised W hlocal
  have key : ∀ X : ResidualSpace P, ∀ φ ∈ singularStates (V P) W.propagator X,
      ∃ z ∈ framingConstants, z.coeff 0 = 1 ∧ IsTimeConstant (fun t => closedClusterSeries (V P)
        (primitiveShift W hθ hparts t).gaugeData θ) z ∧
          ∀ ψ ∈ singularStates (V P) η X, IsExactState (V P) X (z • ψ - φ) := by
    rintro X φ ⟨U, N, L, hN, hL, hU, hUW, hφ⟩
    have hlocalU := hlocal.of_agree h hθ hUW
    obtain ⟨φ₁, hφ₁⟩ := exists_isNormalisedState_model (reducedSpace
      (W := primitiveShift U hθ hparts 1) hN (isReducedKernel_primitiveShift hL hθ hparts)) h
    obtain ⟨z, ⟨⟨⟨-, hz₁⟩, hz⟩, hzf⟩, he⟩ := (areEquivalentUpTo_reducedSpace_primitiveShift h hN hL
      hθ hparts hlocalU hφ hφ₁).exists_isExactState
    have hc : ∀ t : ℝ, closedClusterSeries (V P)
        (primitiveShift (reducedSpace hN hL) hθ hparts t).gaugeData θ =
          closedClusterSeries (V P) (primitiveShift W hθ hparts t).gaugeData θ := fun t =>
      closedClusterSeries_eq_of_agree h hθ (hlocal.segment hθ t (fun _ => rfl) rfl)
        (((agreeUpToSmooth_reducedSpace hN hL).trans hUW).add_right _)
    refine ⟨z, hzf, hz₁, funext hc ▸ hz inferInstance, ?_⟩
    rintro ψ ⟨U₂, N₂, L₂, hN₂, hL₂, hU₂, hU₂η, hψ⟩
    have he₂ := (isStateChange_reducedSpace_of_agree (U := primitiveShift U hθ hparts 1) h
      (hiddenFacesVanish_primitiveShift U hθ hparts hlocalU 1)
      (hU₂η.trans (hη.trans (agreeUpToSmooth_primitiveShift hUW.symm hθ hparts))).symm hN
      (isReducedKernel_primitiveShift hL hθ hparts) hN₂ hL₂ hφ₁ hψ).2 inferInstance
    have hy := isExactState_smul_add_smul h (isExactState_of_reducedSpace he₂)
      (isExactState_of_reducedSpace he) z 1
    rwa [one_smul, smul_sub, sub_add_sub_cancel] at hy
  have hiff : ∀ X : ResidualSpace P, (singularStates (V P) W.propagator X).Nonempty ↔
      (singularStates (V P) η X).Nonempty := fun X => by
    constructor
    · rintro ⟨φ, U, N, L, hN, -, -, hUW, -⟩
      exact exists_mem_singularStates (U := primitiveShift U hθ hparts 1) h
        (hiddenFacesVanish_primitiveShift U hθ hparts (hlocal.of_agree h hθ hUW) 1)
        (hη.trans (agreeUpToSmooth_primitiveShift hUW.symm hθ hparts)).symm hN
    · rintro ⟨φ, U, N, L, hN, -, -, hUη, -⟩
      have hs : AgreeUpToSmooth (primitiveShift U hθ hparts (-1)).propagator W.propagator :=
        ((hUη.trans hη).add_right _).trans (by
          rw [neg_one_smul, add_neg_cancel_right]
          exact .refl _)
      exact exists_mem_singularStates (U := primitiveShift U hθ hparts (-1)) h
        (hiddenFacesVanish_of_agree h hW hs) hs hN
  by_cases hex : ∃ z ∈ framingConstants, z.coeff 0 = 1 ∧ IsTimeConstant (fun t =>
      closedClusterSeries (V P) (primitiveShift W hθ hparts t).gaugeData θ) z
  · obtain ⟨z, hzf, hz₁, hz⟩ := hex
    refine ⟨z, hzf, hz₁, fun X => ⟨hiff X, fun φ hφ ψ hψ => ?_⟩⟩
    obtain ⟨z', -, -, hz', he⟩ := key X φ hφ
    obtain rfl := hz'.eq (fun t => constantCoeff_closedClusterSeries) hz
    exact he ψ hψ
  · refine ⟨1, one_mem_framingConstants, by simp, fun X => ⟨hiff X, fun φ hφ => ?_⟩⟩
    obtain ⟨z, hzf, hz₁, hz, -⟩ := key X φ hφ
    exact absurd ⟨z, hzf, hz₁, hz⟩ hex



open Classical in
/-- **Pushforwards on closed manifolds** are the states there up to every constant that serves all
data with the two singularities. -/
theorem areEquivalentUpTo_pushforward_of_mem (h : IsBFOrSplitChernSimons V S C)
    (hW : HiddenFacesVanish (V P) W.gaugeData) (hW' : HiddenFacesVanish (V P) W'.gaugeData)
    (ht : t ∈ changeFactors (V P) W.propagator W'.propagator)
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsPushforwardState (V P) W W' M φ) (hψ : IsNormalisedState (V P) W' ψ) :
    AreEquivalentUpTo (V P) W.propagator W' {t} φ ψ := by
  refine areEquivalentUpTo_pushforward h hW hφ fun hM K hK ψ₁ hψ₁ =>
    (areEquivalentUpTo_singleton ht.1).2 ?_
  have hmem : ψ₁ ∈ singularStates (V P) W.propagator W' := ⟨W, M, K, hM, hK, hW, .refl _, hψ₁⟩
  obtain ⟨ψ', hψ'⟩ := (ht.2.2 W').1.1 ⟨ψ₁, hmem⟩
  have he := (ht.2.2 W').2 ψ₁ hmem ψ' hψ'
  obtain ⟨U, N, L, hN, hL, hU, hη, hψ'⟩ := hψ'
  obtain ⟨γ, hγ, hUγ⟩ := hη.symm.exists_eq_add
  have he' := (isStateChange_of_smooth hN hL h hU hW' hγ hUγ hψ' hψ).1
  have hy := isExactState_smul_add_smul h he' he t 1
  rw [one_smul, smul_sub, sub_add_sub_cancel] at hy
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  exact isStateChange_of_isExactState m.succ_ne_zero h3 (isStateChange_of_reducedSpace hM hK
      (isStateChange_self h (hiddenFacesVanish_reducedSpace h hM hK hW) hψ₁))
    ((isStateChange_self h hW' hψ).series_smul m.succ_ne_zero h3
      (hasBoundedWords_of_isBFOrSplitChernSimons h P _) t) hy

omit [IsEmpty P.N] in
open Classical in
/-- **Pushforwards up to framing factors**: a function of the singularity of the propagator, with
series that start with one as values, gives the constants of all pushforwards along changes.  It is
one in BF theory, on manifolds with boundary and without components. -/
theorem exists_framingFactor_model (h : IsBFOrSplitChernSimons V S C)
    (P : PolarisedManifold (m + 1)) :
    ∃ F : ResidualSpace P → LaurentSeries ℂ,
      (∀ W : ResidualSpace P, F W ∈ framingConstants ∧ (F W).coeff 0 = 1 ∧
        (C = signConstants ∨ Nonempty P.N ∨ IsEmpty ι → F W = 1) ∧
          ∀ U : ResidualSpace P, AgreeUpToSmooth W.propagator U.propagator → F W = F U) ∧
      ∀ (W W' : ResidualSpace P) (M : Bool → W'.Res → W.Res → ℝ) φ,
        HiddenFacesVanish (V P) W.gaugeData → HiddenFacesVanish (V P) W'.gaugeData →
        ChangesTo (V P) W W'.propagator →
        IsPushforwardState (V P) W W' M φ → ∃ ψ, IsNormalisedState (V P) W' ψ ∧
          AreEquivalentUpTo (V P) W.propagator W' {F W' / F W} φ ψ := by
  by_cases hP : C = signConstants ∨ Nonempty P.N ∨ IsEmpty ι
  · refine ⟨fun _ => 1, fun W => ⟨one_mem_framingConstants, by simp, fun _ => rfl, fun _ _ => rfl⟩,
      fun W W' M φ hW hW' hch hφ => ?_⟩
    obtain ⟨ψ, hψ⟩ := exists_isNormalisedState_model W' h
    refine ⟨ψ, hψ, ?_⟩
    rw [div_one]
    refine areEquivalentUpTo_of_changeConstants h
      (fun z hz hz₁ => hP.elim (fun hC => ?_) fun hP => hP.elim hz₁ hz.2.2)
      (areEquivalentUpTo_changeConstants h hφ hψ (areEquivalentUpTo_pushforward h hW hφ
        fun hM K hK ψ₁ hψ₁ => areEquivalentUpTo_reducedSpace_of_change h hM hK hW' hch hψ₁ hψ))
    exact eq_one_of_mem_signConstants (hC ▸ hz.1) hz.2.1
  · have : IsEmpty P.N := not_nonempty_iff.1 fun hN => hP (Or.inr (Or.inl hN))
    let s : Setoid (P.PairForm (m + 1)) := ⟨AgreeUpToSmooth, ⟨.refl, .symm, .trans⟩⟩
    obtain ⟨F, h₁, h₂⟩ := exists_div_mem
      (fun a b : Quotient s => changeFactors (V P) a.out b.out)
      (fun _ _ _ ht => inv_mem_changeFactors h ht)
      fun _ _ _ _ ht _ hs => mul_mem_changeFactors h ht hs
    have hT : ∀ η η' : P.PairForm (m + 1), changeFactors (V P) (Quotient.mk s η).out
        (Quotient.mk s η').out = changeFactors (V P) η η' := fun η η' => by
      unfold changeFactors
      rw [singularStates_congr (Quotient.mk_out (s := s) η),
        singularStates_congr (Quotient.mk_out (s := s) η')]
    have hF : ∀ x, F x ∈ framingConstants ∧ (F x).coeff 0 = 1 := fun x => (h₁ x).elim
      (fun h => h ▸ ⟨one_mem_framingConstants, by simp⟩) fun ⟨_, hy⟩ => ⟨hy.1, hy.2.1⟩
    refine ⟨fun W => F (Quotient.mk s W.propagator), fun W => ⟨(hF _).1, (hF _).2, fun h =>
      (hP h).elim, fun U hU => congrArg F (Quotient.sound hU)⟩, fun W W' M φ hW hW' hch hφ => ?_⟩
    obtain ⟨ψ, hψ⟩ := exists_isNormalisedState_model W' h
    have ht := h₂ (Quotient.mk s W.propagator) (Quotient.mk s W'.propagator)
      ((hT _ _).symm ▸ nonempty_changeFactors h hch)
    rw [hT] at ht
    exact ⟨ψ, hψ, areEquivalentUpTo_pushforward_of_mem h hW hW' ht hφ hψ⟩

end Models

end StatementNotions.BVBFV
