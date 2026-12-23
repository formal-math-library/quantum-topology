import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorExtension

/-!
# Conjugations of boundary operators on all variables

A conjugation `u` of boundary operators extends to all variables by `u ⊗ 1`.  On formal functionals
symmetric in the letters of composite fields the extension carries the one operator `ħ² Δ + Ω` to
the other.  So gauge equivalence is transitive.

## Main results

* `StatementNotions.BVBFV.extendToResidual_masterOperator`
* `StatementNotions.BVBFV.areGaugeEquivalent_trans`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}
  {F : List (G.variables ι).Point → StateRing}
  [T2Space N] [CompactSpace N] {V : Interaction n M ι} {oN : Manifold.Orientation (𝓡 n) N}
  {η η' : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {u : (List ((G.boundaryData G.eta).variables ι).Point → StateRing) →
    List ((G.boundaryData G.eta).variables ι).Point → StateRing}
  (hu : IsBoundaryConjugation { G with eta := η } η' V oN u)

include hu

/-- A conjugation is a linear operator on the symmetric functionals. -/
theorem isFunctionalOperator_of_isBoundaryConjugation : IsFunctionalOperator G u where
  map_symmetric hF := ⟨(hu _ hF.1 hF.2).1, (hu _ hF.1 hF.2).2.1⟩
  map_add hF hF' := (hu _ hF.1 hF.2).2.2.1 _ hF'.1 hF'.2
  map_smul a _ hF := (hu _ hF.1 hF.2).2.2.2.1 a

/-- **A conjugation keeps the symmetric functionals of all variables.** -/
theorem isSymmetricFunctional_extendToResidual (hF : IsSymmetricFunctional F) :
    IsSymmetricFunctional (extendToResidual G G.eta u F) :=
  (isFunctionalOperator_of_isBoundaryConjugation hu).isSymmetricFunctional hF

/-- **A conjugation keeps degrees** of functionals of all variables. -/
theorem hasDegree_extendToResidual (hF : IsSymmetricFunctional F) {k : ℤ} (hd : HasDegree k F) :
    HasDegree k (extendToResidual G G.eta u F) :=
  IsFunctionalOperator.hasDegree (G := G) (fun hF _ => (hu _ hF.1 hF.2).2.2.2.2.1 _) hF hd

/-- A conjugation is additive. -/
theorem extendToResidual_add {F' : List (G.variables ι).Point → StateRing}
    (hF : IsSymmetricFunctional F) (hF' : IsSymmetricFunctional F') :
    extendToResidual G G.eta u (F + F') =
      extendToResidual G G.eta u F + extendToResidual G G.eta u F' :=
  (isFunctionalOperator_of_isBoundaryConjugation hu).extendToResidual_add hF hF'

/-- It commutes with constants. -/
theorem extendToResidual_smul (a : StateRing) (hF : IsSymmetricFunctional F) :
    extendToResidual G G.eta u (a • F) = a • extendToResidual G G.eta u F :=
  (isFunctionalOperator_of_isBoundaryConjugation hu).extendToResidual_smul a hF

omit hu in
/-- **Conjugations compose.** -/
theorem isBoundaryConjugation_comp
    {u₀ : (List ((G.boundaryData G.eta).variables ι).Point → StateRing) →
      List ((G.boundaryData G.eta).variables ι).Point → StateRing}
    (hu₀ : IsBoundaryConjugation G η V oN u₀)
    (hu : IsBoundaryConjugation { G with eta := η } η' V oN u) :
    IsBoundaryConjugation G η' V oN (u ∘ u₀) := fun F hF hw => by
  obtain ⟨hm, hw₁, hadd, hsmul, hdeg, h₀, he⟩ := hu₀ F hF hw
  obtain ⟨hm', hw', hadd', hsmul', hdeg', h₀', he'⟩ := hu (u₀ F) hm hw₁
  exact ⟨hm', hw', fun F' hF' hw'' => (congrArg u (hadd F' hF' hw'')).trans
    (hadd' (u₀ F') (hu₀ F' hF' hw'').1 (hu₀ F' hF' hw'').2.1),
    fun a => (congrArg u (hsmul a)).trans (hsmul' a), fun m hd => hdeg' m (hdeg m hd),
    fun l => (h₀' l).trans (h₀ l), (congrArg u he).trans he'⟩

variable [Fintype ι]

/-- **A conjugation carries the one operator of the master equation to the other.** -/
theorem extendToResidual_masterOperator (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hF : IsSymmetricFunctional F) {k : ℤ} (hd : HasDegree k F)
    (hm : IsSymmetricFunctional (masterOperator V { G with eta := η } oN F)) :
    extendToResidual G G.eta u (masterOperator V { G with eta := η } oN F) =
      masterOperator V { G with eta := η' } oN (extendToResidual G G.eta u F) :=
  (isFunctionalOperator_of_isBoundaryConjugation hu).extendToResidual_masterOperator
    (fun hF _ => (hu _ hF.1 hF.2).2.2.2.2.1 _) (fun hF => (hu _ hF.1 hF.2).2.2.2.2.2.2) hn hA hF hd
    hm

/-- **Two conjugations of functionals up to values of the operator of the master equation**
compose. -/
theorem smul_sub_extendToResidual_comp (hn : n ≠ 0) (hA : IsClopen G.aPart)
    {η₀ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    {u₀ : (List ((G.boundaryData G.eta).variables ι).Point → StateRing) →
      List ((G.boundaryData G.eta).variables ι).Point → StateRing}
    (hu₀ : IsBoundaryConjugation { G with eta := η₀ } η V oN u₀) {a b : StateRing}
    {F₀ F' ξ₀ ξ : List (G.variables ι).Point → StateRing} (hF₀ : IsSymmetricFunctional F₀)
    (hF : IsSymmetricFunctional F) (hξ₀ : IsSymmetricFunctional ξ₀) {k : ℤ} (hd : HasDegree k ξ₀)
    (h₀ : a • F - extendToResidual G G.eta u₀ F₀ = masterOperator V { G with eta := η } oN ξ₀)
    (h : b • F' - extendToResidual G G.eta u F = masterOperator V { G with eta := η' } oN ξ) :
    (a * b) • F' - extendToResidual G G.eta (u ∘ u₀) F₀ =
      a • masterOperator V { G with eta := η' } oN ξ +
        masterOperator V { G with eta := η' } oN (extendToResidual G G.eta u ξ₀) := by
  have hE := isSymmetricFunctional_extendToResidual hu₀ hF₀
  have hm : IsSymmetricFunctional (masterOperator V { G with eta := η } oN ξ₀) := by
    rw [← h₀, sub_eq_add_neg, ← neg_one_smul StateRing]
    exact (hF.smul a).add (hE.smul _)
  have h₁ := (extendToResidual_add hu hm hE).symm
  rw [← h₀, sub_add_cancel, extendToResidual_smul hu a hF, h₀, extendToResidual_extendToResidual,
    extendToResidual_masterOperator hu hn hA hξ₀ hd hm] at h₁
  rw [← h, smul_sub, smul_smul, ← h₁]
  abel

/-- **A conjugation takes solutions of the master equation to solutions.** -/
theorem masterOperator_extendToResidual_eq_zero (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hF : IsSymmetricFunctional F) {k : ℤ} (hd : HasDegree k F)
    (h : masterOperator V { G with eta := η } oN F = 0) :
    masterOperator V { G with eta := η' } oN (extendToResidual G η' u F) = 0 := by
  have h0 := extendToResidual_smul hu 0 hF
  have h' := extendToResidual_masterOperator hu hn hA hF hd
    (h ▸ zero_smul StateRing F ▸ hF.smul 0)
  rw [zero_smul, zero_smul] at h0
  rw [h, h0, extendToResidual_with_eta (η' := η')] at h'
  exact h'.symm

-- extensions for two gauge data agree only by unfolding their matchers
set_option smartUnfolding false in
omit hu in
/-- **Gauge equivalence is transitive.** -/
theorem areGaugeEquivalent_trans (hn : n ≠ 0) (hA : IsClopen G.aPart)
    {F₀ F' : List (G.variables ι).Point → StateRing} (hF₀ : IsSymmetricFunctional F₀)
    (hF : IsSymmetricFunctional F) (h₀ : AreGaugeEquivalent G η V oN F₀ F)
    (h : AreGaugeEquivalent { G with eta := η } η' V oN F F') :
    AreGaugeEquivalent G η' V oN F₀ F' := by
  obtain ⟨u₀, a, ξ₀, hu₀, ha, hξ₀, hw₀, hd₀, h₀⟩ := h₀
  obtain ⟨u, b, ξ, hu, hb, hξ, hw, hd, h⟩ := h
  have h' : b • F' - extendToResidual G G.eta u F = masterOperator V { G with eta := η' } oN ξ :=
    (congrArg (b • F' - ·) (extendToResidual_with_eta (G := G) (η := G.eta) (η' := η') u F)).trans h
  rw [extendToResidual_with_eta (η' := G.eta)] at h₀
  have hs : IsSymmetricFunctional (G := G) (a • ξ + extendToResidual G G.eta u ξ₀) :=
    (IsSymmetricFunctional.smul (G := G) ⟨hξ, hw⟩ a).add
      (isSymmetricFunctional_extendToResidual hu ⟨hξ₀, hw₀⟩)
  have he := smul_sub_extendToResidual_comp hu hn hA (η₀ := G.eta) hu₀ hF₀ hF ⟨hξ₀, hw₀⟩ hd₀ h₀ h'
  refine ⟨u ∘ u₀, a * b, a • ξ + extendToResidual G G.eta u ξ₀, isBoundaryConjugation_comp hu₀ hu,
    ha.mul hb, hs.1, hs.2, fun l hl => ?_, ?_⟩
  · exact (congrArg₂ (· + ·) (mul_eq_zero_of_right a (hd l hl))
      (hasDegree_extendToResidual hu ⟨hξ₀, hw₀⟩ hd₀ l hl)).trans (add_zero 0)
  · rw [extendToResidual_with_eta (η' := G.eta),
      masterOperator_add (G := { G with eta := η' }) hn hA, StateScaling.masterOperator_smul]
    exact he

end StatementNotions.BVBFV
