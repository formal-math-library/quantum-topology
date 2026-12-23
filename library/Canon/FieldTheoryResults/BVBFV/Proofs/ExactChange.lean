/-
Pushforwards of states along changes of the propagator by a smooth form.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SmoothGaugeChange
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.UpToConstants
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.AtOne
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.Factor
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.Proofs.Coordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.Proofs.Models
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.BoundaryEndomorphism
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Upgrade
import Canon.Lemmas.StatementNotions.BVBFV.ClosedManifolds
import Canon.Lemmas.StatementNotions.BVBFV.OffDiagonalFaces
import Canon.Lemmas.StatementNotions.BVBFV.ShiftedFaces
import Canon.Lemmas.StatementNotions.BVBFV.SmoothHiddenFaces

/-!
# Smooth changes of the propagator

If the propagators of two spaces of residual fields differ by a smooth form, no hidden face adds to
the change of the state.  So the state of the one, on the fields of the other, changes into the
state there by an exact term.

## Main results

* `StatementNotions.BVBFV.hiddenFacesVanish_add_smooth`: smooth changes have no hidden faces.
* `StatementNotions.BVBFV.areEquivalentUpTo_pushforward`: a pushforward is equivalent to a state
  if the state of the reduced residual fields is, up to the same constants.
* `StatementNotions.BVBFV.isStateChange_of_smooth`: **smooth changes.**
* `StatementNotions.BVBFV.isExactState_pushforward_of_smooth`: **pushforwards along smooth changes.**
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology Classical
open BVBFV FieldTheoryResults.BV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section HiddenFaces

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [hι : Fintype ι]
  {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}

/-- **A smooth change of the propagator keeps the hidden faces of the two models zero.** -/
theorem hiddenFacesVanish_add_smooth (h : IsBFOrSplitChernSimons V S C) {G : GaugeData n P.M P.N}
    (hincl : G.incl = P.incl) (hη : IsSmoothOnTwoPoints P G.eta) (hG : HiddenFacesVanish (V P) G)
    (μ : P.PairForm n)
    (χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
    (χ' : (r : G.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ)
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ) :
    HiddenFacesVanish (V P) (G.withForms (G.eta + μ) χ χ') := by
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hV := isUnimodular_of_isBFOrSplitChernSimons h P
  cases h with
  | @bf _ _ i₁ hn 𝔤 _ _ b htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    exact hiddenFacesVanish_bf (isSmoothOnTwoPointsIn_univ_iff.1
      ((isSmoothOnTwoPointsIn_univ_iff.2 hη).add (isSmoothOnTwoPointsIn_univ_iff.2
        (isSmoothOnTwoPoints_of_isSmoothForm hμ)))) b
  | @splitChernSimons _ i₁ i₂ 𝔤 _ _ B e hB he htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    obtain rfl : i₂ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    refine hiddenFacesVanish_splitChernSimons_add_smooth B e hB (fun z => ?_) hcme hV hincl hη hG hμ
      χ χ'
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_bilin_lie_eq_zero B e
      (fun i j => (he i j).2.1) (fun i j => (he i j).2.2) htr z)
    rw [(hB _ _ 0).1, (hB _ _ _).2, (hB _ _ 0).1]

variable {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}

/-- **Reduced spaces have no hidden faces** if the larger space has none. -/
theorem hiddenFacesVanish_reducedSpace (h : IsBFOrSplitChernSimons V S C)
    (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)
    (hW : HiddenFacesVanish (V P) W.gaugeData) :
    HiddenFacesVanish (V P) (reducedSpace hM hK).gaugeData :=
  hiddenFacesVanish_of_boundaryData (η := W.propagator + kernelShift W K) (fun _ _ => rfl)
    (hiddenFacesVanish_add_smooth h (G := W.gaugeData.boundaryData W.propagator) rfl
      W.smooth_propagator ((hiddenFacesVanish_boundaryData_iff _).2 hW) _ (fun r => r.elim)
      (fun r => r.elim) (isSmoothForm_kernelShift W K))

end HiddenFaces

section Pushforward

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
  {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {C Z : Set (LaurentSeries ℂ)}
  {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}

/-- A change of states of a reduced space is one for the smaller space. -/
theorem isStateChange_of_reducedSpace {V : Interaction n P.M ι} (hM : IsResidualReduction W W' M)
    (hK : IsReducedKernel W W' M K) {η η' : P.PairForm n}
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (h : IsStateChange V (reducedSpace hM hK) η η' φ ψ) : IsStateChange V W' η η' φ ψ := by
  obtain ⟨⟨Ω, Ω', φ', ψ', hΩ, hΩ', hφ, hψ, hj⟩, he⟩ := h
  have hb := fun (η : P.PairForm n) (F : List (W'.gaugeData.variables ι).Point → StateRing) =>
    boundaryOperator_withForms_eq (G := W'.gaugeData) (V := V) η
      (reducedSpace hM hK).gaugeData.chi (reducedSpace hM hK).gaugeData.chiDual
      P.boundaryOrientation F
  exact ⟨⟨Ω, Ω', φ', ψ', fun F => (BoundaryGerm.isFormalImage_congr (hb η) _ _).1 (hΩ F),
    fun F => (BoundaryGerm.isFormalImage_congr (hb η') _ _).1 (hΩ' F), hφ, hψ, hj⟩,
    fun _ => isExactState_of_reducedSpace (he ‹_›)⟩

/-- A value at one of the state of residual fields without hidden faces has bounded order. -/
theorem mem_boundedOrderStates_of_hiddenFacesVanish (h : IsBFOrSplitChernSimons V S C)
    {X : ResidualSpace P} (hX : HiddenFacesVanish (V P) X.gaugeData)
    {f : List (X.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hf : IsValueAtOne (X.state (V P)) f) :
    f ∈ boundedOrderStates ι X.Res P.aPart X.deg P.boundaryOrientation :=
  ⟨mem_stateSpace_of_isValueAtOne h hX hf, -1, fun l e hle => by
    rw [(hf l e).2]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_contra hk
    have := hasWeightBound_state (V P) (three_le_arity_of_isBFOrSplitChernSimons h P) X l k e hk
    rw [listWeight_eq_variableWeightSum (G := X.gaugeData)] at hle
    omega⟩

/-- The normalised states of the two models are closed states of bounded order. -/
theorem mem_and_closed_of_isNormalisedState (h : IsBFOrSplitChernSimons V S C)
    {X : ResidualSpace P} (hX : HiddenFacesVanish (V P) X.gaugeData)
    {ψ : List (X.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState (V P) X ψ) :
    ψ ∈ boundedOrderStates ι X.Res P.aPart X.deg P.boundaryOrientation ∧
      IsFormalImage (masterOperator (V P) X.gaugeData P.boundaryOrientation) ψ 0 := by
  refine ⟨?_, (isClosedState_of_isNormalisedState X h hX hψ).2⟩
  obtain ⟨κ, f, -, hf, rfl⟩ := hψ
  exact Submodule.smul_mem _ κ (mem_boundedOrderStates_of_hiddenFacesVanish h hX hf)

/-- The boundary operator of the two models on the states next to residual fields. -/
theorem exists_boundaryEndomorphism_model (h : IsBFOrSplitChernSimons V S C) {X : ResidualSpace P}
    (hX : HiddenFacesVanish (V P) X.gaugeData) :
    ∃ Ω, IsBoundaryEndomorphism (V P) X X.propagator Ω :=
  RegularPrimitive.exists_boundaryEndomorphism X (ne_zero_of_isBFOrSplitChernSimons h)
    (three_le_arity_of_isBFOrSplitChernSimons h P) (satisfiesCME_of_isBFOrSplitChernSimons h P)
    (isUnimodular_of_isBFOrSplitChernSimons h P) hX
    (hasBoundedWords_of_isBFOrSplitChernSimons h P _)

/-- The normalised states of the two models change into themselves. -/
theorem isStateChange_self (h : IsBFOrSplitChernSimons V S C) {X : ResidualSpace P}
    (hX : HiddenFacesVanish (V P) X.gaugeData)
    {ψ : List (X.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState (V P) X ψ) :
    IsStateChange (V P) X X.propagator X.propagator ψ ψ := by
  obtain ⟨Ω, hΩ⟩ := exists_boundaryEndomorphism_model h hX
  obtain ⟨hm, hc⟩ := mem_and_closed_of_isNormalisedState h hX hψ
  exact isStateChange_refl (ne_zero_of_isBFOrSplitChernSimons h)
    (three_le_arity_of_isBFOrSplitChernSimons h P) hΩ hm hc

/-- **A pushforward of a state changes into the state of the reduced residual fields.** -/
theorem isStateChange_pushforward (h : IsBFOrSplitChernSimons V S C)
    (hW : HiddenFacesVanish (V P) W.gaugeData) (hM : IsResidualReduction W W' M)
    (hK : IsReducedKernel W W' M K)
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsPushforwardState (V P) W W' M φ)
    (hψ : IsNormalisedState (V P) (reducedSpace hM hK) ψ) :
    IsStateChange (V P) W' W.propagator (reducedSpace hM hK).propagator φ ψ := by
  have hR := hiddenFacesVanish_reducedSpace h hM hK hW
  obtain ⟨Ω, hΩ⟩ := exists_boundaryEndomorphism_model h hR
  obtain ⟨hm, hc⟩ := mem_and_closed_of_isNormalisedState h hR hψ
  exact isStateChange_of_reducedSpace hM hK (isStateChange_reducedSpace hM hK
    (ne_zero_of_isBFOrSplitChernSimons h) (three_le_arity_of_isBFOrSplitChernSimons h P)
    (hasBoundedWords_of_isBFOrSplitChernSimons h P _) (satisfiesCME_of_isBFOrSplitChernSimons h P)
    (isUnimodular_of_isBFOrSplitChernSimons h P) hW
    (fun _ hf => mem_stateSpace_of_isValueAtOne h hW hf) hΩ hφ hψ hm hc).2

/-- **A pushforward is equivalent to a state** as soon as the state of the reduced residual fields
is, up to the same constants. -/
theorem areEquivalentUpTo_pushforward (h : IsBFOrSplitChernSimons V S C)
    (hW : HiddenFacesVanish (V P) W.gaugeData)
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsPushforwardState (V P) W W' M φ)
    (hchange : ∀ (hM : IsResidualReduction W W' M) (K : W.Res → W.Res → ℝ)
      (hK : IsReducedKernel W W' M K),
      ∀ ψ₁ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ,
        IsNormalisedState (V P) (reducedSpace hM hK) ψ₁ →
          AreEquivalentUpTo (V P) (reducedSpace hM hK).propagator W' Z ψ₁ ψ) :
    AreEquivalentUpTo (V P) W.propagator W' Z φ ψ := by
  have hM : IsResidualReduction W W' M := by
    obtain ⟨κ, κ₀, Ψ₀, f, hM, -⟩ := hφ
    exact hM
  obtain ⟨K, hK⟩ := exists_isReducedKernel hM
  obtain ⟨ψ₁, hψ₁⟩ := exists_isNormalisedState_model (reducedSpace hM hK) h
  exact (isStateChange_pushforward h hW hM hK hφ hψ₁).trans_areEquivalentUpTo
    (ne_zero_of_isBFOrSplitChernSimons h) (three_le_arity_of_isBFOrSplitChernSimons h P)
    (hasBoundedWords_of_isBFOrSplitChernSimons h P _) (hchange hM K hK ψ₁ hψ₁)

end Pushforward

section General

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}
  {ι : Type} [Fintype ι] {V : Interaction (m + 1) P.M ι} {γ : P.PairForm (m + 1)}

/-- **A smooth change of the propagator moves the full state by an exact term.** -/
theorem exists_primitive_state_of_smooth (h : IsSameComplex W W' e) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular)
    (hhidden : ∀ (μ : P.PairForm (m + 1)) χ χd,
      IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ →
        HiddenFacesVanish V (W.gaugeData.withForms (W.propagator + μ) χ χd))
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → W'.propagator z = W.propagator z + γ z) :
    ∃ ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        masterOperator V W.gaugeData P.boundaryOrientation ξ =
          mul (exp W.residualAction) (feynmanState V (W.gaugeData.withForms W'.propagator
            (fun r => degreeCast (W.deg r) (W'.chi (e r)).1)
            (fun r => degreeCast (m + 1 + 1 - W.deg r) (W'.chiDual (e r)).1))
              P.orientation P.boundaryOrientation) - W.state V := by
  obtain ⟨D⟩ := nonempty_spaceChange h
  obtain ⟨ζ, h₁, h₂, h₃, -, h₅⟩ := (isComplexForms_of_propagator_eq_add h D hγ
    he).exists_primitive_sub_state (V := V) (a := D.a) (b := D.b) D.chi_eq D.chiDual_eq hcme hV
      hhidden
  refine ⟨mul (exp W.residualAction) ζ, mul_mem (exp_mem (residualAction_mem _)) h₁,
    isWordSymmetric_mul_exp _ h₂, by simpa using (hasDegree_exp_residualAction W).mul h₃, ?_⟩
  rw [masterOperator_mul_exp _ (Nat.succ_ne_zero m) V h₁, funext h₅]
  refine eq_sub_iff_add_eq.2 ((mul_add' _ _ _).symm.trans (congrArg (mul _) (funext fun l => ?_)))
  exact (sub_add_cancel _ _).trans (feynmanState_withForms_offDiagonal (G := W.gaugeData) rfl _ _
    _ _ (fun z hz => (he z hz).symm) l)

end General

section Reduced

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}
  (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K) {ι : Type} [Fintype ι]
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}

/-- **The state of the reduced residual fields at the forms of the smaller ones** is their state. -/
theorem state_reducedSpace_withForms {V : Interaction (m + 1) P.M ι} :
    mul (exp (reducedSpace hM hK).residualAction) (feynmanState V
      ((reducedSpace hM hK).gaugeData.withForms W'.propagator
        (fun r => degreeCast ((reducedSpace hM hK).deg r) (W'.chi r).1)
        (fun r => degreeCast (m + 1 + 1 - (reducedSpace hM hK).deg r) (W'.chiDual r).1))
      P.orientation P.boundaryOrientation) = W'.state V := by
  refine congrArg₂ mul (congrArg exp (funext fun l => ?_)) ?_
  · rcases l with _ | ⟨⟨i, v⟩, _ | ⟨⟨j, w⟩, _ | ⟨x, l⟩⟩⟩ <;> try rfl
    · cases i <;> rfl
    · rcases i with ⟨_ | _, a, r⟩ | i <;> rcases j with ⟨_ | _, b, s⟩ | j <;> rfl
    · rcases i with ⟨_ | _, a, r⟩ | i <;> rcases j with ⟨_ | _, b, s⟩ | j <;> rfl
  · have h1 : (fun r => degreeCast ((reducedSpace hM hK).deg r) (W'.chi r).1) =
        fun r => (W'.chi r).1 := funext fun r => degreeCast_self _
    have h2 : (fun r => degreeCast (m + 1 + 1 - (reducedSpace hM hK).deg r) (W'.chiDual r).1) =
        fun r => (W'.chiDual r).1 := funext fun r => degreeCast_self _
    exact congr(feynmanState V (W'.gaugeData.withForms W'.propagator $h1 $h2)
      P.orientation P.boundaryOrientation)

/-- Propagators that differ by a smooth form have the same operator of the master equation. -/
theorem masterOperator_reducedSpace_of_smooth {V : Interaction (m + 1) P.M ι}
    {γ : P.PairForm (m + 1)}
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      W'.propagator z = (reducedSpace hM hK).propagator z + γ z)
    (F : List (W'.gaugeData.variables ι).Point → StateRing) :
    masterOperator V (reducedSpace hM hK).gaugeData P.boundaryOrientation F =
      masterOperator V W'.gaugeData P.boundaryOrientation F :=
  (masterOperator_withForms_eq (V := V) (G := W'.gaugeData) (reducedSpace hM hK).propagator
    (reducedSpace hM hK).gaugeData.chi (reducedSpace hM hK).gaugeData.chiDual
    P.boundaryOrientation F).trans (masterOperator_eq_of_propagator_eq_add (V := V)
      (W := reducedSpace hM hK) (W' := W') hγ he (G := W'.gaugeData) rfl F).symm

/-- **Smooth changes**: if the propagators of two spaces of residual fields without hidden faces
differ by a smooth form, the state of a reduction of the one to the other changes into the state of
the other, by an exact term. -/
theorem isStateChange_of_smooth (h : IsBFOrSplitChernSimons V S C)
    (hW : HiddenFacesVanish (V P) W.gaugeData) (hW' : HiddenFacesVanish (V P) W'.gaugeData)
    {γ : P.PairForm (m + 1)}
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → W'.propagator z = W.propagator z + γ z)
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsNormalisedState (V P) (reducedSpace hM hK) φ) (hψ : IsNormalisedState (V P) W' ψ) :
    IsExactState (V P) W' (ψ - φ) ∧
      IsStateChange (V P) W' (reducedSpace hM hK).propagator W'.propagator φ ψ := by
  have hn := m.succ_ne_zero
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hU := isUnimodular_of_isBFOrSplitChernSimons h P
  have hwords := fun G => hasBoundedWords_of_isBFOrSplitChernSimons h P G
  have hR := hiddenFacesVanish_reducedSpace h hM hK hW
  have hc := isSameComplex_reducedSpace hM hK
  replace hγ := hγ.sub (isSmoothForm_kernelShift W K)
  replace he : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      W'.propagator z = (reducedSpace hM hK).propagator z + (γ - kernelShift W K) z :=
    fun z hz => (he z hz).trans (by
      show _ = W.propagator z + kernelShift W K z + (γ z - kernelShift W K z)
      abel)
  obtain ⟨ζ, h₁, h₂, h₃, h₄⟩ := exists_primitive_state_of_smooth hc hcme hU
    (fun μ χ χd hμ => hiddenFacesVanish_add_smooth h (G := (reducedSpace hM hK).gaugeData) rfl
      (reducedSpace hM hK).smooth_propagator hR μ χ χd hμ) hγ he
  -- the operators of the two propagators agree
  have hη : ∀ F : List (W'.gaugeData.variables ι).Point → StateRing,
      masterOperator (V P) { W'.gaugeData with eta := W'.propagator } P.boundaryOrientation F =
        masterOperator (V P) { W'.gaugeData with eta := (reducedSpace hM hK).propagator }
          P.boundaryOrientation F := fun F =>
    masterOperator_eq_of_propagator_eq_add (V := V P) (W := reducedSpace hM hK) (W' := W') hγ he
      (G := W'.gaugeData) rfl F
  have hop := masterOperator_reducedSpace_of_smooth hM hK (V := V P) hγ he
  have heq : (1 : StateRing) • W'.state (V P) - (reducedSpace hM hK).state (V P) =
      masterOperator (V P) W'.gaugeData P.boundaryOrientation ζ := by
    rw [← hop, h₄, one_smul]
    exact congrArg (· - (reducedSpace hM hK).state (V P)) (state_reducedSpace_withForms hM hK).symm
  obtain ⟨hφm, hφc⟩ := mem_and_closed_of_isNormalisedState h hR hφ
  obtain ⟨hψm, hψc⟩ := mem_and_closed_of_isNormalisedState h hW' hψ
  obtain ⟨κ₁, f, hκ₁, hf, rfl⟩ := id hφ
  obtain ⟨κ, f', hκ, hf', rfl⟩ := hψ
  obtain rfl : κ = κ₁ := (isTorsionFactor_eq_of_reducedSpace
    (fun _ b => exists_isRelativeTorsion_of_bases b) h3 hM hK hκ₁ hκ).symm
  have hfb := mem_boundedOrderStates_of_hiddenFacesVanish h hR hf
  have hfb' := mem_boundedOrderStates_of_hiddenFacesVanish h hW' hf'
  obtain ⟨h1, hzw, -, -⟩ := exists_sumsTo_one
  obtain ⟨x, hx, hxd, himage⟩ := exists_isFormalImage_sub_valueAtOne (G := W'.gaugeData) hn
    P.isClopen_aPart (arity_eq_three_of_isBFOrSplitChernSimons h P) (hwords _) h1 hzw
    (hasWeightBound_state (V P) h3 W') (hasWeightBound_state (V P) h3 (reducedSpace hM hK)) hf' hf
    h₁ h₂ h₃ heq
  rw [one_smul] at himage
  obtain ⟨ξ, hξ, hξd, himage'⟩ := RegularPrimitive.exists_mem_boundedOrderStates_primitive W' hn
    hcme hU hW' h3 hx hxd (Submodule.sub_mem _ hfb' hfb) himage
  have hexact := isFormalImage_masterOperator_series_smul W' W'.propagator hn h3 (hwords _) hξ
    himage' κ
  rw [smul_sub] at hexact
  obtain ⟨Ω, hΩ⟩ := exists_boundaryEndomorphism_model h hW'
  replace hξ := Submodule.smul_mem _ κ hξ
  replace hξd : HasDegree (-1) (κ • ξ) := fun l hl => by rw [Pi.smul_apply, hξd l hl, smul_zero]
  exact ⟨⟨_, hξ, hξd, hexact⟩, (isStateChange_congr (V P) W' (η := W'.propagator)
    (η₁ := (reducedSpace hM hK).propagator) (η' := W'.propagator) (η₂ := W'.propagator)
    (fun F => funext fun l => add_left_cancel (congrFun (hη F) l)) fun _ => rfl).1
    (isStateChange_of_exact hn h3 hΩ hφm ((BoundaryGerm.isFormalImage_congr hop _ 0).1 hφc) hψm hψc
      hξ hξd hexact)⟩

omit hM hK in
/-- **A pushforward along a smooth change is the state there up to an exact term**: the propagators
of the two spaces of residual fields differ by a smooth form, and they have no hidden faces. -/
theorem isExactState_pushforward_of_smooth (h : IsBFOrSplitChernSimons V S C)
    (hW : HiddenFacesVanish (V P) W.gaugeData) (hW' : HiddenFacesVanish (V P) W'.gaugeData)
    {γ : P.PairForm (m + 1)}
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → W'.propagator z = W.propagator z + γ z)
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsPushforwardState (V P) W W' M φ) (hψ : IsNormalisedState (V P) W' ψ) :
    IsExactState (V P) W' (ψ - φ) := by
  have hM : IsResidualReduction W W' M := by
    obtain ⟨κ, κ₀, Ψ₀, f, hM, -⟩ := hφ
    exact hM
  obtain ⟨K, hK⟩ := exists_isReducedKernel hM
  obtain ⟨ψ₁, hψ₁⟩ := exists_isNormalisedState_model (reducedSpace hM hK) h
  have hn := m.succ_ne_zero
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  have hwords := fun G => hasBoundedWords_of_isBFOrSplitChernSimons h P G
  have hR := hiddenFacesVanish_reducedSpace h hM hK hW
  obtain ⟨Ω, hΩ⟩ := exists_boundaryEndomorphism_model h hR
  obtain ⟨hm, hc⟩ := mem_and_closed_of_isNormalisedState h hR hψ₁
  obtain ⟨ξ, hξ, hξd, hx⟩ := (isStateChange_reducedSpace hM hK hn h3 (hwords _)
    (satisfiesCME_of_isBFOrSplitChernSimons h P) (isUnimodular_of_isBFOrSplitChernSimons h P) hW
    (fun _ hf => mem_stateSpace_of_isValueAtOne h hW hf) hΩ hφ hψ₁ hm hc).1
  have hop := masterOperator_reducedSpace_of_smooth hM hK (V := V P)
    (hγ.sub (isSmoothForm_kernelShift W K)) fun z hz => (he z hz).trans (by
      show _ = W.propagator z + kernelShift W K z + (γ z - kernelShift W K z)
      abel)
  have h₁ : IsExactState (V P) W' (ψ₁ - φ) :=
    ⟨ξ, hξ, hξd, (BoundaryGerm.isFormalImage_congr hop ξ _).1 hx⟩
  have := (isStateChange_of_smooth hM hK h hW hW' hγ he hψ₁ hψ).1.smul_add_smul hn h3 (hwords _)
    h₁ 1 1
  rwa [one_smul, one_smul, sub_add_sub_cancel] at this

end Reduced

end StatementNotions.BVBFV
