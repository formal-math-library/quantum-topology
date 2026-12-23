/-
States along two changes of the singularity of the propagator.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.IdentityPushforward
import Canon.FieldTheoryResults.BVBFV.Proofs.SingularChange

/-!
# Two changes of the propagator

If pushforwards along a single change of the singularity of the propagator are states up to the
quotients of a function of the data, then so are pushforwards along two changes: the first goes to
data with the fields of the end, and the state there is its own pushforward along the second.

## Main results

* `StatementNotions.BVBFV.exists_areEquivalentUpTo_of_changes`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι]

/-- **Changes of states do not see the propagator of the space**, only its fields. -/
theorem isStateChange_of_primitiveShift {V : Interaction (m + 1) P.M ι} {W : ResidualSpace P}
    {θ : P.PairForm m} {hθ : IsSmoothOnTwoPoints P θ} {hparts : VanishesOnParts P univ θ} {t : ℝ}
    {η η' : P.PairForm (m + 1)} {φ ψ : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (h : IsStateChange V (primitiveShift W hθ hparts t) η η' φ ψ) : IsStateChange V W η η' φ ψ :=
  ⟨h.1, fun hN => (h.2 hN).imp fun ξ hξ => ⟨hξ.1, hξ.2.1, (BoundaryGerm.isFormalImage_congr
    (masterOperator_eta_eq_of_isEmpty (V := V) (W := W)
      (primitiveShift W hθ hparts t).propagator) ξ _).1 hξ.2.2⟩⟩

variable
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}
  {W W₀ W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}
  {F : ResidualSpace P → LaurentSeries ℂ}

open Classical in
/-- **Pushforwards along two changes of the singularity** of the propagator, from that of `W` to
that of `W₀` and on to that of `W'`, are states up to the quotients of `F`, if those along one
change are. -/
theorem exists_areEquivalentUpTo_of_changes (h : IsBFOrSplitChernSimons V S C)
    (hF : ∀ W, F W ∈ framingConstants)
    (hpush : ∀ (W W' : ResidualSpace P) (M : Bool → W'.Res → W.Res → ℝ) φ,
      HiddenFacesVanish (V P) W.gaugeData → HiddenFacesVanish (V P) W'.gaugeData →
        ChangesTo (V P) W W'.propagator → IsPushforwardState (V P) W W' M φ →
          ∃ ψ, IsNormalisedState (V P) W' ψ ∧
            AreEquivalentUpTo (V P) W.propagator W' {F W' / F W} φ ψ)
    (hW : HiddenFacesVanish (V P) W.gaugeData) (hW' : HiddenFacesVanish (V P) W'.gaugeData)
    (h₁ : ChangesTo (V P) W W₀.propagator) (h₂ : ChangesTo (V P) W' W₀.propagator)
    (h₃ : ∀ R : ResidualSpace P, AgreeUpToSmooth R.propagator W₀.propagator →
      ChangesTo (V P) R W'.propagator)
    {φ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsPushforwardState (V P) W W' M φ) :
    ∃ ψ, IsNormalisedState (V P) W' ψ ∧
      AreEquivalentUpTo (V P) W.propagator W' {F W' / F W} φ ψ := by
  obtain ⟨θ, hθ, hparts, hlocal, hη⟩ := h₂
  let R := primitiveShift W' hθ hparts 1
  have hR₀ : AgreeUpToSmooth R.propagator W₀.propagator :=
    (hη.trans (agreeUpToSmooth_primitiveShift (.refl _) hθ hparts)).symm
  have hR : HiddenFacesVanish (V P) R.gaugeData :=
    hiddenFacesVanish_primitiveShift W' hθ hparts hlocal 1
  obtain ⟨ψ₁, hψ₁, e₁⟩ := hpush W R M φ hW hR
    (h₁.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, hR₀.trans h.2.2.2⟩) hφ
  obtain ⟨ψ, hψ, e₂⟩ := hpush R W' _ ψ₁ hR hW' (h₃ R hR₀) hψ₁.isPushforwardState
  have hn := ne_zero_of_isBFOrSplitChernSimons h
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  have hwords := hasBoundedWords_of_isBFOrSplitChernSimons h P W'.gaugeData
  have hdiv : ∀ X Y, F X / F Y ∈ framingConstants := fun X Y =>
    div_eq_mul_inv (F X) (F Y) ▸ mul_mem_framingConstants (hF X) (inv_mem_framingConstants (hF Y))
  have s₁ := isStateChange_of_primitiveShift ((areEquivalentUpTo_singleton (hdiv R W)).1 e₁)
  have s₂ := ((areEquivalentUpTo_singleton (hdiv W' R)).1 e₂).series_smul hn h3 hwords (F R / F W)
  refine ⟨ψ, hψ, (areEquivalentUpTo_singleton (hdiv W' W)).2 ?_⟩
  have hs := s₁.trans hn h3 hwords s₂
  rwa [smul_smul, div_mul_div_comm, mul_comm (F R), mul_div_mul_right _ _
    (ne_zero_and_order_eq_zero (hF R)).1] at hs

end StatementNotions.BVBFV
