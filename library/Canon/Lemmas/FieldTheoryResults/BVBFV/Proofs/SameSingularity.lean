/-
States of gauge-fixing data whose propagators have the same singularity.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.HiddenFaces
import Canon.FieldTheoryResults.BVBFV.Proofs.FramingFactor
import Canon.FieldTheoryResults.BVBFV.Proofs.ModelStates

/-!
# Data with the same singularity

The states of BF theory and of split Chern–Simons theory depend on the gauge-fixing data.  If the
propagators of two data differ by a smooth form, the states differ by an exact term alone: the
boundary operator is the same for both, and no factor comes in.

## Main results

* `FieldTheoryResults.BVBFV.exists_exact_pushforward`: pushforwards of a state to such data.
-/

open Manifold
open scoped Manifold ContDiff
open BVBFV StatementNotions.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι] [hd : DecidableEq ι]
  {V : ∀ P : PolarisedManifold (m + 1), BFLikeTheory (m + 1) P.M (1 : ι → ℤ)}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}

/-- **Data with the same singularity have one state up to an exact term.**  In both theories let the
propagators of `W` and `W'` differ by a smooth form, `W` having no hidden faces.  Then every
pushforward `φ` of the state of `W` to the residual fields and data of `W'` differs from the state
`ψ` there by `(ħ² Δ + Ω) ξ` for a state `ξ` of degree `-1`. -/
theorem exists_exact_pushforward
    (h : IsBFOrSplitChernSimons (fun P => (V P).toInteraction) S C) {W W' : ResidualSpace P}
    (hW : HiddenFacesVanishBeyondTwo (V P).toInteraction W.gaugeData) {γ : P.PairForm (m + 1)}
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (hη : ∀ x : P.M × P.M, x.1 ≠ x.2 → W'.propagator x = W.propagator x + γ x)
    {M : Bool → W'.Res → W.Res → ℝ} {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {φ ψ : List (compositeSpace (m + 1) P.N ι W'.Res P.aPart W'.deg).Point → LaurentSeries ℂ}
    (hφ : W.IsPushforwardState (V P) W' M L φ) (hψ : W'.IsSummedState (V P) ψ) :
    ∃ ξ ∈ boundedOrderStates ι W'.Res P.aPart W'.deg P.boundaryOrientation,
      HasDegree (-1) ξ ∧ IsFormalImage (W'.masterOperator (V P)) ξ (ψ - φ) := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have h₀ := W.hiddenFacesVanish_of_bulkFace (Nat.le_add_left 1 m)
    ((V P).isUnimodular_toInteraction.1 (isUnimodular_of_isBFOrSplitChernSimons h P))
    ((W.hiddenFacesVanishBeyondTwo_iff_bulkFace (V P)).1 hW)
  obtain ⟨ξ, hξ, hd, hx⟩ := isExactState_pushforward_of_smooth h h₀
    (hiddenFacesVanish_of_agree h h₀ ⟨Set.univ, Filter.univ_mem, γ, hγ, fun x _ => hη x⟩) hγ hη
    (isPushforwardState_iff.1 ⟨L, hφ⟩) (isSummedState_iff.1 hψ)
  exact ⟨ξ, hξ, hd, (isFormalImage_masterOperator_iff_master hξ.1.1).2 hx⟩

end FieldTheoryResults.BVBFV
