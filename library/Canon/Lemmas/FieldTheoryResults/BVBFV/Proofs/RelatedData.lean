/-
Changes of gauge-fixing data without hidden faces.
-/
import Canon.FieldTheoryResults.BVBFV.Proofs.SymmetricChange

/-!
# Changes of data without hidden faces

A change of gauge-fixing data has configuration spaces of its own, those of the data in between, and
the state changes by an exact term if their hidden faces contribute zero.  In BF theory they do so
for any two data, in split Chern–Simons theory for data whose propagators are symmetric up to smooth
forms, and in both if the propagator keeps its singularity.

## Main results

* `FieldTheoryResults.BVBFV.exists_data_between`: the data in between, and when they have no hidden faces.
-/

open Manifold
open scoped Manifold ContDiff
open BVBFV StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type}
  [DecidableEq ι] {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}

/-- **The data in between have no hidden faces** for any two data of BF theory, for two
symmetric ones of split Chern–Simons theory, and from data without hidden faces to others whose
propagator has the same singularity.  The two propagators differ by a form `d θ` and a smooth form,
and the data in between have the propagators `η + d (f θ)` for the functions `f` of the first point;
each graph of more than two vertices that collapses in the bulk contributes zero to them. -/
theorem exists_data_between (h : IsBFOrSplitChernSimons V S C) (W W' : ResidualSpace P)
    (hW : W ∈ S P ∧ W' ∈ S P ∨ HiddenFacesVanishBeyondTwo (V P) W.gaugeData ∧
      ∃ γ, IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
        ∀ x : P.M × P.M, x.1 ≠ x.2 → W'.propagator x = W.propagator x + γ x) :
    ∃ θ : P.PairForm m, IsSmoothOnTwoPoints P θ ∧
      (∃ γ, IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
        ∀ x : P.M × P.M, x.1 ≠ x.2 → W'.propagator x = W.propagator x +
          extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ x + γ x) ∧
      ∀ f : P.M → ℝ, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f → ∃ U : ResidualSpace P,
        HiddenFacesVanishBeyondTwo (V P) U.gaugeData ∧ U.propagator = W.propagator +
          extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) fun x => f x.1 • θ x := by
  obtain ⟨hW, hW'⟩ | ⟨hW, γ, hγ, h'⟩ := hW
  · obtain ⟨θ, hθ, ⟨O, hO, γ, hγ, h'⟩, hf⟩ := exists_localised h W W'
    obtain rfl : O = Set.univ := by simpa using hO
    exact ⟨θ, hθ, ⟨γ, hγ, fun x => h' x (by simp)⟩, fun f hf' =>
      (hf f hf').imp fun U hU => ⟨hU.1 hW hW', hU.2⟩⟩
  · have h₀ : extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (0 : P.PairForm m) = 0 := by
      simpa using extDeriv_smul (I := (𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (0 : ℝ)
        (0 : P.PairForm m)
    refine ⟨0, isSmoothOnTwoPoints_of_isSmoothForm isSmoothForm_zero,
      ⟨γ, hγ, fun x hx => by rw [h₀, h' x hx]; simp⟩, fun f _ => ⟨W, hW, ?_⟩⟩
    simp only [Pi.zero_apply, smul_zero]
    exact (add_eq_left.2 h₀).symm

end FieldTheoryResults.BVBFV
