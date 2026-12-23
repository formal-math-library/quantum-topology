/-
Constant factors of states on manifolds with boundary.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateChange

/-!
# Constant factors are changes of data where the boundary has points

The operators on the states of a manifold with boundary contain the constants, for example as
commutators of derivatives and fields.  So a change of data may multiply a state by any series in
`ħ` that starts with one.  On a closed manifold there are no such operators.

## Main results

* `Supplements.areEquivalentStates_series_smul`: **constant factors as changes of data.**
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

namespace Supplements

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W₀ W : ResidualSpace P}
  {φ φ' : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}

/-- **Constant factors are changes of data** if the boundary has points: a state equivalent to `φ`
may be multiplied by any series in `ħ` that starts with one. -/
theorem areEquivalentStates_series_smul [Nonempty P.N] (hn : n ≠ 0)
    (h : AreEquivalentStates V W₀ W φ φ') {w : LaurentSeries ℂ} (hw : ∀ e < 0, w.coeff e = 0)
    (hw₀ : w.coeff 0 = 1) : AreEquivalentStates V W₀ W φ (w • φ') := by
  obtain ⟨Ω, τ, Ψ, χ, h₀, h₁, hp, rfl, rfl⟩ := areEquivalentStates_iff.1 h
  have h1 := Set.right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨Ω', τ', Ψ', χ', c, hp', -, e₀, e₁, f₀, f₁⟩ :=
    areJoined_series_smul hn (hp.1 1 h1).2.2.1 (hp.2 1 h1).1 hw hw₀
  refine areEquivalentStates_iff.2 ⟨_, _, _, _, fun F => ?_, fun F => ?_,
    hp.join hp' e₀.symm f₀.symm, ?_, ?_⟩
  · rw [joinedPath_zero]
    exact h₀ F
  · rw [joinedPath_one, e₁]
    exact h₁ F
  · rw [joinedPath_zero]
  · rw [joinedPath_one, f₁]
    rfl

end Supplements
