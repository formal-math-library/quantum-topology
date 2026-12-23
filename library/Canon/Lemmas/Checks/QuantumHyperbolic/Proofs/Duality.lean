/-
The duality of the quantum hyperbolic invariants.
-/
import Canon.Lemmas.Checks.QuantumHyperbolic.Witnesses.Conjugate
import Canon.QuantumHyperbolic.StateSum.Proofs.Invariance

/-!
# The duality of the quantum hyperbolic invariants

Reversing the orientation of the manifold and conjugating the character conjugates the quantum
hyperbolic invariant, `H_N (-W, L, ρ*) = H_N (W, L, ρ)*` up to a sign and an `N`-th root of unity:
the duality property of Baseilhac and Benedetti, for all charged D-triangulations of the two
triples.

## Main results

* `Checks.QuantumHyperbolic.stateSum_duality`
-/

noncomputable section

open QuantumHyperbolic SpineCalculus SpineCalculus.Dilogarithm ComplexConjugate

namespace Checks.QuantumHyperbolic

variable {W : Type} [TopologicalSpace W] [ConnectedSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2}

/-- **Duality.**  Let `T` be a charged D-triangulation of the triple `(W, L, ρ)` and `T'` one of
`(W, L, ρ*)`, for the complex conjugate character `ρ*`.  For the opposite orientation of `W` the
state sum of `T'` is the complex conjugate of that of `T`, up to a sign and an `N`-th root of
unity. -/
theorem stateSum_duality (hW : TopManifold.IsClosedManifold 3 W)
    {μ ν : TopManifold.ROrientation ℤ 3 W} (hν : ∀ x, (ν.toFun x).val = -(μ.toFun x).val)
    (hL : IsTameLink L) (hne : L.Nonempty) (T : DTriangulation W L ρ)
    (T' : DTriangulation W L (conjPSL.comp ρ)) {N : ℕ} [NeZero N] (hN : Odd N) :
    ∃ ε ξ : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ ^ N = 1 ∧
      stateSum T' N ν = ε * ξ * conj (stateSum T N μ) :=
  ((phaseEq_stateSum_of_isClosedManifold hW ν hL hne (conjugate T) T' N hN).trans
    (exists_stateSum_conjugate T hW hν hN).phaseEq).exists_sign_mul hN

end Checks.QuantumHyperbolic

end
