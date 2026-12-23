/-
The canonical symplectic form of the cotangent bundle and the Hamiltonian flows on it.
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.CanonicalTwoForm
import Mathlib.Data.Rel

/-!
# The cotangent bundle as a symplectic manifold

## Main definitions

* `ComplementaryLemmas.cotangentSymplecticForm I M`: the canonical symplectic form of `T*M`.
* `ComplementaryLemmas.hamiltonianFlow I F t`: the time `t` map of the Hamiltonian flow of a function `F`
  on `T*M`.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The canonical symplectic form `ω = dθ` of the cotangent bundle `T*M`. Here `θ` is the canonical
one-form, whose value at a covector `p` is `p` applied to the derivative of the projection to `M`.
In the coordinates `(x, ξ)` of `T*M` the form `ω` is `dξ ∧ dx`.

See more: nadler-zaslow-constructible-fukaya p.25 ; standard
Convention: the sign is that of the source; many texts take `-dθ = dx ∧ dξ`. -/
def cotangentSymplecticForm : SymplecticForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) where
  toFun := Manifold.extDeriv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentOneForm I)
  contDiffWithinAt := by
    obtain ⟨τ, hτ⟩ := exists_symplecticForm_cotangentBundle I (M := M)
    exact hτ ▸ τ.contDiffWithinAt
  closed := by
    obtain ⟨τ, hτ⟩ := exists_symplecticForm_cotangentBundle I (M := M)
    exact hτ ▸ τ.closed
  nondegenerate := eq_zero_of_extDeriv_cotangentOneForm I

variable {M}

/-- The time `t` map of the Hamiltonian flow of a function `F` on the cotangent bundle `T*M`, as a
relation: the covectors related to `p` are the end points at time `t` of the solutions of
Hamilton's equations `x' = ∂F/∂ξ`, `ξ' = -∂F/∂x` that start at `p` at time `0`.

See more: nadler-zaslow-constructible-fukaya p.25 ; standard
Convention: it is a relation because the flow need not be complete: when the solution starting at
`p` ends before the time `t`, nothing is related to `p`. The solutions are the integral curves of
the vector field `v` with `dF(u) = ω(u, v)` for all `u`, for the canonical symplectic form `ω`.
Where `F` is not differentiable, `dF` has the default value `0`, and so has `v`. -/
def hamiltonianFlow (F : CotangentBundle I M → ℝ) (t : ℝ) :
    SetRel (CotangentBundle I M) (CotangentBundle I M) :=
  {p | ∃ c : ℝ → CotangentBundle I M,
    IsMIntegralCurveOn (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) c
      ((cotangentSymplecticForm I M).hamiltonianVectorField fun q => -F q) (uIcc 0 t) ∧
    c 0 = p.1 ∧ c t = p.2}

end ComplementaryLemmas
