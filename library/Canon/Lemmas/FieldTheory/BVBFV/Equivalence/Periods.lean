/-
The periods that determine the state of abelian BF theory up to exact terms.
-/
import Canon.FieldTheory.BVBFV.AbelianBF

/-!
# Period vectors

Let `S` be an action on residual fields `V` and the boundary fields of `P`.  A residual vector `w`
is a period vector of a closed form `Φ` on `M` and of its restriction `φ` to `∂₁M` if the point
`φ + w` is critical in the residual directions and the value of `S` on a closed `𝔹`-field `ψ` and
this point is the term `i/ħ σ ∫ ψ Φ` of the effective action.  The actions of a gauge fixing and of
a gluing have them, and the fibre integral keeps them.

## Main definitions

* `BVBFV.IsPeriodVector`: the period vectors.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)]

/-- `w` is a **period vector** of the form `Φ` on `M` and the field `φ` for the action `S`. -/
def IsPeriodVector (ħ : ℝ)
    (S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) {q : ℕ}
    (φ : formsOn P P.aPart q) (Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (w : V (1 - (q : ℤ))) : Prop :=
  (∀ (g : ℤ) (v : V g), S [leftPoint (boundaryFields P) v, ⟨Sum.inr (Sum.inl q), φ⟩] +
    S [leftPoint (boundaryFields P) v, leftPoint (boundaryFields P) w] = 0) ∧
  ∀ (p : ℕ), p + q = n → ∀ ψ : formsOn P P.bPart p, Manifold.extDeriv (𝓡 n) ψ.1 = 0 →
    S [⟨Sum.inr (Sum.inr p), ψ⟩, ⟨Sum.inr (Sum.inl q), φ⟩] +
        S [⟨Sum.inr (Sum.inr p), ψ⟩, leftPoint (boundaryFields P) w] =
      Complex.I / ħ * (((-1 : ℝ) ^ (n + p * (1 + q)) * boundaryWedgeIntegral ψ.1
        (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ) : ℝ) : ℂ)

end BVBFV
