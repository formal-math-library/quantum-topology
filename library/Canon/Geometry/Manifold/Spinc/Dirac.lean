/-
The spin-c Dirac operator of a unit vector field on a three-manifold with a frame, in the model
of the Pauli matrices.
-/
import Mathlib.Analysis.Matrix.Normed
import Canon.Geometry.Manifold.Spinc.Frame
import Canon.Manifold.FrameCalculus

/-!
# The spin-c Dirac operator in the model of the Pauli matrices

Let `M` be a three-manifold with a global frame `e` of vector fields, `g` the metric for which it
is orthonormal, and `u` a unit vector field with components `u_j` in the frame.  The matrix
`P = (1 + u·σ) / 2`, with `u·σ = ∑ u_j σ_j` for the Pauli matrices `σ_j`
(`SpincFrame.pauli`), is at each point the orthogonal projection of `ℂ²` onto a line `L_u`, and
the spin-c structure of `u` has the spinor bundle `S = ℂ² ⊗ L_u`.

Tensors in `ℂ² ⊗ ℂ²` are written as `2 × 2` matrices, `φ ⊗ s` being the matrix `φ sᵀ`: a matrix
`a` acts on the first factor by `Ψ ↦ a Ψ` and on the second by `Ψ ↦ Ψ aᵀ`.  So the sections of
`S` are the matrix fields `Ψ` with `Ψ Pᵀ = Ψ`.

## Main definitions

* `SpincFrame.pauliVector v`: the matrix `v·σ`.
* `SpincFrame.lineProjection he u x`: the projection `P = (1 + u·σ) / 2` at `x`.
* `SpincFrame.frameCovariantDerivative he u b Ψ j x`: the covariant derivative `∇^A_{e j} Ψ`.
* `SpincFrame.diracOperator he u b Ψ`: the spin-c Dirac operator `D_A Ψ = ∑ c(e j) ∇^A_{e j} Ψ`.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Manifold

noncomputable section

namespace SpincFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The matrix `v·σ = ∑ v_j σ_j` of a vector with the real components `v_j`, for the Pauli
matrices `σ_j`. -/
def pauliVector (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j, (v j : ℂ) • pauli j

/-- The matrix `P = (1 + u·σ) / 2` at the point `x`, where `u·σ = ∑ u_j σ_j` for the components
`u_j` of the vector `u x` in the frame `e` (`SpincFrame.pauliVector`).  When `u x` has unit
length it is the orthogonal projection of `ℂ²` onto the line `L_u` on which `u·σ` is the
identity. -/
def lineProjection (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + pauliVector fun j => he.coeff j x (u x))

/-- The covariant derivative `∇^A_{e j} Ψ` at `x` of a field `Ψ` with values in
`ℂ² ⊗ ℂ²`, written as `2 × 2` matrices, for the spin-c connection of `S = ℂ² ⊗ L_u` built from
the Levi-Civita connection of the frame and the connection `P ∘ d + i b` of `L_u`.  On the first
factor it is the spin connection `d + (1/2) ∑_{k<l} ω_kl c(e k) c(e l)`, with
`ω_kl (e j) = g (∇_{e j} e k, e l)` (`Manifold.frameLeviCivitaCoeff`) and `c(e k) = -i σ_k`; on
the second factor it is `P ∘ d + i b`, so that
`∇^A_{e j} Ψ = (e j Ψ + (1/2) ∑_{k<l} ω_kl (e j) c(e k) c(e l) Ψ) Pᵀ + i b (e j) Ψ`. -/
def frameCovariantDerivative (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (b : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (Ψ : M → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) (x : M) : Matrix (Fin 2) (Fin 2) ℂ :=
  (frameDeriv e j Ψ x + (1 / 2 : ℂ) • ∑ k, ∑ l with k < l,
      (frameLeviCivitaCoeff he j k l x : ℂ) •
        ((-Complex.I • pauli k) * (-Complex.I • pauli l) * Ψ x)) * (lineProjection he u x)ᵀ
    + (Complex.I * (b x (e j x) : ℂ)) • Ψ x

/-- The spin-c Dirac operator `D_A` of the spin-c structure of the unit vector field `u` on a
three-manifold with the frame `e`, orthonormal for the metric, and of the real one-form `b`:
`D_A Ψ = ∑_j c(e j) ∇^A_{e j} Ψ`.  The spinor bundle is `S = ℂ² ⊗ L_u`, where `L_u` is the image
of the projection `P = (1 + u·σ) / 2` (`SpincFrame.lineProjection`); its sections are the fields
`Ψ` of `2 × 2` matrices with `Ψ Pᵀ = Ψ`.  The connection `∇^A` of `S`
(`SpincFrame.frameCovariantDerivative`) is built from the Levi-Civita connection and the
connection `P ∘ d + i b` of `L_u`, whose tensor square is the connection `A` of the determinant
line `L_u ⊗ L_u`, and Clifford multiplication by `e j` is `c(e j) = -i σ_j` on the first
factor.  The operator is given on all matrix fields; it maps sections of `S` to sections of `S`.

See more: bohn-intro-sw-3-manifolds p.175
Convention: frame model: the metric is the one making `e` orthonormal; `ℂ² ⊗ ℂ²` as `2 × 2` matrices, `φ ⊗ s ↦ φ sᵀ`, so sections of `S` are the `Ψ` with `Ψ Pᵀ = Ψ`; given for every field `u` (`P` is a projection when `u` has unit length) and every `Ψ`, a missing derivative being `0`. -/
def diracOperator (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (Ψ : M → Matrix (Fin 2) (Fin 2) ℂ) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j, (-Complex.I • pauli j) * frameCovariantDerivative he u b Ψ j x

end SpincFrame
