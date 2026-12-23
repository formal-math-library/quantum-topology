/-
Twisted intersection matrices of a 4-manifold.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Manifold.FundamentalCycle
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Twisted intersection matrices

A character of a space `W` with values in `ℤ/m × ℤ`, given by a singular `1`-cocycle `a`, makes
`ℂ[t, t⁻¹]` a local coefficient system: an edge `e` acts by the monomial of `a e`.  Over the
rational functions the relative cohomology `H²(W, ∂W)` with these coefficients is a finite
dimensional space when `W` is compact, and the twisted cup product on a fundamental cycle is the
twisted intersection form of `W`.

## Main definitions

* `Knot.IsTwistedIntersectionMatrix oW a z A`: the matrix `A` is that of this form of the compact
  oriented 4-manifold `(W, oW)` in a basis.
-/

open scoped LaurentPolynomial Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Set

noncomputable section

namespace Knot

namespace IsTwistedIntersectionMatrix

variable {X : Type} [TopologicalSpace X]

/-- The monomial `e^{2πi x/m} tᵏ` of the element `(x, k)` of `ℤ/m × ℤ`: the action of that element
on `ℂ[t, t⁻¹]`. -/
def monomial {m : ℕ} (x : ZMod m × ℤ) : ℂ[T;T⁻¹] :=
  LaurentPolynomial.C (Complex.exp (2 * Real.pi * Complex.I * x.1.val / m)) *
    LaurentPolynomial.T x.2

/-- The involution of `ℂ[t, t⁻¹]`: complex conjugation of the coefficients and `t ↦ t⁻¹`. -/
def conjugate (f : ℂ[T;T⁻¹]) : ℂ[T;T⁻¹] :=
  LaurentPolynomial.invert (AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ) f)

/-- The coboundary of twisted cochains for the cocycle `a`: on a simplex the face opposite the
vertex `0` is carried back along the edge from `0` to `1`. -/
def twistedCoboundary {m k : ℕ} (a : singularCochain X (ZMod m × ℤ) 1)
    (φ : singularCochain X ℂ[T;T⁻¹] k) : singularCochain X ℂ[T;T⁻¹] (k + 1) := fun σ =>
  monomial (a ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 (k + 1)).op σ)) *
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) +
    ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i.succ : ℕ)) • φ ((TopCat.toSSet.obj (TopCat.of X)).δ i.succ σ)

/-- The twisted relative `2`-cocycles of `(X, S)`: the cochains that vanish on the simplices in
`S` and have twisted coboundary zero. -/
def twistedCocycles {m : ℕ} (S : Set X) (a : singularCochain X (ZMod m × ℤ) 1) :
    Set (singularCochain X ℂ[T;T⁻¹] 2) :=
  {φ | φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 2 ∧ twistedCoboundary a φ = 0}

/-- The twisted relative `2`-coboundaries of `(X, S)`: the twisted coboundaries of the
`1`-cochains that vanish on the simplices in `S`. -/
def twistedCoboundaries {m : ℕ} (S : Set X) (a : singularCochain X (ZMod m × ℤ) 1) :
    Set (singularCochain X ℂ[T;T⁻¹] 2) :=
  {φ | ∃ η ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 1, twistedCoboundary a η = φ}

/-- The twisted intersection number of two `2`-cochains on a `4`-chain `z`: the value of the first
on the front face, times the conjugate of `carriedBack`, the value of the second on the back face
carried along the edge from the vertex `0` to the vertex `2`.  So it is conjugate linear in the
second cochain. -/
def twistedPairing {m : ℕ} (a : singularCochain X (ZMod m × ℤ) 1) (z : singularChain X 4)
    (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) : ℂ[T;T⁻¹] :=
  Finsupp.linearCombination ℤ (fun σ =>
    let carriedBack : ℂ[T;T⁻¹] := monomial (a ((TopCat.toSSet.obj (TopCat.of X)).δ 1
        ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ))) *
      ψ ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 4).op σ)
    φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ) * conjugate carriedBack) z

/-- The matrix `A` is that of the twisted intersection numbers on the chain `z` of twisted
relative `2`-cocycles of `(X, S)` whose classes form a basis of the twisted relative cohomology
over the rational functions. -/
def IsBasisMatrix {m : ℕ} (S : Set X) (a : singularCochain X (ZMod m × ℤ) 1)
    (z : singularChain X 4) {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) : Prop :=
  0 < m ∧
  a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1 ∧
    ∃ φ : Fin k → singularCochain X ℂ[T;T⁻¹] 2,
      (∀ i, φ i ∈ twistedCocycles S a) ∧ (∀ i j, A i j = twistedPairing a z (φ i) (φ j)) ∧
      (∀ ψ ∈ twistedCocycles S a, ∃ (c : ℂ[T;T⁻¹]) (b : Fin k → ℂ[T;T⁻¹]), c ≠ 0 ∧
        (fun σ => c * ψ σ - ∑ i, b i * φ i σ) ∈ twistedCoboundaries S a) ∧
      ∀ b : Fin k → ℂ[T;T⁻¹], (fun σ => ∑ i, b i * φ i σ) ∈ twistedCoboundaries S a → b = 0

end IsTwistedIntersectionMatrix

open IsTwistedIntersectionMatrix

/-- The matrix `A` over `ℂ[t, t⁻¹]` is a **twisted intersection matrix** of the compact oriented
4-manifold `(W, oW)` for the character given by the cocycle `a`, read on the fundamental cycle
`z` of `W` relative to its boundary: there are twisted `2`-cocycles `φ₁, …, φ_k` relative to the
boundary whose classes form a basis of the twisted relative cohomology over the rational
functions, and `A i j` is the twisted intersection number of `φᵢ` and `φⱼ` on `z`, linear in the
first and conjugate linear in the second.

The twisted intersection matrices are exactly the matrices of the hermitian intersection form on the
twisted homology group `ℂ(t) ⊗ H₂(Y; ℂ)`, in the bases that consist of classes of the cover `Y` of
`W` that belongs to the character: `Checks.TwistedIntersection.exists_basis_coverIntersectionForm`.
The 4-manifolds that Casson and Gordon use have such matrices
(`Knot.IsCassonGordonBoundingPair.exists_isTwistedIntersectionMatrix`), and these are nonsingular
and hermitian (`Knot.IsCassonGordonBoundingPair.det_ne_zero_and_isHermitian`).

See more: livingston-survey-knot-concordance p.9
Convention: the form is read on relative cohomology, Poincaré dual to twisted homology; the order `m` of the cyclic factor is positive, its generator acts by `exp (2πi/m)`, the infinite one by `t`, and the form is conjugate linear in its second argument. -/
def IsTwistedIntersectionMatrix {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {m : ℕ}
    (oW : Manifold.Orientation (𝓡∂ 4) W) (a : singularCochain W (ZMod m × ℤ) 1)
    (z : singularChain W 4) {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) : Prop :=
  T2Space W ∧ CompactSpace W ∧ Manifold.IsFundamentalCycle oW z ∧
    IsBasisMatrix ((𝓡∂ 4).boundary W) a z A

end Knot
