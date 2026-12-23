/-
The vanishing of the Casson–Gordon Witt class invariant of a knot.
-/
import Canon.Knot.CassonGordonSignature
import Mathlib.Algebra.IsPrimePow
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Vanishing of the Casson–Gordon invariant `τ`

Let `M` be the `q`-fold cyclic cover of the 3-sphere branched along a knot `K`, with `q` a prime
power, and let `χ` be a character of `H₁(M; ℤ)` of prime power order.  The invariant `τ(K, χ)`
lies in the rationalised Witt group of hermitian forms over `ℂ(t)`: it is the class of the twisted intersection form of a
bounding pair, less that of the ordinary form, divided by the number of boundary copies.  Here it
is said when it vanishes: some positive multiple of that difference is metabolic.

## Main definitions

* `Knot.HasZeroCassonGordonTau K o p χ`: the invariant `τ(K, χ)` is zero.
-/

open scoped Manifold ContDiff LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set

noncomputable section

namespace Knot

namespace HasZeroCassonGordonTau

/-- The hermitian form over `ℂ[t, t⁻¹]` of a matrix: linear in the first vector and conjugate
linear in the second. -/
def hermitianValue {ι : Type} [Fintype ι] (B : Matrix ι ι ℂ[T;T⁻¹]) (v w : ι → ℂ[T;T⁻¹]) :
    ℂ[T;T⁻¹] :=
  ∑ i, ∑ j, v i * B i j * IsTwistedIntersectionMatrix.conjugate (w j)

/-- The nonsingular hermitian form of the matrix `B` is metabolic over the rational functions: it
vanishes on a subspace of half the dimension, spanned by vectors with Laurent polynomial
coordinates. -/
def IsMetabolicForm {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ[T;T⁻¹]) : Prop :=
  B.det ≠ 0 ∧ ∃ (d : ℕ) (v : Fin d → ι → ℂ[T;T⁻¹]), 2 * d = Fintype.card ι ∧
    LinearIndependent ℂ[T;T⁻¹] v ∧ ∀ i j, hermitianValue B (v i) (v j) = 0

/-- The matrix of `N` copies of the difference of the form of `A` and of a form of signature `s`
over the constants: `N` blocks `A` and `N * |s|` diagonal entries equal to `-sign s`. -/
def differenceMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (s : ℤ) (N : ℕ) :
    Matrix (Fin N × (Fin k ⊕ Fin s.natAbs)) (Fin N × (Fin k ⊕ Fin s.natAbs)) ℂ[T;T⁻¹] :=
  fun x y => if x.1 = y.1 then
    match x.2, y.2 with
    | .inl i, .inl j => A i j
    | .inr i, .inr j => if i = j then -(s.sign : ℂ[T;T⁻¹]) else 0
    | _, _ => 0
  else 0

end HasZeroCassonGordonTau

open HasZeroCassonGordonTau

/-- The **Casson–Gordon invariant `τ(K, χ)` is zero**: for a prime power `q` the map `p : M → S³`
is the `q`-fold cyclic cover branched along `K`, the character `χ` has values in `ℤ/m` with `m` a
prime power, and some bounding pair `(W, a)` of the surgery of `M` with the character `χ` has a
twisted intersection matrix `A` and signature `s` such that, for some `N > 0`, the sum of `N` copies of the form of `A`
minus `N` copies of the ordinary intersection form, which has the class `s ⟨1⟩` over `ℂ(t)`, is
metabolic.  So the class of the difference is zero in the Witt group of `ℂ(t)` tensored with `ℚ`,
whatever the number of boundary copies by which it is divided.  With prime power orders every
signature invariant, from any bounding pair, is then zero.

See more: livingston-survey-knot-concordance p.10
See more: livingston-survey-knot-concordance p.9
Convention: a relation, read from some bounding pair, independence of it being the source's theorem; over `ℂ(t)` the ordinary form becomes its Witt equal signature times `⟨1⟩`; rationally zero means a positive multiple is zero; false outside prime power degree and order, where the source has no invariant. -/
def HasZeroCassonGordonTau {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {m : ℕ}
    (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m) : Prop :=
  (∃ q : ℕ, IsPrimePow q ∧ IsSmoothCyclicBranchedCover q K o p) ∧ IsPrimePow m ∧
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
    (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ)
    (z : singularChain W 4) (a : singularCochain W (ZMod m × ℤ) 1) (k : ℕ)
    (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (s : ℤ) (N : ℕ),
    IsCassonGordonBoundingPair K o p χ oW r z a ∧
      IsTwistedIntersectionMatrix oW a z A ∧
      Manifold.IsSignature 1 oW s ∧ 0 < N ∧ IsMetabolicForm (differenceMatrix A s N)

end Knot
