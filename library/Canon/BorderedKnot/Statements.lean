/-
The Kauffman-state knot homology of Ozsváth and Szabó: statements.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Algebra.GradedEulerChar
import Canon.BorderedKnot.Complex
import Canon.BorderedKnot.Statements.HomotopyEquivalence
import Canon.BorderedKnot.VHomology
import Canon.Knot.Complement
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The Kauffman-state knot homology: statements

* `BorderedKnot.kauffmanStateComplex_assembled`: the algebras, the bimodules of the pieces and
  the complex assembled from them, with its basis of Kauffman states.
* `BorderedKnot.nonempty_homologyIso_of_isDiagramOf`: invariance of the homotopy type and of the
  homology.
* `BorderedKnot.gradedEulerChar_hatHomology_eq_alexander`: its Euler characteristic.
-/

open scoped Manifold LaurentPolynomial

namespace BorderedKnot

open DAOperations SliceAlgebra

set_option maxSynthPendingDepth 3

/-- Ozsváth–Szabó's Kauffman-state complex assembled from local bimodules.  The algebras
`B(m, k, S)` are differential graded algebras over the field with two elements, their
differentials of Maslov degree `-1` and their products additive in it, generated over
`F[U_1, …, U_m]` by the shifts `L_i`, `R_i` and by the `C_j` of the upward points, with
`C_j ^ 2 = 0` and `dC_j = U_j`.  The bimodules of the crossings, the maxima and the minima are
type DA bimodules adapted to their one-manifolds, and the algebra without strands is the field
itself.  The terminal module of the marked minimum is a type A module over `F[v]` without
operations of more than two arguments: its differential squares to zero, is a derivation of the
action of the algebra, and this action is associative; and it is adapted to the arc of that
minimum.  For every decorated sliced diagram of a knot the box tensor products taken slab by slab
are defined and end on a line of two points, one of them upward, and the product with the terminal
module is a bigraded complex of free modules over `F[v]`.  The complement has two regions more than
there are crossings, two of them at the marked edge, and the basis elements correspond one to one
to the Kauffman states, their gradings being the sums of the local ones.

Catalogue: qt-thm-w-ozsvathszabo-a-kauffman-state-chain-complex-asse

Convention: both terminal generators are in degree 0 (p.96); adaptedness of their module asks for finitely many generators over `F[v]`, not finite dimension (p.46); minima are reduced (≃ p.95's), on partial Kauffman states (p.100); rows run top down; bidegrees of the differential and `v` are in `IsComplex`.
First proved or stated (we believe): Ozsváth, Szabó (2016), Kauffman states, bordered algebras, and a bigraded knot invariant. -/
theorem kauffmanStateComplex_assembled :
    (∀ (m k : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 m →
      let d : SliceAlgebra m k S →ₗ[ZMod 2] SliceAlgebra m k S := differential
      let pure : PureElement m k S → SliceAlgebra m k S :=
        fun p => (Finsupp.single p 1 : PureElement m k S →₀ ZMod 2)
      ((∀ a, d (d a) = 0) ∧
        ∀ p q, (show PureElement m k S →₀ ZMod 2 from d (pure p)) q ≠ 0 →
          q.maslov = p.maslov - 1) ∧
      ((∀ a b, d (a * b) = d a * b + a * d b) ∧
        ∀ p q r, (show PureElement m k S →₀ ZMod 2 from pure p * pure q) r ≠ 0 →
          r.maslov = p.maslov + q.maslov) ∧
      (∀ j ∈ S, (genC j : SliceAlgebra m k S) * genC j = 0 ∧ d (genC j) = varU j) ∧
      (∀ i ∈ Finset.Icc 1 m, ∀ a : SliceAlgebra m k S, varU i * a = a * varU i) ∧
      Subring.closure
        (Set.range (fun x : IdemState m k => (idempotent x : SliceAlgebra m k S))
          ∪ varU '' (Finset.Icc 1 m : Set ℕ) ∪ rightShift '' (Finset.Icc 1 m : Set ℕ)
          ∪ leftShift '' (Finset.Icc 1 m : Set ℕ) ∪ genC '' (S : Set ℕ)) = ⊤) ∧
    (∀ (m k : ℕ) (S : Finset ℕ) (i : ℕ), S ⊆ Finset.Icc 1 m → 1 ≤ i → i + 1 ≤ m →
      ((positiveCrossing m k S i).IsDABimodule ∧
        (positiveCrossing m k S i).IsAdapted (crossingArcs i)) ∧
      ((negativeCrossing m k S i).IsDABimodule ∧
        (negativeCrossing m k S i).IsAdapted (crossingArcs i))) ∧
    (∀ (m k : ℕ) (S : Finset ℕ) (c : ℕ) (leftUp : Bool),
      S ⊆ Finset.Icc 1 m → 1 ≤ c → c ≤ m + 1 →
      (maximum m k S c leftUp).IsDABimodule ∧
        (maximum m k S c leftUp).IsAdapted (maximumArcs c)) ∧
    Nat.card (PureElement 0 0 ∅) = 1 ∧
    (∀ (m k : ℕ) (S : Finset ℕ) (c : ℕ),
      S ⊆ Finset.Icc 1 m → 1 ≤ c → c + 1 ≤ m → (c ∈ S ↔ c + 1 ∉ S) →
      ((minimum m k c S).IsDABimodule ∧ (minimum m k c S).IsAdapted (minimumArcs c)) ∧
      ((reducedMinimum m k c S).IsDABimodule ∧
        (reducedMinimum m k c S).IsAdapted (minimumArcs c))) ∧
    (∀ (S : Finset ℕ) (hS : S = {1} ∨ S = {2}),
      let d : SliceAlgebra 2 1 S →ₗ[ZMod 2] SliceAlgebra 2 1 S := differential
      let T : DifferentialModule 2 1 S := terminalModule S hS
      let act : T.Gen → SliceAlgebra 2 1 S → T.Gen →₀ Polynomial (ZMod 2) := fun x a =>
        Finsupp.linearCombination (ZMod 2) (T.act x) (show PureElement 2 1 S →₀ ZMod 2 from a)
      ((∀ x, ((T.diff x).sum fun y r => r • T.diff y) = 0) ∧
        (∀ x a, ((T.diff x).sum fun y r => r • act y a) + act x (d a) =
          (act x a).sum fun y r => r • T.diff y) ∧
        ∀ x a b, ((act x a).sum fun y r => r • act y b) = act x (a * b)) ∧
      T.IsAdapted) ∧
    ∀ D : MarkedSlicedDiagram,
      D.partialProduct.defined ∧
      (D.partialProduct.points = 2 ∧ D.partialProduct.occupied = 1 ∧
        (D.partialProduct.upward = {1} ∨ D.partialProduct.upward = {2})) ∧
      D.vComplex.IsComplex ∧
      Nat.card D.Region = D.numCrossings + 2 ∧ D.markedRegions.ncard = 2 ∧
      Set.BijOn D.stateOfGen Set.univ {q | D.IsKauffmanState q} ∧
      ∀ g, D.vComplex.maslov g = D.stateMaslov (D.stateOfGen g) ∧
        D.vComplex.alexander g = D.stateAlexander (D.stateOfGen g) :=
  sorry

/-- Invariance of the Kauffman-state complex: if two marked sliced diagrams are diagrams of the
same oriented knot of the 3-sphere, then their bigraded complexes over `F[v]` are homotopy
equivalent, and so their complexes `C(D)` over `F[U]` have homologies isomorphic as bigraded
modules over `F[U]`.  Here `C(D)` is the restriction of the complex over `F[v]`, which has integral
Alexander gradings and whose coefficients are polynomials in `U = v ^ 2`; it is a bigraded complex
with one basis element for each Kauffman state.

Catalogue: qt-thm-w-invariance-of-the-ozsvathszabo-kauffman-state-kn

Convention: diagrams of the same oriented knot take the place of Reidemeister moves, isotopies and reslicing; the filtered homotopy type is that of the bigraded complex over the polynomials in `v` (p.106).
First proved or stated (we believe): Ozsváth, Szabó (2016), Kauffman states, bordered algebras, and a bigraded knot invariant. -/
theorem nonempty_homologyIso_of_isDiagramOf
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D D' : MarkedSlicedDiagram) (hD : D.IsDiagramOf K) (hD' : D'.IsDiagramOf K) :
    (D.vComplex.IsComplex ∧ (∀ g, ∃ z : ℤ, D.vComplex.alexander g = z) ∧
      (∀ g h, Polynomial.expand (ZMod 2) 2 (D.complex.coefficient g h) =
        D.vComplex.coefficient g h) ∧
      D.complex.IsComplex ∧ Set.BijOn D.stateOfGen Set.univ {q | D.IsKauffmanState q}) ∧
      FurtherNotions.BigradedHomotopyEquivalent D.vComplex D'.vComplex ∧
      ∃ e : D.complex.homology ≃ₗ[Polynomial (ZMod 2)] D'.complex.homology,
        BigradedVComplex.IsHomologyIso e :=
  sorry

/-- The Euler characteristic of the Kauffman-state homology: for a marked sliced diagram of an
oriented knot `K` of the 3-sphere, the sum of `(-1) ^ d dim H_{d,s}(C / (U, V)) t ^ s` is the
Alexander polynomial of `K` normalised by `Δ(t) = Δ(t⁻¹)` and `Δ(1) = 1`, which exists and is
unique.

Catalogue: qt-thm-w-euler-characteristic-of-the-ozsvathszabo-kauffma

Convention: the Alexander gradings are rational, and the identity is stated in the group algebra of the rationals, so that it says also that only integral gradings contribute.
First proved or stated (we believe): Ozsváth, Szabó (2016), Kauffman states, bordered algebras, and a bigraded knot invariant. -/
theorem gradedEulerChar_hatHomology_eq_alexander
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : MarkedSlicedDiagram) (hD : D.IsDiagramOf K) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        Module.gradedEulerChar (ZMod 2)
            (fun (d : ℤ) (s : ℚ) => D.complex.extendScalars.hatHomology d s) =
          AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ)) Δ :=
  sorry

end BorderedKnot
