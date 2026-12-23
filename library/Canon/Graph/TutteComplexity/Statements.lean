import Canon.Complexity.Counting
import Canon.Complexity.Encoding
import Canon.Graph.EdgeList
import Canon.Graph.EdgeListCode
import Canon.Graph.Planar
import Canon.Graph.Tutte
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-!
# The complexity of evaluating the Tutte polynomial

The theorem of Jaeger, Vertigan and Welsh, with Vertigan's refinement for planar graphs, on the
problem of computing the value of the Tutte polynomial of a multigraph at a fixed point `(a, b)`
of a number field.

An instance is a multigraph on the vertices `1, …, n` given by the list of its edges, a term `G`
of `Σ n : ℕ, List (Sym2 (Fin n))`, and it is handed to the machine as the word
`Graph.edgeListCode G`. The multigraph itself is `Graph.Code.toGraph` of the list of the pairs
`(u, v)`, `u ≤ v`, of ends of the edges.
-/

/-- The dichotomy of Jaeger, Vertigan and Welsh. Fix a number field `K` inside `ℂ`, a basis `β`
of `K` over `ℚ` and two elements `a`, `b` of `K`. The problem is: from the edge-list code of a
finite multigraph `G`, find the word that writes the value at `(a, b)` of the Tutte polynomial
of `G` in the basis `β`. The eight special points are `(1, 1)`, `(-1, -1)`, `(0, -1)`, `(-1, 0)`,
`(i, -i)`, `(-i, i)`, `(j, j²)` and `(j², j)`, with `j = exp (2 π i / 3)`.

* Off the hyperbola `(a - 1) * (b - 1) = 1` and away from the eight special points, the problem
  is #P-hard.
* On that hyperbola and at the eight special points, the value is computed in time polynomial in
  the length of the code of `G`.
* Off the two hyperbolas `(a - 1) * (b - 1) = 1` and `(a - 1) * (b - 1) = 2` and away from the
  eight special points, the problem is #P-hard even when only the planar multigraphs are
  instances.

Catalogue: qt-thm-jaeger-vertigan-welsh-tutte-dichotomy
First proved or stated (we believe): Jaeger, Vertigan, Welsh (1990), On the computational complexity of the Jones and Tutte polynomials; Vertigan (1991), On the computational complexity of Tutte, Jones, Homfly and Kauffman invariants [thesis]; Vertigan (2005), The computational complexity of Tutte invariants for planar graphs. -/
theorem Graph.tutte_evaluation_dichotomy {K : Subfield ℂ} [NumberField K] {m : ℕ}
    (β : Module.Basis (Fin m) ℚ K) (a b : K) :
    let special : Set (ℂ × ℂ) := {(1, 1), (-1, -1), (0, -1), (-1, 0),
      (Complex.I, -Complex.I), (-Complex.I, Complex.I),
      (Complex.exp (2 * Real.pi * Complex.I / 3), Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2),
      (Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2, Complex.exp (2 * Real.pi * Complex.I / 3))}
    (¬ ((a - 1) * (b - 1) = 1 ∨ ((a : ℂ), (b : ℂ)) ∈ special) →
      Complexity.SharpPHard Graph.edgeListCode (Complexity.coordinateCode β)
        fun G : Σ n : ℕ, List (Sym2 (Fin n)) =>
          MvPolynomial.aeval ![a, b]
            (Graph.Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB) ∧
    ((a - 1) * (b - 1) = 1 ∨ ((a : ℂ), (b : ℂ)) ∈ special →
      Complexity.InFP Graph.edgeListCode (Complexity.coordinateCode β)
        fun G : Σ n : ℕ, List (Sym2 (Fin n)) =>
          MvPolynomial.aeval ![a, b]
            (Graph.Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB) ∧
    ((a - 1) * (b - 1) ∉ ({1, 2} : Set K) → ((a : ℂ), (b : ℂ)) ∉ special →
      Complexity.SharpPHard
        (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) //
            (Graph.Code.toGraph (G.2.map fun e => (e.inf, e.sup))).IsPlanar} =>
          Graph.edgeListCode G.1)
        (Complexity.coordinateCode β)
        fun G => MvPolynomial.aeval ![a, b]
          (Graph.Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB) :=
  sorry
