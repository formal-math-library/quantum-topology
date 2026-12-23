import Canon.Graph.TutteComplexity.Statements
import Canon.Lemmas.Complexity.QueryReducibleBits
import Canon.Lemmas.Complexity.SharpPHardSubtype
import Canon.Lemmas.Graph.Cable.Reduction
import Canon.Lemmas.Graph.Classed.Jones
import Canon.Lemmas.Graph.EdgeListRead
import Canon.Lemmas.Graph.Planar.Double
import Canon.Lemmas.Graph.Planar.Subdivide
import Canon.Lemmas.Graph.TutteFP.Assembly
import Canon.Lemmas.Graph.TutteHyperbolaTwo
import Canon.Lemmas.Graph.TutteHyperbolaZeroPlanar

/-!
# The complexity of evaluating the Tutte polynomial

The proof of the statement of `Canon/Graph/TutteComplexity/Statements.lean`, the dichotomy of
Jaeger, Vertigan and Welsh with Vertigan's refinement for planar multigraphs.

With `q = (a - 1) * (b - 1)`: polynomial time on `q = 1` and at the eight special points is
`Graph.inFP_tutte`. For hardness, every function in #P is computed in polynomial time by
questions about the value at `(a, b)` of the Tutte polynomial: of all multigraphs on `q = 2`
(`Graph.queryReducible_tutte_of_eq_two`), and of planar multigraphs off `q ∈ {0, 1, 2, 3, 4}`
(`Graph.queryReducible_tutte_of_generic`), on `q = 0`
(`Graph.queryReducible_tutte_planar_of_eq_zero`), on `q = 3`
(`Graph.queryReducible_tutte_planar_of_eq_three`) and on `q = 4`
(`Graph.queryReducible_tutte_planar_of_eq_four`), always away from the special points.
-/

namespace Graph

open Complexity MvPolynomial

/-- Ellis-Monaghan and Merino, Theorem 31 (Jaeger, Vertigan and Welsh) and the remarks after it
on planar graphs. Fix a number field `K` inside `ℂ`, a basis `β` of `K` over `ℚ` and two
elements `a`, `b` of `K`; the problem is to find, from the edge-list code of a finite
multigraph, the word that writes the value at `(a, b)` of its Tutte polynomial in the basis
`β`. Off the hyperbola `(a - 1) * (b - 1) = 1` and away from the eight special points `(1, 1)`,
`(-1, -1)`, `(0, -1)`, `(-1, 0)`, `(i, -i)`, `(-i, i)`, `(j, j²)`, `(j², j)`, where
`j = exp (2 π i / 3)`, the problem is #P-hard; on that hyperbola and at the eight points it is
solved in polynomial time; and off the two hyperbolas `(a - 1) * (b - 1) = 1` and
`(a - 1) * (b - 1) = 2` and away from the eight points it is #P-hard on the planar multigraphs
alone.

Route: the source states the theorem as that of Jaeger, Vertigan and Welsh and gives no proof; the
hardness for planar graphs is contained in its Theorem 32, due to Vertigan and Welsh. In the paper
of Jaeger, Vertigan and Welsh a point is moved along its hyperbola `(x - 1) * (y - 1) = q` by
replacing every edge by parallel edges or by a path and interpolating, and each hyperbola is entered
at a point where the evaluation was known to be hard. The move is kept, for multigraphs whose edges
carry classes with fixed weights: `Graph.queryReducible_tutte_of_tutteSum`, with the two
replacements `Graph.Classed.tutteSum_thicken` and `Graph.Classed.tutteSum_stretch` and the
interpolation `Graph.queryReducible_tutte_of_grid`.

Departure: the hard problem on each hyperbola is not quoted from the literature. With
`q = (a - 1) * (b - 1)`, every function in #P is computed by questions about the value at `(a, b)`:

* on `q = 2` by `Graph.queryReducible_tutte_of_eq_two` and on `q = 0` by
  `Graph.queryReducible_tutte_planar_of_eq_zero`, the number of satisfying assignments of a formula
  being the value of a network (`Graph.SpinNetwork.sum_edgesProd_netEdges`,
  `Graph.Transfer.wordOp_netWord_cnfNet`);
* on `q ∉ {0, 1, 2, 3, 4}` by `Graph.queryReducible_tutte_of_generic`, from the hardness of the
  Jones polynomial (`JonesDichotomy.queryReducible_jones_of_not_root`) and the checkerboard graph of
  a diagram (`JonesCounting.IsRecordOf.taitFactor_mul_pottsConn`);
* on `q = 4` and `q = 3` by `Graph.queryReducible_tutte_planar_of_eq_four` and
  `Graph.queryReducible_tutte_planar_of_eq_three`, from the Jones polynomial at a point with loop
  value `3` and two cable graphs of a diagram (`Graph.Cable.jonesAt_eq_mono_mul_pottsConn`,
  `Graph.Cable.pow_mul_pottsConn_ofCode₂`).

Off `q = 2` planar multigraphs suffice, and hardness on them gives hardness on all multigraphs
(`Complexity.SharpPHard.of_subtype`).

The clause on polynomial time is `Graph.inFP_tutte`. It computes the value on `q = 1` from the
numbers of edges and components (`Graph.aeval_tuttePolynomial_toGraph_of_hyperbola`), at `(1, 1)` by
the matrix-tree theorem (`MatrixTree.det_submatrix_laplacian`), at `(0, -1)` and `(-1, 0)` by
colourings with two colours (`Graph.aeval_zero_neg_one_tuttePolynomial_toGraph`,
`Graph.aeval_neg_one_zero_tuttePolynomial_toGraph`), and at the other points by Gauss sums modulo
four and three (`Graph.pow_mul_aeval_tuttePolynomial_neg_one_neg_one`,
`Graph.aeval_tuttePolynomial_toGraph_of_sq_eq_neg_one`,
`Graph.aeval_tuttePolynomial_toGraph_of_cube_root`). -/
theorem tutte_evaluation_dichotomy_proved {K : Subfield ℂ} [NumberField K] {m : ℕ}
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
          (Graph.Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB) := by
  intro special
  -- the planar clause, by cases on `(a - 1) * (b - 1)`
  have planar : (a - 1) * (b - 1) ∉ ({1, 2} : Set K) → ((a : ℂ), (b : ℂ)) ∉ special →
      SharpPHard
        (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) //
            (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).IsPlanar} => edgeListCode G.1)
        (coordinateCode β)
        fun G =>
          aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
    intro hq hs
    refine sharpPHard_of_queryReducible_map_bit
      (enc := fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // IsPlanarInstance G} =>
        edgeListCode G.1) fun g hg => ?_
    by_cases h0 : (a - 1) * (b - 1) = 0
    · exact queryReducible_tutte_planar_of_eq_zero β a b h0 hs hg
    by_cases h3 : (a - 1) * (b - 1) = 3
    · exact queryReducible_tutte_planar_of_eq_three β a b h3 hs hg
    by_cases h4 : (a - 1) * (b - 1) = 4
    · exact queryReducible_tutte_planar_of_eq_four β a b h4 hs hg
    refine queryReducible_tutte_of_generic β a b (fun h => ?_) IsPlanarInstance
      (fun G i h => Classed.isPlanarInstance_double G i h)
      (fun G i h => Classed.isPlanarInstance_subdivide G i h)
      JonesCounting.isPlanarInstance_taitClassed hg
    rcases h with h | h | h | h | h
    · exact h0 h
    · exact hq (Or.inl h)
    · exact hq (Or.inr h)
    · exact h3 h
    · exact h4 h
  refine ⟨fun h => ?_, fun h => inFP_tutte β a b h, planar⟩
  have h1 : (a - 1) * (b - 1) ≠ 1 := fun h' => h (Or.inl h')
  have hs : ((a : ℂ), (b : ℂ)) ∉ special := fun h' => h (Or.inr h')
  by_cases h2 : (a - 1) * (b - 1) = 2
  · -- on the hyperbola `(a - 1) * (b - 1) = 2` all multigraphs are needed
    exact SharpPHard.of_subtype (p := fun _ : Σ n : ℕ, List (Sym2 (Fin n)) => True)
      (fun G G' hG => by rw [injective_edgeListCode hG])
      (sharpPHard_of_queryReducible_map_bit
        (enc := fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // True} => edgeListCode G.1)
        fun g hg => queryReducible_tutte_of_eq_two β a b h2 hs hg)
  · -- elsewhere the planar multigraphs suffice
    refine SharpPHard.of_subtype
      (p := fun G : Σ n : ℕ, List (Sym2 (Fin n)) =>
        (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).IsPlanar)
      (fun G G' hG => by rw [injective_edgeListCode hG]) (planar (fun h' => ?_) hs)
    rcases h' with h' | h'
    · exact h1 h'
    · exact h2 h'

end Graph
