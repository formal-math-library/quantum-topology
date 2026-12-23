/-
The Alexander polynomial as a sum over the Kauffman states of products of local terms.
-/
import Canon.Lemmas.BorderedKnot.Euler.Knot
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Basis

/-!
# The Alexander polynomial from the corners of the Kauffman states

Each corner of a Kauffman state has the local term `(-1) ^ M * t ^ A`, with its Maslov contribution
`M` and its Alexander contribution `A`.  The products of these terms add up to the normalised
Alexander polynomial of the knot.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.finsum_prod_corner_eq_alexander`
-/

namespace BorderedKnot.MarkedSlicedDiagram

open AddMonoidAlgebra Diagram LaurentPolynomial
open scoped Manifold

/-- **Kauffman's theorem, corner by corner.**  At the `i`-th crossing of a diagram of the knot `K`,
let `c i` be the position of the crossing, `S i` the upward points of the line below it, and `ε i`
minus one if it is drawn as the negative crossing and one otherwise.  The sum over the Kauffman
states of the products of the terms `(-1) ^ M * t ^ A` of their corners is the normalised Alexander
polynomial of `K`. -/
theorem finsum_prod_corner_eq_alexander
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : MarkedSlicedDiagram} (hD : D.IsDiagramOf K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    {c : Fin D.numCrossings → ℕ} {S : Fin D.numCrossings → Finset ℕ}
    {ε : Fin D.numCrossings → ℤ}
    (hc : ∀ i, c i = pieceIndex (Sliced.layer D.word (D.crossingRows.getD i 0)))
    (hS : ∀ i, S i = upwardPoints (D.dir.getD (D.crossingRows.getD i 0 + 1) []))
    (hε : ∀ i, ε i = if pieceKind (Sliced.layer D.word (D.crossingRows.getD i 0)) = .crossNeg
      then -1 else 1) :
    (∑ᶠ q ∈ {q | D.IsKauffmanState q}, ∏ i : Fin D.numCrossings,
      single (ε i * (q.getD i .north).alexander (S i) (c i))
        ((ε i * (q.getD i .north).maslov (S i) (c i)).negOnePow : ℤ)) =
      AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ)) Δ := by
  rw [← sum_signedMonomial_eq_alexander hD hΔ,
    ← finsum_mem_eq_of_bijOn _ D.bijOn_stateOfGen fun _ _ => rfl, finsum_mem_univ,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [prod_single, (D.maslov_alexander_stateOfGen g).1, (D.maslov_alexander_stateOfGen g).2]
  have hM : ∀ s : Finset (Fin D.numCrossings), ∀ f : Fin D.numCrossings → ℤ,
      ((∑ i ∈ s, f i).negOnePow : ℤ) = ∏ i ∈ s, ((f i).negOnePow : ℤ) := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, Int.negOnePow_add, Units.val_mul, ih]
  rw [stateMaslov, stateAlexander, hM]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, hS, hε]
    dsimp only
    split_ifs <;> simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [hc, hS, hε]
    dsimp only
    split_ifs <;> simp

end BorderedKnot.MarkedSlicedDiagram
