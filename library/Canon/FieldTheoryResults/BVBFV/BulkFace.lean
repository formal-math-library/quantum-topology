/-
The objects of the two assumptions on Feynman graphs: short loops and faces in the bulk.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Canon.FieldTheory.BVBFV.GraphOrder
import Canon.FieldTheoryResults.BVBFV.BulkFace.RelativePositions
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# Short loops and collapses in the bulk

The modified quantum master equation of a BF-like theory rests on two assumptions on its Feynman
graphs: those with a short loop, an edge from a vertex to itself, contribute zero, and so do the
faces of the configuration spaces where more than two vertices come together at a point of the bulk.
This file has the objects of both.

A short loop would carry a form of degree `d - 1` on `M`, whose differential is given by the
residual fields.  The fibre of a face is the space of the relative positions of the collapsing
vertices, up to translations and scalings, and the integral over it of the coefficients and limiting
propagators of a graph is the contribution of the face.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.shortLoopDifferential`: the differential of a short loop.
* `FieldTheoryResults.BVBFV.ResidualSpace.bulkFace`: the contribution of a graph that collapses in the bulk.
-/

open scoped Manifold ContDiff Topology
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements

variable {n : ℕ} {ι : Type}

section Graph

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- A Feynman graph with `k` vertices, all in the bulk. -/
abbrev BulkGraph (V : BFLikeTheory n M (1 : ι → ℤ)) (k : ℕ) : Type :=
  FeynmanGraph V k (![] : Fin 0 → Bool × List ι)

namespace BulkGraph

variable {V : BFLikeTheory n M (1 : ι → ℤ)} {k : ℕ} (Γ : BulkGraph V k)

/-- The vertex of a half-edge. -/
def vertex (h : FeynmanGraph.HalfEdge V Γ.monomial (![] : Fin 0 → Bool × List ι)) : Fin k :=
  h.vertex.elim id Fin.elim0

/-- The Koszul sign of a graph whose leaves are put in the order `σ`: the terms of the action, at
each vertex the coefficient followed by the fields, are brought into the order coefficients, edges,
leaves. -/
def sign {m : ℕ} (σ : Fin m ≃ {h // Γ.partner h = none}) : ℤˣ :=
  reorderingSign
    (Sum.elim (fun a => (V.coeffDegree (Γ.monomial a) : ℤ)) fun h => fieldDegree n h.field)
    ((List.finRange k).flatMap fun a =>
      Sum.inl a :: (FeynmanGraph.halfEdgesAt V _ _ (Sum.inl a)).map Sum.inr)
    ((List.finRange k).map Sum.inl ++ (Γ.edges.flatMap fun e => [Sum.inr e.1, Sum.inr e.2]) ++
      (List.finRange m).map fun p => Sum.inr (σ p).1)

end BulkGraph

end Graph

namespace ResidualSpace

variable {P : PolarisedManifold n} (W : ResidualSpace P)

/-- The **differential of a short loop**, `(-1) ^ (d - 1) Σ (-1) ^ (d deg χ) χ ∧ χ'` for the dual
residual fields `χ` and `χ'`: a form of degree `d - 1` that is assigned to an edge from a vertex to
itself must have this differential. On a closed connected manifold there is such a form if and only
if the Euler characteristic is zero
(`FieldTheoryResults.BVBFV.ResidualSpace.exists_extDeriv_eq_shortLoopDifferential_iff`).

See more: cmr-perturbative-quantum-gauge p.51 -/
def shortLoopDifferential : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ∑ r, (-1 : ℝ) ^ (n + (n + 1) * W.deg r) •
    Manifold.LocalCohomology.castForm (Nat.add_sub_cancel' (W.deg_le r))
      (Manifold.wedgeForms (W.chi r).1 (W.chiDual r).1)

variable {j : ℕ}

/-- The **limiting propagator** at a point `x` of the bulk between the vertices `a` and `b` of a
collapse with the relative positions `u`. -/
def bulkPropagator (x : P.M) (a b : Fin (j + 2)) (u : RelativePositions n j) :
    (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j) [⋀^Fin n]→L[ℝ] ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t =>
    Manifold.pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun z => (collapsingPoints x t z a, collapsingPoints x t z b)) W.propagator (0, u)

variable {V : BFLikeTheory n P.M (1 : ι → ℤ)} (Γ : BulkGraph V (j + 2))

/-- The coefficients of the vertices at the point of collapse and the limiting propagators of the
edges. -/
def bulkFactors (x : P.M) (u : RelativePositions n j) :
    List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)) :=
  ((List.finRange (j + 2)).map fun a => ⟨V.coeffDegree (Γ.monomial a),
      (V.coeffAt (Γ.monomial a) x).2.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩) ++
    Γ.edges.map fun e => ⟨n, W.bulkPropagator x (Γ.vertex e.1) (Γ.vertex e.2) u⟩

/-- The contribution of one graph: the integral over the fibre, which is the unit sphere of relative
positions. -/
def bulkPiece (x : P.M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  let N := j * (n + 1) + n
  Manifold.integral (𝓡 N) (Manifold.sphereOrientation N)
    (Manifold.pullback (𝓡 N) 𝓘(ℝ, RelativePositions n j)
      (Subtype.val : Metric.sphere (0 : RelativePositions n j) 1 → RelativePositions n j) fun u =>
        formOfValues fun w : Fin N → RelativePositions n j =>
          wedgeValue (W.bulkFactors Γ x u) (Fin.append (fun i => (v i, 0)) fun i => (0, w i)))

open Classical in
/-- The **face where a graph collapses in the bulk**: the integral over its fibre, a form on `M` in
the point of collapse, evaluated at `x` on `v`.  The graph has `E a b` edges from the vertex `a` to
the vertex `b`, and its leaves are the fields `w`, the field `w p` at the vertex `place p`.  The
fibre at an interior point `x` consists of the relative positions of the vertices, up to
translations and scalings and with the orientation of `M`: the first vertex is at the origin, and
the others form a vector of norm one.  The integrand is the limit of the product of the coefficients
and propagators, summed over the monomials at the vertices and the ways to join their fields by such
edges.  At boundary points there is no such face, and the value is zero.  The limits exist, the
integral over the fibre converges and does not depend on how the scale is fixed
(`FieldTheoryResults.BVBFV.bulkFace_eq_sumOverGraphs`), and the hidden faces of more than two vertices vanish
in total if and only if the sums of these over all graphs with a given number of edges do
(`FieldTheoryResults.BVBFV.ResidualSpace.hiddenFaceTotal_eq_zero_iff_bulkFace`).

See more: cmr-perturbative-quantum-gauge p.59
See more: kuperberg-thurston-perturbative-3-manifold p.11
Convention: the integral over the fibre, not yet over the point of collapse with the rest of the graph, whose edges end at the leaves; if it vanishes at every point, so does the whole; two vertices are included; the orientation has the scale of the collapse first, not the outward normal; vertices are numbered. 

The value does not depend on the numbering of the vertices (`Supplements.bulkFace_relabel`). -/
def bulkFace (V : BFLikeTheory n P.M (1 : ι → ℤ)) (E : Fin (j + 2) → Fin (j + 2) → ℕ)
    (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 2)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  chartSign P x ^ (j + 1) *
    ∑ Γ : BulkGraph V (j + 2), ∑ σ : Fin w.length ≃ {h // Γ.partner h = none},
      if (𝓡∂ (n + 1)).IsInteriorPoint x ∧
          (∀ a b, Γ.edges.countP (fun e => Γ.vertex e.1 = a ∧ Γ.vertex e.2 = b) = E a b) ∧
          ∀ p, (σ p).1.field = w.get p ∧ Γ.vertex (σ p).1 = place p then
        (Γ.sign σ : ℤ) * W.bulkPiece Γ x v
      else 0

end ResidualSpace

end FieldTheoryResults.BVBFV
