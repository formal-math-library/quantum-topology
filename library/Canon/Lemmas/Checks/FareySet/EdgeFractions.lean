/-
The fraction algebras of an ideal triangulation as division algebras of rational fractions.
-/
import Canon.Lemmas.Checks.QuantumTorus.RationalFractions
import Canon.Lemmas.QuantumTeichmuller.InnerEdges

/-!
# The rational fractions in the edge variables of an ideal triangulation

Bonahon and Liu describe the fraction algebra of the Chekhov–Fock algebra of an ideal triangulation
as the division algebra of all non-commutative rational fractions in the variables `X i` of the
edges, subject to the relations `X i * X j = q ^ (2 * σ i j) • (X j * X i)`.  The fraction algebras
of the library, with their generators, are these division algebras: the generators satisfy the
relations and no others, they generate, and every division algebra with such variables is isomorphic
to the fraction algebra by exactly one isomorphism that respects the variables.

## Main results

* `Checks.RationalFractions.areFractionVariables_fractionGen`, `existsUnique_algEquiv_fractionGen`:
  all edges.
* `Checks.RationalFractions.areFractionVariables_innerFractionGen`,
  `existsUnique_algEquiv_innerFractionGen`: the inner edges.
* `Checks.RationalFractions.areFractionVariables_markedFractionGen`,
  `existsUnique_algEquiv_markedFractionGen`: the inner edges, with the exponents of Lê.
-/

namespace Checks.RationalFractions

open FareySet FareySet.IdealTriangulation Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Type*} [CommRing R] [IsDomain R] {D : Type*} [DivisionRing D] [Algebra R D]

section Edges

variable (T : IdealTriangulation G p cusp ι) (q : Rˣ) {l : List ι}

/-- The generators of the fraction algebra of an ideal triangulation, one for each edge, satisfy the
relations given by the adjacency matrix and no others, and they generate it. -/
theorem areFractionVariables_fractionGen (hl : l.Nodup) (hmem : ∀ i, i ∈ l) :
    AreFractionVariables q T.adjacency l (T.fractionGen q : ι → T.FractionAlgebra R q) := by
  have h := areFractionVariables (q := q) (fun a b => T.edgeForm_antisymm b a) hl hmem
  simp only [edgeForm_single_single] at h
  exact h

/-- **The fraction algebra of an ideal triangulation.**  A division algebra whose elements are the
rational fractions in variables `Y i` of the edges, with the relations given by the adjacency
matrix, is the fraction algebra: exactly one isomorphism sends the generators to the `Y i`. -/
theorem existsUnique_algEquiv_fractionGen (hl : l.Nodup) (hmem : ∀ i, i ∈ l) {Y : ι → D}
    (h : AreFractionVariables q T.adjacency l Y) :
    ∃! φ : T.FractionAlgebra R q ≃ₐ[R] D, ∀ i, φ (T.fractionGen q i) = Y i := by
  refine existsUnique_algEquiv (fun a b => T.edgeForm_antisymm b a) hl hmem ?_
  simp only [edgeForm_single_single]
  exact h

end Edges

section InnerEdges

variable (T : IdealTriangulation G p cusp ι) (q : Rˣ) {l : List {i : ι // T.IsInnerEdge i}}

omit [DecidableEq ι] in
/-- The edge form on the inner edges is antisymmetric. -/
theorem edgeFormInner_antisymm (a b : {i : ι // T.IsInnerEdge i} → ℤ) :
    T.edgeFormInner b a = -T.edgeFormInner a b :=
  T.edgeForm_antisymm _ _

/-- On the basis weights of two inner edges the edge form is the entry of the adjacency matrix. -/
theorem edgeFormInner_single_single (i j : {i : ι // T.IsInnerEdge i}) :
    T.edgeFormInner (Pi.single i 1) (Pi.single j 1) = T.adjacency i j := by
  rw [edgeFormInner_apply, innerExtend_single, innerExtend_single, edgeForm_single_single]

/-- The generators of the fraction algebra on the inner edges satisfy the relations given by the
adjacency matrix and no others, and they generate it. -/
theorem areFractionVariables_innerFractionGen (hl : l.Nodup) (hmem : ∀ i, i ∈ l) :
    AreFractionVariables q (fun i j : {i : ι // T.IsInnerEdge i} => T.adjacency i j) l
      fun i => (T.innerFractionGen q i i.2 : T.InnerFractionAlgebra R q) := by
  have h := areFractionVariables (q := q) (edgeFormInner_antisymm T) hl hmem
  simp only [edgeFormInner_single_single] at h
  exact h

/-- **The fraction algebra on the inner edges.**  A division algebra whose elements are the rational
fractions in variables `Y i` of the inner edges, with the relations given by the adjacency matrix,
is the fraction algebra on the inner edges: exactly one isomorphism sends the generators to the
`Y i`. -/
theorem existsUnique_algEquiv_innerFractionGen (hl : l.Nodup) (hmem : ∀ i, i ∈ l)
    {Y : {i : ι // T.IsInnerEdge i} → D}
    (h : AreFractionVariables q (fun i j : {i : ι // T.IsInnerEdge i} => T.adjacency i j) l Y) :
    ∃! φ : T.InnerFractionAlgebra R q ≃ₐ[R] D,
      ∀ i : {i : ι // T.IsInnerEdge i}, φ (T.innerFractionGen q i i.2) = Y i := by
  refine existsUnique_algEquiv (edgeFormInner_antisymm T) hl hmem ?_
  simp only [edgeFormInner_single_single]
  exact h

/-- The generators `Y a` of the skew field of Lê satisfy the relations
`Y a * Y b = q ^ (4 * σ a b) • (Y b * Y a)`, where `-σ` is his face matrix, and no others, and they
generate it. -/
theorem areFractionVariables_markedFractionGen (hl : l.Nodup) (hmem : ∀ i, i ∈ l) :
    AreFractionVariables (q ^ 2) (fun i j : {i : ι // T.IsInnerEdge i} => T.adjacency i j) l
      fun i => (T.markedFractionGen q i i.2 : T.MarkedFractionAlgebra R q) := by
  have h := areFractionVariables (q := q ^ 2) (edgeFormInner_antisymm T) hl hmem
  simp only [edgeFormInner_single_single] at h
  exact h

/-- **The skew field of Lê.**  A division algebra whose elements are the rational fractions in
variables `Y a` of the inner edges, with the relations
`Y a * Y b = q ^ (4 * σ a b) • (Y b * Y a)`, is the skew field of fractions of his Chekhov–Fock
algebra: exactly one isomorphism sends the generators to the `Y a`. -/
theorem existsUnique_algEquiv_markedFractionGen (hl : l.Nodup) (hmem : ∀ i, i ∈ l)
    {Y : {i : ι // T.IsInnerEdge i} → D}
    (h : AreFractionVariables (q ^ 2) (fun i j : {i : ι // T.IsInnerEdge i} => T.adjacency i j)
      l Y) :
    ∃! φ : T.MarkedFractionAlgebra R q ≃ₐ[R] D,
      ∀ i : {i : ι // T.IsInnerEdge i}, φ (T.markedFractionGen q i i.2) = Y i := by
  refine existsUnique_algEquiv (edgeFormInner_antisymm T) hl hmem ?_
  simp only [edgeFormInner_single_single]
  exact h

end InnerEdges

end Checks.RationalFractions
