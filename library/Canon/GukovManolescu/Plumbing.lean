import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Plumbing graphs

A plumbing graph is a graph whose vertices carry integer weights.  Its linking matrix presents the
first homology of the plumbed 3-manifold, and the classes of integer vectors with the parity of the
degrees label that manifold's spinᶜ structures.

## Main definitions

* `Plumbing.Graph s`: a weighted graph on the vertices `Fin s`, with `linkingMatrix` and `degree`.
* `Plumbing.Graph.IsNegativeDefinite`: the linking matrix is negative definite.
* `Plumbing.Graph.IsSpinCLabel`, `Plumbing.Graph.SameSpinCLabel`: the labels of spinᶜ structures.
* `Plumbing.Graph.attachChain`: a linear chain joined to a given vertex.
* `Plumbing.IsTorusKnotLegs`, `Plumbing.twoLegGraph`: the plumbing graphs of torus knots.
* `Plumbing.Graph.IsSeifertFraming`: the Seifert framing coefficient of a fibre.
* `Plumbing.Graph.seifertCoefficient`: the surgery coefficient of a chain from the Seifert
  framing, in `ℚ ∪ {∞}`.
-/

namespace Plumbing

/-- A **plumbing graph** on `s` vertices: a graph and an integer weight at every vertex, the
Euler number of the disc bundle over that sphere. The manifold that it presents is the boundary of
the 4-ball with 2-handles attached along the chained unknots with these framings
(`Plumbing.Graph.exists_isPlumbingPresentation_iff_boundary`). The plumbed manifold does not depend
on the numbering of the vertices: `Plumbing.Graph.IsPlumbingPresentation.exists_diffeomorph_of_iso`.

See more: gukov-manolescu-two-variable-series p.14
Convention: the vertices are numbered; that the graph is a tree, as the source assumes throughout, is asked where it is used, by `SimpleGraph.IsTree`. -/
structure Graph (s : ℕ) where
  /-- The underlying graph. -/
  graph : SimpleGraph (Fin s)
  /-- The weights of the vertices. -/
  weight : Fin s → ℤ

namespace Graph

variable {s : ℕ} (Γ : Graph s)

open Classical in
/-- The linking matrix of a plumbing graph: the weights on the diagonal, `1` where two vertices
are joined by an edge and `0` elsewhere. For a weighted tree it is the linking matrix of the framed
link of unknots clasped along the edges (theorem
`Plumbing.Graph.exists_isChainedLink_linkingMatrix_eq`), and the intersection form of the 4-manifold
that the tree describes (theorem `Plumbing.Graph.exists_linearEquiv_isIntersectionNumber`).

See more: gukov-manolescu-two-variable-series p.15 -/
noncomputable def linkingMatrix : Matrix (Fin s) (Fin s) ℤ :=
  Matrix.of fun i j => if i = j then Γ.weight i else if Γ.graph.Adj i j then 1 else 0

/-- The degree of a vertex: the number of edges at it. -/
noncomputable def degree (v : Fin s) : ℕ :=
  (Γ.graph.neighborSet v).ncard

/-- The plumbing graph is **negative definite**: its linking matrix is. So is then the intersection
form of the plumbed 4-manifold, and conversely (theorem
`Plumbing.Graph.isNegativeDefinite_iff_forall_isIntersectionNumber`).

See more: gukov-manolescu-two-variable-series p.15 -/
def IsNegativeDefinite : Prop :=
  (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))).PosDef

/-- An integer vector is a **label** of a spinᶜ structure of the plumbed manifold when each entry
has the parity of the degree of its vertex. Every spinᶜ structure of that manifold has a label, and
the labels of equivalent structures are those related by `Plumbing.Graph.SameSpinCLabel` (theorem
`Plumbing.Graph.IsPlumbingPresentation.exists_spincStructure`). Up to equivalence the labels are the
spinᶜ structures of a plumbed rational homology sphere
(`Plumbing.Graph.exists_labels_eulerStructure`). For the linking matrix `M` the vector
`K - M (1, …, 1)` is a label exactly when `K` is characteristic
(`Checks.SpinCLabels.isSpinCLabel_sub_iff`).

See more: gukov-manolescu-two-variable-series p.17; gukov-manolescu-two-variable-series p.18 -/
def IsSpinCLabel (a : Fin s → ℤ) : Prop :=
  ∀ v, a v ≡ Γ.degree v [ZMOD 2]

/-- Two labels stand for the same spinᶜ structure when they differ by twice a vector in the image
of the linking matrix.  This is so for the spinᶜ structures of the plumbed manifold, given by spinor
bundles (theorem `Plumbing.Graph.IsPlumbingPresentation.exists_spincStructure`).  For a plumbed
rational homology sphere the classes of labels are the spinᶜ structures, with their conjugation and
the action of the first homology (`Plumbing.Graph.exists_labels_eulerStructure`).  By
`K ↦ K - M (1, …, 1)` the characteristic vectors `K` modulo twice the image of the linking matrix
`M`, which are the spinᶜ structures of the boundary, correspond to the labels, conjugation to the
sign change (`Checks.SpinCLabels.structureEquiv_conj`).

See more: gukov-manolescu-two-variable-series p.17; gukov-manolescu-two-variable-series p.18 -/
def SameSpinCLabel (a a' : Fin s → ℤ) : Prop :=
  ∃ n : Fin s → ℤ, a' - a = 2 • Γ.linkingMatrix.mulVec n

/-- The plumbing graph obtained from `Γ` by attaching at the vertex `v` a linear chain with the
weights `k 0, …, k n`, joined to `v` by its first vertex.  It is the standard gluing of `Γ` with a
distinguished leaf at `v` and of a linear graph (`Plumbing.Graph.isStandardGluing_attachChain`).

See more: gukov-manolescu-two-variable-series p.32
Convention: this is the standard gluing of `Γ` completed by a distinguished leaf of weight `0` at `v` with the linear graph `k`: the identified vertex has the weight `0 + k 0` and stays joined to `v`; for a leaf of weight `m` one takes `m + k 0`. -/
def attachChain (v : Fin s) {n : ℕ} (k : Fin (n + 1) → ℤ) : Graph (s + (n + 1)) where
  graph := Γ.graph.map (Fin.castAddEmb (n + 1)) ⊔ (SimpleGraph.pathGraph (n + 1)).map
    (Fin.natAddEmb s) ⊔ SimpleGraph.edge (Fin.castAdd (n + 1) v) (Fin.natAdd s 0)
  weight := Fin.append Γ.weight k

/-- The plumbing graph is **weakly negative definite**: its linking matrix `M` is invertible and
`M⁻¹` is negative definite on the vectors supported on the vertices of degree at least `3`. For such
a graph the series is a rational power of `q` times a power series with integer coefficients,
divided by `2 ^ s` (`Checks.WeaklyNegativeDefinite.exists_series`).

See more: gukov-manolescu-two-variable-series p.19 -/
def IsWeaklyNegativeDefinite : Prop :=
  Γ.linkingMatrix.det ≠ 0 ∧
    ∀ x : Fin s → ℚ, (∀ v, Γ.degree v < 3 → x v = 0) → x ≠ 0 →
      dotProduct x ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec x) < 0

end Graph

/-- The numerator and the denominator of the continued fraction `k₀ - 1 / (k₁ - 1 / (⋯ - 1 / k_n))`,
the first column of the product of the matrices `!![k_i, -1; 1, 0]`. -/
def chainPair : List ℤ → ℤ × ℤ
  | [] => (1, 0)
  | x :: l => (x * (chainPair l).1 - (chainPair l).2, (chainPair l).1)

/-- The value `k₀ - 1 / (k₁ - 1 / (⋯ - 1 / k_n))` of a continued fraction with minus signs, computed
in `ℚ ∪ {∞}`, so that an inner tail may be `0` or `∞`; a value `∞` is written `0`. -/
def chainFraction (l : List ℤ) : ℚ :=
  ((chainPair l).1 : ℚ) / ((chainPair l).2 : ℚ)

/-- The relation that the surgery at the vertex `j` imposes on `H₁(Y; ℚ)`, where `Y` is the
complement of the fibre over `v` in the plumbed manifold.  That space is generated by the meridians
`μ_i` of the components, the first entry, and the meridian `μ` of the fibre, the second, and the
surgery kills `∑ i, M j i μ_i + δ_{jv} μ`, the framing curve of the component of `j`. -/
noncomputable def Graph.surgeryRelation {s : ℕ} (Γ : Graph s) (v j : Fin s) :
    (Fin s → ℚ) × ℚ :=
  (fun i => (Γ.linkingMatrix j i : ℚ), (Pi.single v 1 : Fin s → ℚ) j)

/-- The rational number `m` is the **Seifert framing coefficient** `m_SF` of the fibre over `v`:
the longitude `λ_bb + m μ` of the fibre is sent to zero in the rational homology of its
complement (`Plumbing.Graph.isSeifertFraming_iff_tmul_eq_zero`), that is, it is in the span of the
surgery relations.  Here `μ` is the meridian of the fibre and `λ_bb`, its blackboard framing, is the
class `μ_v`, as the fibre links the component of `v` alone, once.  The fibre is the knot of a
distinguished leaf joined to `v`, and `Γ` is the plumbing graph without that leaf.  At most one `m`
has the property, and for an invertible linking matrix `M`, the source's rational homology spheres,
`(M⁻¹)_{vv}` is the one (`Plumbing.Graph.isSeifertFraming_iff_eq_inv`).  For a knot in the 3-sphere
the linking number of the fibre with `λ_bb` is `-m`, which fixes the sign: this is
`FurtherTheory.IsPlumbedKnotComplement.framing_eq` at a leaf of weight `0`.

See more: gukov-manolescu-two-variable-series p.28
Convention: `Γ` may be any graph, also singular, where no `m` may exist; the sign is that of `λ_sf = λ_bb + m μ`, so `m` is `-1` for the right diagram of the unknot and `-6` for the trefoil, as `λ = λ_sf + (p + 6) μ` gives, against the `6` printed after it. -/
def Graph.IsSeifertFraming {s : ℕ} (Γ : Graph s) (v : Fin s) (m : ℚ) : Prop :=
  ((Pi.single v 1, 0) : (Fin s → ℚ) × ℚ) + m • ((0, 1) : (Fin s → ℚ) × ℚ) ∈
    Submodule.span ℚ (Set.range (Γ.surgeryRelation v))

open Classical in
/-- The Dehn surgery coefficient, in `ℚ ∪ {∞}` and relative to the Seifert longitude
`λ_sf = λ_bb + m_SF μ`, of the fibre over `v` that attaching the chain `k` at `v` performs.  A
leaf of weight `0` at `v` has the graph longitude `λ_bb`; gluing the chain to it is surgery along
`p μ + r λ_bb`, where `p / r = k₀ - 1/(k₁ - ⋯)`, and `p μ + r λ_bb = (p - r m_SF) μ + r λ_sf`, so
the coefficient is `p / r - m_SF`.  It is `∞ = ⊤` where `r = 0`.  For a knot in the 3-sphere whose
complement the leaf gives, `FurtherTheory.IsPlumbedKnotComplement.eq_seifertCoefficient` proves that
it is the coefficient from the longitude that has linking number `0` with the knot.  The surgery on
the fibre with this coefficient is the plumbed manifold of the tree with the chain attached:
`Plumbing.Graph.exists_isPlumbingPresentation_of_seifertCoefficient_eq`.

See more: gukov-manolescu-two-variable-series p.32; gukov-manolescu-two-variable-series p.28
Convention: `∞` is `⊤`; the leaf has weight `0`, a weight `m₀` being added to `k 0`; `m` has the sign of `λ_sf = λ_bb + m μ`, so `-6` for the trefoil against the printed `6`; with no rational Seifert framing, which needs singular `M`, outside the source's domain, the value is `⊤`. -/
noncomputable def Graph.seifertCoefficient {s : ℕ} (Γ : Graph s) (v : Fin s) {n : ℕ}
    (k : Fin n.succ → ℤ) : WithTop ℚ :=
  if h : (chainPair (List.ofFn k)).2 ≠ 0 ∧ ∃! m : ℚ, Γ.IsSeifertFraming v m
  then ((chainFraction (List.ofFn k) - Classical.choose h.2 : ℚ) : WithTop ℚ)
  else ⊤

/-- The chains `k₁`, `k₂` are the **legs of the plumbing graph of the torus knot `T(s, t)`**: for
the natural numbers `α`, `β` with `α t + β s = s t - 1`, their continued fractions are `-s / α` and
`-t / β`, and every weight is at most `-2`.  These `α` and `β` are the solutions of the congruences
of the source (`Plumbing.isTorusKnotLegs_iff`), and coprime `s, t ≥ 2` have exactly one pair of legs
(`Plumbing.existsUnique_isTorusKnotLegs`).  The plumbing graph with these legs presents the
complement of `T(s, t)` with its Seifert framing (`Plumbing.exists_isZeroFramed_twoLegGraph`).

See more: gukov-manolescu-two-variable-series p.43
Convention: meant for coprime `s, t ≥ 2`, where `α`, `β` are the source's `s'`, `t'`; "all labels negative" is made precise as at most `-2`, the form in which such an expansion is unique. -/
def IsTorusKnotLegs (s t : ℕ) {l₁ l₂ : ℕ} (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ) :
    Prop :=
  (∀ i, k₁ i ≤ -2) ∧ (∀ i, k₂ i ≤ -2) ∧
    ∃ α β : ℕ, α * t + β * s + 1 = s * t ∧
      chainFraction (List.ofFn k₁) = -((s : ℚ) / α) ∧
      chainFraction (List.ofFn k₂) = -((t : ℚ) / β)

/-- The **plumbing diagram of the torus knot `T(s, t)`**, for legs `k₁`, `k₂` of it: the tree with
three legs at the centre `0` of weight `-1`, namely the chains `k₁` and `k₂`, read from the centre
outwards, whose continued fractions are `-s/s'` and `-t/t'`, and the distinguished vertex alone, the
last, of weight `-s t`, the weight at which the graph framing is the Seifert framing. It presents
the torus knot with its Seifert framing (`Plumbing.exists_isZeroFramed_twoLegGraph`), and no other
weight of the distinguished vertex does so (`Plumbing.eq_twoLegGraph_iff_isZeroFramed`).

See more: gukov-manolescu-two-variable-series p.43
Convention: the distinguished vertex is the last one, `Fin.last _`; the legs come with the proof of `IsTorusKnotLegs s t`, which gives the two continued fractions, the negative labels and forces `s, t ≥ 2` coprime; `s < t` is not needed, the two legs playing symmetric parts. -/
def twoLegGraph {s t l₁ l₂ : ℕ} {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ}
    (_h : IsTorusKnotLegs s t k₁ k₂) : Graph (1 + (l₁ + 1) + (l₂ + 1) + (0 + 1)) :=
  ((({ graph := ⊥, weight := fun _ => -1 } : Graph 1).attachChain 0 k₁).attachChain
    (Fin.castAdd (l₁ + 1) (0 : Fin 1)) k₂).attachChain
      (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) ![-((s : ℤ) * t)]

end Plumbing
