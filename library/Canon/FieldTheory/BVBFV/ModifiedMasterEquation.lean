/-
The hypotheses and the conclusion of the modified quantum master equation.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.FieldTheory.BVBFV.GaugeFixing

/-!
# The modified quantum master equation

The state of a BF-like theory satisfies `(ħ² Δ + Ω) ψ = 0`, where `Ω` is given by the boundary
faces of the configuration spaces.  The equation rests on two assumptions on the graphs: those with
a short loop contribute zero, and so do the faces where more than two vertices collapse in the bulk.

## Main definitions

* `BVBFV.ShortLoopsContributeZero`: the graphs with a short loop contribute zero.
* `BVBFV.HiddenFacesVanishBeyondTwo`: the faces where graphs of more than two vertices collapse
  in the bulk do so too.
* `BVBFV.TwoVertexFacesVanish`: the faces where two vertices collapse in the bulk cancel.
* `BVBFV.BoundaryFacesAreSmooth`: the face integrals exist and give smooth forms.
* `BVBFV.SatisfiesModifiedQME`: the modified quantum master equation for a functional.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)

/-- **`Ω_pert` has smooth coefficients**, a property of the interaction and the forms: for every
subgraph that may collapse to a point of a part of the boundary, with boundary variables of that
part, the limits and fibre integrals exist and the coefficient of `Ω_pert`, the form of the face,
is a smooth form on that part, so that `Ω_pert` is an operator on composite fields. The forms that a
gauge fixing gives have it, for every interaction (`BVBFV.boundaryFacesAreSmooth_gaugeData`); forms
with other singularities may lack it (`BVBFV.CornerExample.not_boundaryFacesAreSmooth`).

See more: cmr-perturbative-quantum-gauge p.63
Convention: a condition on `V` and `G`, not a claim; the data of a gauge fixing, whose `η` is the propagator, satisfy it, and other data may fail it; how a face splits off is no part of it. -/
def BoundaryFacesAreSmooth [IsManifold (𝓡∂ (n + 1)) ∞ M] (oN : Manifold.Orientation (𝓡 n) N) : Prop :=
  ∀ (inA : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
    (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) →
    IsCollapsedGraph V G τ S inA P →
      BoundaryFaceConverges V G S τ P ∧
        boundaryFaceForm V G S τ P oN inA ∈
          sideForms n N (bif inA then G.aPart else G.aPartᶜ) (boundaryFaceDegree V G S τ P)

variable [Fintype ι] [DecidableEq ι]

/-- The differential, at `x` on `u`, that the form of a short loop at `x` must have: the kernel
`(-1)^(d-1) ∑ (-1)^(d deg χ) χ ∧ χ'` of the residual fields, both factors at the same point. -/
def shortLoopDifferential (x : M) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ r : G.Res, (-1) ^ (n + (n + 1) * G.deg r) *
    crossValue (G.chi r x) (G.chiDual r x) fun i => (u i, u i)

/-- **Short loops contribute zero**: at every point and for every word of the other fields, the
factor `∑ᵢ ∂²V/∂A^i∂B_i` of a vertex with an edge to itself times the differential of the form of
such an edge is zero, so the graphs with a short loop drop out of the master equation
(`BVBFV.ShortLoopsContributeZero.sum_loopRemainder`). It holds exactly when at every point this
differential vanishes, whatever the interaction, or the interaction satisfies the unimodularity
relation in degree zero (`BVBFV.shortLoopsContributeZero_iff`).

See more: cmr-perturbative-quantum-gauge p.51
See more: cmr-perturbative-quantum-gauge p.59
Convention: the assumption of unimodular perturbations in its effect on the graphs, so weaker than unimodularity. The state has no short loops, as when the source disregards them, so one is felt only through `d η_sl`, with the source's sign; only coefficients of degree zero meet this top form. -/
def ShortLoopsContributeZero : Prop :=
  ∀ (w : List (ι ⊕ ι)) (x : M) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))),
    V.loopCoefficient w x (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) *
      shortLoopDifferential G x u = 0

/-- The bulk vertex of an insertion of a collapse, which has no boundary vertices. -/
def collapseVertex {k : ℕ} {τ : Fin k → V.Monomial}
    (h : HalfEdge V G τ ([] : List (G.variables ι).Point)) : Fin k :=
  h.elim Sigma.fst fun g => g.1.elim0

open Classical in
/-- The face where one graph collapses at the interior point `x`, evaluated on `v`, without its
power of `ħ` and the factors of its edges, which are the same in every term: the graph has `E u u'`
edges from the vertex `u` to the vertex `u'` and its external field `w.get b` at the vertex
`place b`; each vertex carries its tensor, the sum over the monomials and over their fields, and
the components of the edges are summed over, with the sign of the order of the fields. -/
def collapsedGraphTotal (j : ℕ) (E : Fin (j + 2) → Fin (j + 2) → ℕ) (w : List (ι ⊕ ι))
    (place : Fin w.length → Fin (j + 2)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ τ : Fin (j + 2) → V.Monomial,
    ∑ Q ∈ Finset.univ.filter (fun Q => IsJoining V G τ ([] : List (G.variables ι).Point) Q ∧
        ∀ u u', (Finset.univ.filter fun h => collapseVertex V G h = u ∧ h.field.isLeft ∧
          (Q h).map (collapseVertex V G) = some u').card = E u u'),
      ∑ σ : {h // Q h = none} → Fin w.length,
        if Function.Bijective σ ∧ (∀ h, w.get (σ h) = h.1.field) ∧
            ∀ h, place (σ h) = collapseVertex V G h.1 then
          ((sortingSign (actionOrder V G τ [] (collapsedRank V G τ [] Q fun h =>
            if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤ) : ℝ) *
            hiddenFaceIntegral V G τ Q x v
        else 0

/-- **Tractable hidden faces**, a property of the interaction and the forms: for every graph on
`j + 3 > 2` bulk vertices, given by its edges and its external fields, the face where it collapses
at an interior point contributes zero.  With the classical master equation and the vanishing for two
vertices the sum over all graphs of all faces in the interior is then zero:
`BVBFV.HiddenFacesVanishBeyondTwo.interiorFaceSum_eq_zero`.  The forms of every gauge fixing satisfy
what this theorem assumes: `BVBFV.isStokesGaugeData_gaugeData`.  At a gauge fixing the limits and
the integrals of these faces converge: `QuantisationTheory.BVBFV.hiddenFace_converges`.  BF theory has
the property for every gauge fixing (`QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_bf`).

See more: cmr-perturbative-quantum-gauge p.59
Convention: tractable is read as vanishing, for every collapsing graph, whole components too; faces cured by framing, as in Chern–Simons, are outside. Vertices are numbered, edge components summed. A missing limit has the arbitrary value of `limUnder`, a divergent integral zero; at a gauge fixing both converge. -/
def HiddenFacesVanishBeyondTwo : Prop :=
  ∀ (j : ℕ) (w : List (ι ⊕ ι)) (x : M), (𝓡∂ (n + 1)).IsInteriorPoint x →
    ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
      (E : Fin (j + 3) → Fin (j + 3) → ℕ) (place : Fin w.length → Fin (j + 3)),
      collapsedGraphTotal V G (j + 1) E w place x v = 0

open Classical in
/-- The sum, over all ways of joining two bulk vertices that collapse at the interior point `x` and
leave external fields of the word `w`, by any number of edges, of their weights and fibre
integrals, evaluated on `v`. -/
def twoVertexFaceTotal (w : List (ι ⊕ ι)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : LaurentPolynomial ℂ :=
  ∑ τ : Fin (0 + 2) → V.Monomial,
    ∑ Q ∈ Finset.univ.filter (IsJoining V G τ ([] : List (G.variables ι).Point)),
      ∑ σ : {h // Q h = none} → Fin w.length,
        if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
          hbarMonomial
            (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
              (((sortingSign (actionOrder V G τ []
                (collapsedRank V G τ [] Q fun h =>
                  if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
              (hiddenFaceIntegral V G τ Q x v : ℂ))
            (internalEdgeCount V G τ [] Q)
        else 0

/-- **The faces of two vertices cancel**, the relation on contractions of pairs of vertex tensors
that the sum over diagrams uses: at every interior point and for every word of external fields, the
faces where two bulk vertices collapse, joined in every possible way, add up to zero.  Equivalently
they cancel for each number of edges between the two vertices
(`FieldTheoryResults.BVBFV.ResidualSpace.twoVertexFacesVanish_iff_bulkFace`).  The classical master equation
gives it for one edge.

See more: cmr-perturbative-quantum-gauge p.59
Convention: a property of `V` and `G`; it follows from the master equation for `d` even, and for `d ≥ 3` with unimodularity, not in general. Fibre integrals are the pieces at `±1`; a missing limit has the arbitrary value of `limUnder`, a divergent integral zero; at a gauge fixing both converge. -/
def TwoVertexFacesVanish : Prop :=
  ∀ (w : List (ι ⊕ ι)) (x : M), (𝓡∂ (n + 1)).IsInteriorPoint x →
    ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), twoVertexFaceTotal V G w x v = 0

variable [T2Space N] [CompactSpace N]

omit [DecidableEq ι] in
/-- The functional `F` of residual and composite boundary fields satisfies the **modified quantum
master equation** `(ħ² Δ + Ω) F = 0` with the boundary operator of the theory. The state of BF
theory of a unimodular Lie algebra satisfies it on every polarised manifold
(`FieldTheoryResults.BVBFV.bf_masterEquationPart`), and so does the state of every interaction with the
classical master equation and without short loops whose hidden faces vanish
(`FieldTheoryResults.BVBFV.masterEquationPart`).

See more: cmr-perturbative-quantum-gauge p.22
See more: cmr-perturbative-quantum-gauge p.59
Convention: `N` and `G.incl` are the boundary and its inclusion for the data of a polarised manifold, the source's setting; for other data the equation is the algebraic one of these operators. -/
def SatisfiesModifiedQME [IsManifold (𝓡∂ (n + 1)) ∞ M] (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (G.variables ι).Point → StateRing) : Prop :=
  masterOperator V G oN F = 0

end BVBFV
