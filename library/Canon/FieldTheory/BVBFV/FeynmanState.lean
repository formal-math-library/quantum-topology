/-
The perturbative state of a BF-like theory as a sum over Feynman graphs.
-/
import Canon.FieldTheory.BVBFV.CompositeFields
import Canon.FieldTheory.BVBFV.ConfigurationIntegral
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The state of a BF-like theory

The state of a perturbed abelian BF theory is the Gaussian average of the exponential of the
interaction, the residual and the source terms, the exponential of the latter being taken with
the bullet product, that is with a boundary vertex for every composite field.  Its coefficient on
given residual and composite boundary variables is the sum over the ways of joining the fields at
`k` bulk vertices and at the given boundary vertices by propagators and residual fields, each with
the integral of its form over configurations.  Grouping the terms by graphs gives the exponential
of the sum over connected graphs weighted by `1 / |Aut Γ|`.

## Main definitions

* `BVBFV.GaugeData`: the forms entering the Feynman rules.
* `BVBFV.graphIntegrand`: the form of one graph.
* `BVBFV.feynmanState`: the state.
* `BVBFV.FeynmanStateConverges`: absolute convergence of all its integrals.
-/

open scoped Manifold ContDiff
open MeasureTheory

noncomputable section

namespace BVBFV

/-- The coefficients of states: series in a formal variable counting the interaction vertices,
with Laurent polynomials in `ħ` as coefficients. -/
abbrev StateRing : Type :=
  PowerSeries (LaurentPolynomial ℂ)

/-- The power `ħ ^ e` with the coefficient `c`. -/
def hbarMonomial (c : ℂ) (e : ℤ) : LaurentPolynomial ℂ :=
  LaurentPolynomial.C c * LaurentPolynomial.T e

variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The data of the Feynman rules on a manifold `M` of dimension `d = n + 1`: the map `incl` of the
boundary manifold `N` into `M` and its part `aPart` in the `A`-representation, representative forms
`chi r` and `chiDual r` of dual bases of the two relative cohomologies, of degrees `deg r` and
`d - deg r`, and the propagator `eta`, a form of degree `d - 1` on pairs of points. The forms of
every gauge fixing are such data, with the properties that Stokes' theorem uses:
`BVBFV.isStokesGaugeData_gaugeData`.

See more: cmr-perturbative-quantum-gauge p.50
Convention: these are bare forms; that they come from a gauge fixing is asked in the statements. -/
structure GaugeData where
  /-- The boundary map. -/
  incl : N → M
  /-- The part of the boundary in the `A`-representation. -/
  aPart : Set N
  /-- The index of the residual coordinates of one component. -/
  Res : Type
  /-- There are finitely many. -/
  [fintypeRes : Fintype Res]
  /-- The form degrees of the representatives for the `A`-fields. -/
  deg : Res → ℕ
  /-- The representatives for the `A`-fields. -/
  chi : (r : Res) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ
  /-- The representatives for the `B`-fields. -/
  chiDual : (r : Res) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ
  /-- The propagator. -/
  eta : (p : M × M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ

instance (G : GaugeData n M N) : Fintype G.Res :=
  G.fintypeRes

variable {n M N} {ι : Type}

/-- The graded space of the variables of the states for the gauge data `G`. -/
abbrev GaugeData.variables (G : GaugeData n M N) (ι : Type) : GradedSpace :=
  compositeSpace n N ι G.Res G.aPart G.deg

variable (V : Interaction n M ι) (G : GaugeData n M N)

/-- The positions of the boundary variables in a list. -/
def boundaryPositions (l : List (G.variables ι).Point) : List (Fin l.length) :=
  (List.finRange l.length).filter fun a => (CompositeIndex.block? (l.get a).1).isSome

/-- The number of boundary vertices for a list of variables. -/
def boundaryCount (l : List (G.variables ι).Point) : ℕ :=
  (boundaryPositions G l).length

/-- The representation and word of a boundary vertex. -/
def blockAt (l : List (G.variables ι).Point) (b : Fin (boundaryCount G l)) : Bool × List ι :=
  (CompositeIndex.block? (l.get ((boundaryPositions G l).get b)).1).getD (true, [])

/-- The field insertions of a graph: the fields at the `k` bulk vertices with monomials `τ` and at
the boundary vertices of the variables `l`. -/
abbrev HalfEdge {k : ℕ} (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point) : Type :=
  (Σ v : Fin k, Fin (V.arity (τ v))) ⊕
    (Σ b : Fin (boundaryCount G l), Fin (blockAt G l b).2.length)

variable {V G} {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The field component of an insertion.  At a vertex of `[𝔸^I]` the inserted fields are the `B`
of the word, at one of `[𝔹_I]` the `A`. -/
def HalfEdge.field : HalfEdge V G τ l → ι ⊕ ι
  | Sum.inl h => V.field (τ h.1) h.2
  | Sum.inr h =>
      if (blockAt G l h.1).1 then Sum.inr ((blockAt G l h.1).2.get h.2)
      else Sum.inl ((blockAt G l h.1).2.get h.2)

/-- Two insertions may be joined by an edge: one is `A^i`, the other `B_i`, and they do not lie
at one bulk vertex. -/
def HalfEdge.CanJoin (h h' : HalfEdge V G τ l) : Prop :=
  ((∃ i, h.field = Sum.inl i ∧ h'.field = Sum.inr i) ∨
    ∃ i, h.field = Sum.inr i ∧ h'.field = Sum.inl i) ∧
  ∀ g g', h = Sum.inl g → h' = Sum.inl g' → g.1 ≠ g'.1

/-- The insertion `h` may carry the residual variable at position `a`. -/
def HalfEdge.CanBeLeaf (h : HalfEdge V G τ l) (a : Fin l.length) : Prop :=
  ∃ (i : ι) (r : G.Res),
    (h.field = Sum.inl i ∧ (l.get a).1 = Sum.inl (true, i, r)) ∨
    (h.field = Sum.inr i ∧ (l.get a).1 = Sum.inl (false, i, r))

variable (V G) in
/-- A graph on the given vertices and variables: every insertion is joined to another one or carries
one of the residual variables, and every residual variable is carried once.  These are the Feynman
graphs without short loops whose leaves are decorated with residual fields:
`FieldTheoryResults.BVBFV.ResidualSpace.isGraph_iff_exists_decoration`.  Graphs need not be connected: the sum
over them is that over the graphs without fields times the exponential of the connected ones, by
`Supplements.graphSum_eq_mul_exponential`.

See more: cmr-perturbative-quantum-gauge p.50
Convention: vertices are named and graphs need not be connected; the orientation of an edge is from its `A`-end to its `B`-end; no edge starts and ends at one bulk vertex; a boundary vertex carries a composite field, so one insertion for each letter of its word, all of them incoming or all outgoing. -/
def IsGraph (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : Prop :=
  (∀ h h', P h = Sum.inl h' → P h' = Sum.inl h ∧ h.CanJoin h') ∧
    (∀ h a, P h = Sum.inr a → h.CanBeLeaf a) ∧
    ∀ a : Fin l.length, CompositeIndex.block? (l.get a).1 = none → ∃! h, P h = Sum.inr a

/-- The number of insertions at the vertices listed before, giving insertions a total order. -/
def HalfEdge.position : HalfEdge V G τ l → ℕ
  | Sum.inl h => (∑ v : Fin k, if v < h.1 then V.arity (τ v) else 0) + h.2
  | Sum.inr h => (∑ v : Fin k, V.arity (τ v)) +
      (∑ b : Fin (boundaryCount G l), if b < h.1 then (blockAt G l b).2.length else 0) + h.2

/-- The rank of an insertion in the order of the factors: an edge stands at its `A`-end, the
`A`-end first, and a leaf at its own position. -/
def HalfEdge.rank (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (h : HalfEdge V G τ l) : ℕ :=
  k + boundaryCount G l +
    match P h, h.field with
    | Sum.inl h', Sum.inr _ => 2 * h'.position + 1
    | _, _ => 2 * h.position

variable (V G)

/-- The insertions at the bulk vertex `v`, in order. -/
def bulkInsertions (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point) (v : Fin k) :
    List (HalfEdge V G τ l) :=
  (List.finRange (V.arity (τ v))).map fun p => Sum.inl ⟨v, p⟩

/-- The insertions at the boundary vertex `b`, in order. -/
def boundaryInsertions (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (b : Fin (boundaryCount G l)) : List (HalfEdge V G τ l) :=
  (List.finRange (blockAt G l b).2.length).map fun p => Sum.inr ⟨b, p⟩

/-- Degree and rank of the factors in the order of the action: at each bulk vertex the
coefficient and then the fields, at each boundary vertex the composite field and then the fields,
the vertices themselves ranked first and the fields by `rank`. -/
def actionOrder (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (rank : HalfEdge V G τ l → ℕ) : List (ℤ × ℕ) :=
  ((List.finRange k).flatMap fun v => ((V.coeffDegree (τ v) : ℤ), v.1) ::
      (bulkInsertions V G τ l v).map fun h => (fieldDegree n h.field, rank h)) ++
    (List.finRange (boundaryCount G l)).flatMap fun b =>
      (compositeDegree n (blockAt G l b).1 (blockAt G l b).2.length, k + b.1) ::
        (boundaryInsertions V G τ l b).map fun h => (fieldDegree n h.field, rank h)

/-- A factor of the integrand: a form on the tangent vectors of a configuration, and the
position of the variable whose parameter stands to its left, if there is one. -/
abbrev Factor (n k m N : ℕ) : Type :=
  HomForm (ConfigurationVector n k m) × Option (Fin N)

variable {V G}

/-- The point of an insertion in `M`. -/
def HalfEdge.point (x : Fin k → M) (y : Fin (boundaryCount G l) → N) : HalfEdge V G τ l → M
  | Sum.inl h => x h.1
  | Sum.inr h => G.incl (y h.1)

/-- The differential of the position of an insertion. -/
def HalfEdge.pointDeriv (y : Fin (boundaryCount G l) → N) :
    HalfEdge V G τ l →
      ConfigurationVector n k (boundaryCount G l) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
  | Sum.inl h => (ContinuousLinearMap.proj h.1).comp (ContinuousLinearMap.fst ℝ _ _)
  | Sum.inr h =>
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl (y h.1)).comp
        ((ContinuousLinearMap.proj h.1).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The form of the residual field carried by the variable at position `a`, at the point `x`. -/
def residualForm (a : Fin l.length) (x : M) : HomForm (EuclideanSpace ℝ (Fin (n + 1))) :=
  match l.get a with
  | ⟨Sum.inl (true, _, r), c⟩ =>
      ⟨G.deg r, (show ℝ from c) •
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (G.deg r)]→L[ℝ] ℝ from G.chi r x)⟩
  | ⟨Sum.inl (false, _, r), c⟩ =>
      ⟨n + 1 - G.deg r, (show ℝ from c) •
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from G.chiDual r x)⟩
  | ⟨Sum.inr _, _⟩ => ⟨0, 0⟩

/-- The form of the boundary variable at position `a`, at the point `y`. -/
def boundaryForm (a : Fin l.length) (y : N) : HomForm (EuclideanSpace ℝ (Fin n)) :=
  match l.get a with
  | ⟨Sum.inl _, _⟩ => ⟨0, 0⟩
  | ⟨Sum.inr (inA, _, q), α⟩ =>
      ⟨q, show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
        (show sideForms n N (bif inA then G.aPart else G.aPartᶜ) q from α).1 y⟩

/-- The propagator between two insertions as a form on configurations, the first at the `A`-end. -/
def HalfEdge.edgeForm (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (h h' : HalfEdge V G τ l) : HomForm (ConfigurationVector n k (boundaryCount G l)) :=
  ⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
      from G.eta (h.point x y, h'.point x y)).compContinuousLinearMap
    ((h.pointDeriv y).prod (h'.pointDeriv y))⟩

/-- The factor standing at an insertion: the propagator at the `A`-end of an edge, the residual
field at a leaf, none at the `B`-end of an edge. -/
def HalfEdge.factor (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) (h : HalfEdge V G τ l) :
    Option (Factor n k (boundaryCount G l) l.length) :=
  match P h, h.field with
  | Sum.inl h', Sum.inl _ => some (h.edgeForm x y h', none)
  | Sum.inl _, Sum.inr _ => none
  | Sum.inr a, _ => some
      (⟨(residualForm a (h.point x y)).1,
        (residualForm a (h.point x y)).2.compContinuousLinearMap (h.pointDeriv y)⟩, some a)

variable (V G)

/-- The factors at the vertices: the coefficients at the bulk vertices and the boundary fields. -/
def vertexFactors (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) : List (Factor n k (boundaryCount G l) l.length) :=
  ((List.finRange k).map fun v =>
      (⟨(V.coeffAt (τ v) (x v)).1, (V.coeffAt (τ v) (x v)).2.compContinuousLinearMap
        ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))⟩, none)) ++
    (List.finRange (boundaryCount G l)).map fun b =>
      (⟨(boundaryForm ((boundaryPositions G l).get b) (y b)).1,
        (boundaryForm ((boundaryPositions G l).get b) (y b)).2.compContinuousLinearMap
          ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))⟩,
        some ((boundaryPositions G l).get b))

/-- All insertions, in order. -/
def insertionList (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point) :
    List (HalfEdge V G τ l) :=
  (List.finRange k).flatMap (bulkInsertions V G τ l) ++
    (List.finRange (boundaryCount G l)).flatMap (boundaryInsertions V G τ l)

/-- The factors of the integrand of a graph in the order of their ranks: the coefficients of the
bulk vertices, the boundary fields, the propagators and residual fields. -/
def graphFactors (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) : List (Factor n k (boundaryCount G l) l.length) :=
  vertexFactors V G τ l x y ++
    (insertionList V G τ l).filterMap (HalfEdge.factor P x y)

/-- The parameter degree at an optional position. -/
def parameterDegree {W : GradedSpace} (l : List W.Point) : Option (Fin l.length) → ℤ
  | none => 0
  | some a => W.degree (l.get a).1

/-- The exponent of the sign of moving the parameters of a product of factors to the left. -/
def parameterParity {W : GradedSpace} {l : List W.Point} {m : ℕ} :
    List (Factor n k m l.length) → ℤ
  | [] => 0
  | f :: fs => (f.1.1 : ℤ) * (fs.map fun g => parameterDegree l g.2).sum + parameterParity fs

/-- The Koszul sign of bringing the parameters of a product of factors in front of the integral,
in the order of the list of variables: out of the product, through an integral of dimension
`dim`, and into this order. -/
def parameterSign {W : GradedSpace} {l : List W.Point} {m : ℕ}
    (fs : List (Factor n k m l.length)) (dim : ℕ) : ℤˣ :=
  (parameterParity fs + (dim : ℤ) * (fs.map fun g => parameterDegree l g.2).sum).negOnePow *
    sortingSign (fs.filterMap fun f => f.2.map fun a => (parameterDegree l (some a), a.1))

/-- The integrand of a graph, as a form of top degree on configurations: the Koszul signs times
the wedge product of the coefficients, boundary fields, propagators and residual fields.  Listing
the fields at the vertices in another order changes it by the sign of reordering the action alone
(`BVBFV.Relettering.graphIntegrand_graphMap`).  The product of the vertices in the order bulk
vertices, boundary vertices is rearranged by the Koszul rule for the total degree, an edge with its
`A`-end first; the parameters of the variables go to the left of the integral.

See more: cmr-perturbative-quantum-gauge p.50
Convention: the form `ω_Γ` for named vertices, evaluated at a configuration on tangent vectors, with all Koszul signs; the constants are in `BVBFV.graphWeight`; defined for every pairing `P`, meant for the graphs of `BVBFV.IsGraph`. -/
def graphIntegrand (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  (((sortingSign (actionOrder V G τ l (HalfEdge.rank P)) *
      parameterSign (graphFactors V G τ l P x y)
        (k * (n + 1) + boundaryCount G l * n) : ℤˣ) : ℤ) : ℂ) *
    (wedgeValue ((graphFactors V G τ l P x y).map Prod.fst) w : ℂ)

/-- The constant of a boundary vertex with `p` fields: `(i/ħ)^p` for `[𝔸^I]`, `((-1)^(d-1) i/ħ)^p`
for `[𝔹_I]`, the power of `ħ` left out, times the sign `(-1)^(d C(p, 2))` of collecting the
fields into the composite one. -/
def blockConstant (n : ℕ) (inA : Bool) (p : ℕ) : ℂ :=
  (if inA then Complex.I else (-1) ^ n * Complex.I) ^ p * (-1) ^ (p.choose 2 * (n + 1))

/-- The number of edges of a graph. -/
def edgeCount (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : ℕ :=
  (Finset.univ.filter fun h => (P h).isLeft).card / 2

/-- The weight of a graph: `(i/ħ)` for each bulk vertex, the constants of the boundary vertices,
`(-1)^d i ħ` for each edge, times the integral of the integrand over configurations. -/
def graphWeight [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
    (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : LaurentPolynomial ℂ :=
  hbarMonomial
    (Complex.I ^ k * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
        ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l P *
      configurationIntegral oM oN (graphIntegrand V G τ l P))
    ((edgeCount V G τ l P : ℤ) - k - ∑ b, ((blockAt G l b).2.length : ℤ))

open Classical in
/-- The **state** of the BF-like theory `V` for the gauge data `G`, without its constant
normalising factor: the coefficient of `k` vertices on a list of residual and composite boundary
variables is `1/k!` times the sum over the monomials at `k` bulk vertices and over the graphs on
them and on the boundary vertices of the variables, without short loops, of the weights. When the
graphs converge it is, as in the source, the exponential of the sum over the connected graphs:
`Supplements.feynmanState_eq_mul_exp`, and for the graphs without fields
`StatementNotions.BVBFV.derivative_feynmanState_nil`. The graphs with named vertices, divided by `k!`,
are the isomorphism classes of graphs, each divided by the number of its automorphisms
(`Supplements.coeff_feynmanState_eq_sum_isomorphismClasses`). A composite boundary field of `p`
letters has no factor `1/p!` here, as it has in the source. The boundary operators carry the
matching factors.

See more: cmr-perturbative-quantum-gauge p.50
See more: cmr-perturbative-quantum-gauge p.53
Convention: `exp` of connected graphs as all graphs with named vertices over `k!`; a formal variable counts vertices; no edges at one vertex (right for unimodular `V`); integrals over distinct points, meant if `FeynmanStateConverges`; `∏ T_M` left out; `p` fields at one boundary vertex: `(±i/ħ)^p`, signed. -/
def feynmanState [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) :
    List (G.variables ι).Point → StateRing := fun l =>
  PowerSeries.mk fun k => (k.factorial : ℂ)⁻¹ •
    ∑ τ : Fin k → V.Monomial,
      ∑ P ∈ Finset.univ.filter (IsGraph V G τ l), graphWeight V G oM oN τ l P

/-- The Feynman graphs of `V` **converge** for the gauge data `G`: the integral of each of them over
configurations of distinct points converges absolutely. The forms of a gauge fixing have this
property (`BVBFV.feynmanStateConverges_gaugeData`).

See more: cmr-perturbative-quantum-gauge p.50
Convention: a property of `V` and `G`; it takes the place of the smoothness of the integrands on the compactified configuration spaces, which gives it. -/
def FeynmanStateConverges [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) : Prop :=
  ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length), IsGraph V G τ l P →
      IsConfigurationIntegrable oM oN (graphIntegrand V G τ l P)

end BVBFV
