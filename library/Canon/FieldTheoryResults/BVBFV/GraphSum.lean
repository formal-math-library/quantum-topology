/-
The sum over the Feynman graphs of a BF-like theory.
-/
import Canon.FieldTheory.BVBFV.GraphOrder
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# The sum over Feynman graphs

The state of a BF-like theory on a manifold `M` with boundary is a function of residual fields and
composite boundary fields.  A Feynman graph has a form on the configurations of its vertices: the
wedge product of the coefficients at the bulk vertices, the boundary fields, the propagators of the
edges and the residual fields of the leaves.  The sum of the integrals over all graphs is the state
up to its torsion factor.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.graphForm`: the form of a graph.
* `FieldTheoryResults.BVBFV.ResidualSpace.graphSum`: the sum over all graphs.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {V : BFLikeTheory n M (1 : ι → ℤ)} {k : ℕ}

section

variable {m : ℕ} {J : Fin m → Bool × List ι} (Γ : FeynmanGraph V k J)

/-- The factors of the terms of the action at the vertices: the coefficient at a bulk vertex, the
composite field at a boundary vertex, and the fields at the half-edges. -/
abbrev ActionFactor : Type :=
  (Fin k ⊕ Fin m) ⊕ HalfEdge V Γ.monomial J

/-- The total degree of a factor. -/
def factorDegree : Γ.ActionFactor → ℤ
  | Sum.inl (Sum.inl v) => V.coeffDegree (Γ.monomial v)
  | Sum.inl (Sum.inr b) => compositeDegree n (J b).1 (J b).2.length
  | Sum.inr h => fieldDegree n h.field

/-- The Koszul sign of bringing the terms of the action, at each vertex the coefficient or composite
field followed by the other fields, into the order of the form of the graph: coefficients, composite
fields, edges, leaves. -/
def sign : ℤˣ :=
  let vertices := (List.finRange k).map Sum.inl ++ (List.finRange m).map Sum.inr
  reorderingSign Γ.factorDegree
    (vertices.flatMap fun a => Sum.inl a :: (halfEdgesAt V _ _ a).map Sum.inr)
    (vertices.map Sum.inl ++ (Γ.edges.flatMap fun e => [Sum.inr e.1, Sum.inr e.2]) ++
      Γ.leaves.map Sum.inr)

end

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The boundary vertices for a list of fields: the positions of its boundary fields. -/
def boundaryVertices (l : List (compositeSpace n N ι ρ aPart deg).Point) : List (Fin l.length) :=
  (List.finRange l.length).filter fun a => (CompositeIndex.block? (l.get a).1).isSome

/-- The composite field at a boundary vertex. -/
def boundaryWord (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (b : Fin (boundaryVertices l).length) : Bool × List ι :=
  (CompositeIndex.block? (l.get ((boundaryVertices l).get b)).1).getD (true, [])

variable {l : List (compositeSpace n N ι ρ aPart deg).Point}

/-- The ways of decorating the leaves of a graph with the residual fields in `l`: each leaf `A^i`
carries a field `z^{i,r}`, each leaf `B_i` a field `z⁺_{i,r}`, and each residual field is used
once. -/
def Decoration (Γ : FeynmanGraph V k (boundaryWord l)) : Type :=
  {δ : {h // Γ.partner h = none} ≃ {a : Fin l.length // CompositeIndex.block? (l.get a).1 = none} //
    ∀ h, ∃ i r, h.1.field = Sum.inl i ∧ (l.get (δ h)).1 = Sum.inl (true, i, r) ∨
      h.1.field = Sum.inr i ∧ (l.get (δ h)).1 = Sum.inl (false, i, r)}

open Classical in
instance (Γ : FeynmanGraph V k (boundaryWord l)) : Fintype Γ.Decoration :=
  inferInstanceAs (Fintype (Subtype _))

/-- The leaves in order, each with the position of its residual field. -/
def Decoration.leaves {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration) :
    List (HalfEdge V Γ.monomial (boundaryWord l) × Fin l.length) :=
  (Γ.leaves.attachWith _ fun _ h => Option.isNone_iff_eq_none.1 (List.mem_filter.1 h).2).map
    fun h => (h.1, δ.1 h)

end BVBFV.FeynmanGraph

namespace Supplements

/-- The value of the form `a` on `N` vectors, zero unless `N` is its degree. -/
def formValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : BVBFV.HomForm E) {N : ℕ}
    (w : Fin N → E) : ℝ :=
  if h : a.1 = N then a.2 (w ∘ Fin.cast h) else 0

end Supplements

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (W : ResidualSpace P)

/-- The graded space of the residual fields of `W` and the composite boundary fields, with the
components `ι`. -/
abbrev fields (ι : Type) : GradedSpace :=
  compositeSpace n P.N ι W.Res P.aPart W.deg

/-- The form on `M` of a residual field at a point: a multiple of `chi r` or of `chiDual r`. -/
def residualForm (x : P.M) : (W.fields ι).Point → HomForm (EuclideanSpace ℝ (Fin (n + 1)))
  | ⟨Sum.inl (true, _, r), c⟩ => ⟨W.deg r, (show ℝ from c) •
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg r)]→L[ℝ] ℝ from (W.chi r).1 x)⟩
  | ⟨Sum.inl (false, _, r), c⟩ => ⟨n + 1 - W.deg r, (show ℝ from c) •
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ from
        (W.chiDual r).1 x)⟩
  | ⟨Sum.inr _, _⟩ => ⟨0, 0⟩

/-- The form on the boundary of a boundary field at a point. -/
def boundaryForm (y : P.N) : (W.fields ι).Point → HomForm (EuclideanSpace ℝ (Fin n))
  | ⟨Sum.inl _, _⟩ => ⟨0, 0⟩
  | ⟨Sum.inr (inA, _, q), α⟩ =>
      ⟨q, show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
        (show sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q from α).1 y⟩

section

variable {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k m : ℕ} (x : Fin k → P.M) (y : Fin m → P.N)

/-- The point of `M` at which a vertex lies. -/
def vertexPoint : Fin k ⊕ Fin m → P.M :=
  Sum.elim x fun b => P.incl (y b)

/-- The differential of the point at which a vertex lies. -/
def vertexDeriv : Fin k ⊕ Fin m → ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
  | Sum.inl v => (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)
  | Sum.inr b =>
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (y b)).comp
        ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))

end

section

variable {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}
  (Γ : FeynmanGraph V k (boundaryWord l)) (δ : Γ.Decoration)
  (x : Fin k → P.M) (y : Fin (boundaryVertices l).length → P.N)

variable {Γ} in
/-- The factors of the form of a graph, each with the position of the field whose parameter stands
to its left, if there is one: the coefficients at the bulk vertices, the boundary fields, the
propagators of the edges and the residual fields of the leaves. -/
def graphFactors : List (Factor n k (boundaryVertices l).length l.length) :=
  ((List.finRange k).map fun v =>
      (⟨(V.coeffAt (Γ.monomial v) (x v)).1,
        (V.coeffAt (Γ.monomial v) (x v)).2.compContinuousLinearMap
          (vertexDeriv y (Sum.inl v))⟩, none)) ++
    ((List.finRange (boundaryVertices l).length).map fun b =>
      (⟨(W.boundaryForm (y b) (l.get ((boundaryVertices l).get b))).1,
        (W.boundaryForm (y b) (l.get ((boundaryVertices l).get b))).2.compContinuousLinearMap
          ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))⟩,
        some ((boundaryVertices l).get b))) ++
    (Γ.edges.map fun e =>
      (⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin n]→L[ℝ] ℝ from W.propagator
          (vertexPoint x y e.1.vertex, vertexPoint x y e.2.vertex)).compContinuousLinearMap
            ((vertexDeriv y e.1.vertex).prod (vertexDeriv y e.2.vertex))⟩, none)) ++
    δ.leaves.map fun h =>
      (⟨(W.residualForm (vertexPoint x y h.1.vertex) (l.get h.2)).1,
        (W.residualForm (vertexPoint x y h.1.vertex) (l.get h.2)).2.compContinuousLinearMap
          (vertexDeriv y h.1.vertex)⟩, some h.2)

/-- The **form `ω_Γ` of a Feynman graph** on the configurations of its vertices, at the
configuration `(x, y)`, for the residual fields that `δ` gives to the leaves: the wedge product of
the coefficients at the bulk vertices, the boundary fields, the propagators of the edges and the
residual fields of the leaves.  The sign is that of the Koszul rule for total degrees: the terms of
the action are brought into the order of the product, the outgoing half of an edge first, and the
parameters of the fields `l` to the left of the integral.  The integrals of these forms converge
(`FieldTheoryResults.BVBFV.isConfigurationIntegrable_graphForm`), and on a closed manifold they obey Stokes'
theorem with the faces of the configuration space
(`FieldTheoryResults.BVBFV.ResidualSpace.sum_faceIntegral_graphForm`).

See more: cmr-perturbative-quantum-gauge p.50
Convention: the polynomial `ω_Γ` is given by its values on lists of fields, each used once; the vertices are numbered and stay apart, the configuration space not being compactified; boundary fields may be composite, as for the full state; the graph may have several components; the fields have degrees, so that the page's wedge product carries signs, here the Koszul sign for total degrees of bringing the terms of the action into the order of the product and the parameters of the fields in front of the integral. -/
def graphForm : HomForm (ConfigurationVector n k (boundaryVertices l).length) :=
  ⟨degreeSum ((W.graphFactors δ x y).map Prod.fst),
    (Γ.sign * parameterSign (W.graphFactors δ x y)
      (k * (n + 1) + (boundaryVertices l).length * n)) •
        wedgeList ((W.graphFactors δ x y).map Prod.fst)⟩

/-- The weight of a graph in the state: `i/ħ` for each bulk vertex, the constants of the boundary
vertices and `(-1)^d i ħ` for each edge, times the integral of the form of the graph, which is zero
unless the form has top degree. -/
def graphWeight : LaurentPolynomial ℂ :=
  hbarMonomial
    (Complex.I ^ k * (∏ b, blockConstant n (boundaryWord l b).1 (boundaryWord l b).2.length) *
        ((-1) ^ (n + 1) * Complex.I) ^ Γ.edges.length *
      configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (Supplements.formValue (W.graphForm Γ δ x y) w : ℂ))
    ((Γ.edges.length : ℤ) - k - ∑ b, ((boundaryWord l b).2.length : ℤ))

end

/-- The **sum over Feynman graphs**: on the fields `l`, the coefficient of the power `k` of the
formal variable is the sum of the weights of the graphs with `k` numbered bulk vertices over `k!`,
which is the exponential of the connected graphs. -/
def graphSum (V : BFLikeTheory n P.M (1 : ι → ℤ)) (l : List (W.fields ι).Point) : StateRing :=
  PowerSeries.mk fun k => (k.factorial : ℂ)⁻¹ •
    ∑ Γ : FeynmanGraph V k (boundaryWord l), ∑ δ : Γ.Decoration, W.graphWeight Γ δ

end FieldTheoryResults.BVBFV.ResidualSpace
