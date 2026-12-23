/-
Subgraphs that collapse to a point of the boundary, and their forms on the boundary.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Canon.FieldTheory.BVBFV.GraphOrder
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction

/-!
# Subgraphs collapsing at the boundary

The boundary of the compactified configuration space of a Feynman graph has faces where the vertices
of a subgraph come together at a point of the boundary of `M`.  The fibre of such a face is the
space of their relative positions, up to translations along the boundary and scalings.  The integral
over it of the limits of the propagators and of the coefficients of the vertices is a form on the
boundary, the coefficient of a term of the boundary operator.

The first bulk vertex fixes translations and scalings: its relative position is `(1, 0)`.

## Main definitions

* `FieldTheoryResults.BVBFV.CollapsingGraph`: a subgraph that may collapse at one part of the boundary.
* `FieldTheoryResults.BVBFV.ResidualSpace.limitingPropagator`: the propagator in the limit of a collapse.
* `FieldTheoryResults.BVBFV.ResidualSpace.collapseForm`: the form of a subgraph on the boundary.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι : Type}

section Graph

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- A **subgraph that may collapse to a point of the boundary**, of `∂₁M` for `inA = true` and of
`∂₂M` for `inA = false`: a Feynman graph with `k + 1` bulk vertices, whose boundary vertices carry
the composite fields of the words `I` on this part.  On `∂₁M` all its leaves are fields `B`, since
the fields `A` that lead out of it vanish there, and on `∂₂M` all are fields `A`.  For the composite
fields of a list they are the monomials at `k + 1` interaction vertices together with the joins of
`BVBFV.IsCollapsedGraph`, by `FieldTheoryResults.BVBFV.sum_collapsingGraph`.

See more: cmr-perturbative-quantum-gauge p.63
Convention: the source describes the principal part, where each boundary vertex has one half-edge, which is joined; in general letters of a composite field may also lead out of the subgraph; vertices are named, so the operator divides by `(k + 1)!` and not by automorphisms. -/
structure CollapsingGraph (V : BFLikeTheory n M (1 : ι → ℤ)) (inA : Bool) (k : ℕ) {m : ℕ}
    (I : Fin m → List ι) extends FeynmanGraph V (k + 1) fun b => (inA, I b) where
  /-- The leaves are fields that do not vanish on the part. -/
  field_leaf : ∀ h, partner h = none → h.field.isRight = inA

variable {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool} {k m : ℕ} {I : Fin m → List ι}

instance : Fintype (CollapsingGraph V inA k I) :=
  Fintype.ofInjective CollapsingGraph.toFeynmanGraph fun Γ Γ' h => by
    cases Γ; cases Γ'; cases h; rfl

/-- The sign of a word of `p` letters in the Feynman rules: `(-1) ^ (d p (p - 1) / 2)` for
collecting `p` boundary fields into a composite one, and `(-1) ^ (d - 1)` for each `𝔹`. -/
def wordSign (n : ℕ) (inA : Bool) (p : ℕ) : ℤˣ :=
  ((n + 1) * p.choose 2 + if inA then 0 else n * p : ℤ).negOnePow

namespace CollapsingGraph

variable (Γ : CollapsingGraph V inA k I)

/-- The word of the leaves. -/
def word : List ι :=
  Γ.leaves.map fun h => h.field.elim id id

/-- The number of loops, one plus the number of edges minus that of the vertices, where each joined
letter of a composite field counts as a boundary vertex of its own, so that only bulk vertices and
the edges between them matter. -/
def loops : ℤ :=
  Γ.edges.countP (fun e => e.1.isLeft && e.2.isLeft) - k

/-- The number of leaves at bulk vertices, which stand for derivatives. -/
def derivatives : ℕ :=
  Γ.leaves.countP (·.isLeft)

/-- The dimension of the space of relative positions. -/
def fibreDim (_ : CollapsingGraph V inA k I) : ℕ :=
  k * (n + 1) + m * n

/-- The degree of the form on the boundary: that of the coefficients and propagators less the
dimension of the fibre. -/
def formDegree : ℕ :=
  (∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n - Γ.fibreDim

/-- The factors of a term of the action: the coefficient at a bulk vertex or the composite field at
a boundary vertex, the fields at the half-edges, and, for `none`, the integral over the fibre. -/
abbrev ActionFactor : Type :=
  Option ((Fin (k + 1) ⊕ Fin m) ⊕ FeynmanGraph.HalfEdge V Γ.monomial fun b => (inA, I b))

/-- The degree of a factor of the action. -/
def factorDegree : Γ.ActionFactor → ℤ
  | some (Sum.inl (Sum.inl v)) => V.coeffDegree (Γ.monomial v)
  | some (Sum.inl (Sum.inr b)) => compositeDegree n inA (I b).length
  | some (Sum.inr h) => fieldDegree n h.field
  | none => -Γ.fibreDim

/-- The sign of the form of the subgraph: the Koszul sign of bringing the action, at each vertex the
coefficient or composite field followed by the other fields, into the order coefficients, edges,
integral, composite fields, leaves, times the signs of the words and `(-1) ^ (d - 1)` for the
boundary, for each edge and for each derivative. -/
def sign : ℤˣ :=
  reorderingSign Γ.factorDegree
      ((((List.finRange (k + 1)).map Sum.inl ++ (List.finRange m).map Sum.inr).flatMap fun a =>
          some (Sum.inl a) :: (FeynmanGraph.halfEdgesAt V _ _ a).map (some ∘ Sum.inr)) ++ [none])
      ((List.finRange (k + 1)).map (some ∘ Sum.inl ∘ Sum.inl) ++
        (Γ.edges.flatMap fun e => [some (Sum.inr e.1), some (Sum.inr e.2)]) ++
        none :: (List.finRange m).map (some ∘ Sum.inl ∘ Sum.inr) ++
        Γ.leaves.map (some ∘ Sum.inr)) *
    (n * (1 + Γ.edges.length + Γ.derivatives) : ℤ).negOnePow *
    (∏ b, wordSign n inA (I b).length) * wordSign n inA Γ.word.length

end CollapsingGraph

end Graph

variable {P : PolarisedManifold n}

/-- The relative positions of `k + 1` bulk points, the first one at `(1, 0)`, and `m` boundary
points in the half space, after a displacement of the point of collapse. -/
abbrev CollapseSpace (n k m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × ConfigurationVector n k m

/-- A point of a collapse at `y` at the scale `t`, in the charts at `y`: the displacement `z.1`
moves the point of collapse along the boundary. -/
def collapsingPoint (P : PolarisedManifold n) (y : P.N) {k m : ℕ} (t : ℝ) :
    Fin (k + 1) ⊕ Fin m → CollapseSpace n k m → P.M
  | Sum.inl v, z => (extChartAt (𝓡∂ (n + 1)) (P.incl y)).symm
      (extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl (collapseBase y z.1)) +
        t • (boundaryRelative z.2 v 0 • EuclideanSpace.single 0 1 +
          (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
            mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl y) (horizontalPart (boundaryRelative z.2 v))))
  | Sum.inr b, z => P.incl (collapseBase y (z.1 + t • z.2.2 b))

namespace ResidualSpace

variable (W : ResidualSpace P) {V : BFLikeTheory n P.M (1 : ι → ℤ)} {inA : Bool} {k m : ℕ}
  {I : Fin m → List ι} (Γ : CollapsingGraph V inA k I)

/-- The **limiting propagator** at the point `y` of the boundary between two points of a collapse
with the relative positions `u`. -/
def limitingPropagator (y : P.N) (a b : Fin (k + 1) ⊕ Fin m) (u : ConfigurationVector n k m) :
    CollapseSpace n k m [⋀^Fin n]→L[ℝ] ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t =>
    Manifold.pullback 𝓘(ℝ, CollapseSpace n k m) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun z => (collapsingPoint P y t a z, collapsingPoint P y t b z)) W.propagator (0, u)

/-- The coefficients of the bulk vertices at the point of collapse and the limiting propagators of
the edges. -/
def collapseFactors (y : P.N) (u : ConfigurationVector n k m) :
    List (HomForm (CollapseSpace n k m)) :=
  ((List.finRange (k + 1)).map fun v => ⟨V.coeffDegree (Γ.monomial v),
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
        Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (V.coeff (Γ.monomial v)) y)
        |>.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩) ++
    Γ.edges.map fun e => ⟨n, W.limitingPropagator y e.1.vertex e.2.vertex u⟩

open Classical in
/-- The **form of a collapsing subgraph** on its part of the boundary: at the point `y` the
integral, over the relative positions of the vertices up to translations along the boundary and
scalings, of the product of the coefficients and the limiting propagators. Renumbering the bulk
vertices, so another choice of the first one, changes the form by the sign of the new order of the
leaves alone: `FieldTheoryResults.BVBFV.ResidualSpace.collapseForm_renumber`. Times the composite fields of
the boundary vertices it is the form of the face of the configuration space where the subgraph
collapses: `FieldTheoryResults.BVBFV.boundaryFaceForm_eq_wedgeForm`. In Stokes' formula for the Feynman graphs
these faces add up to the perturbation of the boundary operator: `BVBFV.boundaryFaceSum_eq`.

See more: cmr-perturbative-quantum-gauge p.63
Convention: the first bulk vertex, at distance one from the point of collapse, fixes translations and scalings; the integral is over distinct positions, all but a null set of the compactification; signs, not given by the source, are those of the master equation; zero off the part. -/
def collapseForm : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin Γ.formDegree]→L[ℝ] ℝ := fun y =>
  if y ∈ (bif inA then P.aPart else P.aPartᶜ) then
    (((Γ.sign : ℤ) : ℝ) * relativeSign P.boundaryOrientation y (k + m)) •
      show EuclideanSpace ℝ (Fin n) [⋀^Fin Γ.formDegree]→L[ℝ] ℝ from
        ∫ u in relativeDomain m, fibreContraction Γ.formDegree relativeFrame
          (W.collapseFactors Γ y u)
  else 0

end ResidualSpace

end FieldTheoryResults.BVBFV
