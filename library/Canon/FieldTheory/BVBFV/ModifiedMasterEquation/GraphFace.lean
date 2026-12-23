/-
The hidden faces of a Feynman graph.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.FaceIntegral

/-!
# Hidden faces

The hidden faces of the compactified configuration space of a Feynman graph are those where more
than two of its vertices come together in the bulk.  A Feynman graph in the sense of the Feynman
rules has no numbers and no field components: its vertices carry the whole vertex tensors, and its
form is a polynomial in the fields.  Its contribution is the sum over all ways to number its
vertices and to choose components, and over all ways to place the fields.

## Main definitions

* `BVBFV.FeynmanGraph.SameDiagram`: two numbered graphs with components have the same diagram.
* `FieldTheoryResults.BVBFV.ResidualSpace.FacesVanish`: the faces of every Feynman graph contribute zero.
* `FieldTheoryResults.BVBFV.ResidualSpace.FacesCancel`: those of all Feynman graphs together do.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.FeynmanGraph

/-- Two graphs have the same **Feynman diagram**: they differ by the numbers of the vertices, the
components of the fields and the monomials of the interaction, but not by the vertices, edges and
leaves and the directions of these.

See more: cmr-perturbative-quantum-gauge p.50 -/
def SameDiagram {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type}
    {s : ι → ℤ} {V : BFLikeTheory n M s} {k m : ℕ} {J : Fin m → Bool × List ι}
    (Γ Γ' : FeynmanGraph V k J) : Prop :=
  ∃ (bulk : Equiv.Perm (Fin k)) (boundary : Equiv.Perm (Fin m))
    (half : HalfEdge V Γ.monomial J ≃ HalfEdge V Γ'.monomial J),
    (∀ h, (half h).vertex = h.vertex.map bulk boundary) ∧
      (∀ h, (half h).field.isLeft = h.field.isLeft) ∧
        ∀ h, Γ'.partner (half h) = (Γ.partner h).map half

end BVBFV.FeynmanGraph

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}

/-- The integral of the form of a graph, with all ways to place the residual fields in `l` at its
leaves, over the faces where `p` of its bulk vertices come together in the bulk. -/
def bulkFaces {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}
    (Γ : FeynmanGraph V k (boundaryWord l)) (p : ℕ → Prop) [DecidablePred p] : ℂ :=
  ∑ δ : Γ.Decoration, ∑ s : Finset (Fin k) with p s.card, faceIntegral (W.graphForm Γ δ) s

variable (V : BFLikeTheory n P.M (1 : ι → ℤ)) (p : ℕ → Prop) [DecidablePred p]

open Classical in
/-- **The faces of every Feynman graph contribute zero** in total: the integrals of its form over
the faces of its compactified configuration space where `p` of its vertices come together at an
interior point add up to zero.  Hidden faces are those of more than two vertices.  They vanish in BF
theory (`FieldTheoryResults.BVBFV.ResidualSpace.facesVanish_two_lt_bf`) and, for propagators that are
symmetric up to smooth forms, in split Chern–Simons theory
(`FieldTheoryResults.BVBFV.ResidualSpace.facesVanish_two_lt_splitChernSimons`).

See more: cmr-perturbative-quantum-gauge p.59
Convention: a Feynman graph has no numbers and no components, so its form is the sum over both; the outer fields are given. -/
def FacesVanish : Prop :=
  ∀ (k : ℕ) (l : List (W.fields ι).Point) (Γ₀ : FeynmanGraph V k (boundaryWord l)),
    ∑ Γ with Γ₀.SameDiagram Γ, W.bulkFaces Γ p = 0

/-- **The faces of all Feynman graphs cancel**: the integrals of their forms over the faces where
`p` vertices come together at an interior point add up to zero when they are summed over all
diagrams with the same numbers of vertices and edges and the same outer fields. Equivalently, they
add up to zero in the sum over all diagrams with the constants and powers of `ħ` of the state
(`FieldTheoryResults.BVBFV.ResidualSpace.facesCancel_iff`).  For two vertices they do by the classical master
equation, unless the manifold has dimension one, or dimension three and the interaction is not
unimodular (`FieldTheoryResults.BVBFV.ResidualSpace.facesCancel_two_of_isUnimodular`).

See more: cmr-perturbative-quantum-gauge p.59
Convention: these numbers fix the power of `ħ`, so each coefficient of the sum over all diagrams is zero. -/
def FacesCancel : Prop :=
  ∀ (k e : ℕ) (l : List (W.fields ι).Point),
    ∑ Γ : FeynmanGraph V k (boundaryWord l) with Γ.edges.length = e, W.bulkFaces Γ p = 0

end FieldTheoryResults.BVBFV.ResidualSpace
