/-
The surgery HQFT of an anomaly free modular crossed category.
-/
import Canon.FurtherTheory.GraphHQFT.AnomalyFree
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.HQFT.CircleModels
import Canon.Topology.EilenbergMacLane

/-!
# The surgery HQFT

The surgery formula gives a number for every coloured `G`-graph in a closed manifold.  The surgery
HQFT is the theory whose spaces are spanned by the coloured `G`-graphs that fill a surface, on which
cobordisms act by gluing, and which has these numbers on closed manifolds.

## Main definitions

* `FurtherTheory.GraphHQFT.Filling`: the coloured `G`-graphs that fill a surface.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.value`: the number that the surgery formula gives.
* `DefectTQFT.IsSurgeryHQFT`: a theory is the surgery HQFT of a crossed category.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable (S φ) in
/-- The coloured `G`-graphs that fill the X-surface `M`: those from the empty surface to `M`. -/
abbrev Filling (M : XManifold.{0} X x 2) : Type _ :=
  ColouredCobordism (.ofXManifold S φ (Model.emptyX X x 2)) (.ofXManifold S φ M)

namespace SurgeryPresentation

variable [PivotalCategoryB C] {P : ColouredXGraph S φ} (Q : SurgeryPresentation P.toXGraph)
  (D : Q.Drawing φ)

/-- The sum `∑_λ (∏ dim λ(i)) F(Ω̄^λ)` over the ways `λ` to colour every component of the link by an
object of its degree in the representative set `J` of simple objects. -/
def colourSum (hS : S.IsGRibbon) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) : k :=
  ∑ l : ∀ i, Fin (n (Q.linkDegree φ D.linkTrack i)),
    (∏ i, PivotalCategoryB.scalarDim k (J _ (l i))) *
      endScalar k (Q.graphValue D (fun i => J _ (l i)) hS fun i => hJ.mem _ (l i))

/-- The value `Δ^(-n-1) ∑_λ (∏ dim λ(i)) F(Ω̄^λ)` of a presentation with `n` link components in an
anomaly free modular category with canonical rank `Δ`. The value does not depend on the drawing
(`Supplements.GraphHQFT.value_eq`), nor, for an upright graph coloured by a `G`-modular category
over an algebraically closed field, on the presentation
(`ComplementaryLemmas.SurgeryQuotient.value_eq_value`). Every upright `G`-graph in a closed connected
manifold has a presentation with a drawing (`FurtherTheory.GraphHQFT.exists_drawing`).

See more: turaev-virelizier-3-dimensional-homotopy p.27
See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: read off a drawing; endomorphisms of the unit object, the scalars in a modular category, are read as scalars. -/
def value (hS : IsAnomalyFree S) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) : k :=
  hS.canonicalRank ^ (-(Q.components : ℤ) - 1) * Q.colourSum D hS.isModularGraded.isGRibbon hJ

end SurgeryPresentation

end FurtherTheory.GraphHQFT

namespace DefectTQFT

open FurtherTheory FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The theory `H` with target a `K(G, 1)` is the **surgery HQFT** `τ_B` of the anomaly free
`G`-modular category `S` with canonical rank `D`.  Over an algebraically closed field this theory
exists and is unique up to isomorphism, and its spaces are the quotients of the spaces of coloured
graphs by the relations that come from the surgery formula:
`ComplementaryLemmas.SurgeryQuotient.exists_isSurgeryHQFT_iff_nonempty_iso`.  In characteristic zero every
HQFT that extends to a graph HQFT with the numbers of the surgery formula is this one:
`ComplementaryLemmas.SurgeryQuotient.isSurgeryHQFT_of_extends`.

Convention: of the non-degenerate surgery graph HQFT, whose restriction this is, only the vectors of upright graphs filling surfaces without marked points are asked for, which span their spaces; on closed manifolds the formula is asked for connected ones, the others by the tensor product. 

Every upright coloured `G`-graph `P` that fills an X-surface has a vector `v P` in the space of this
surface, such that

* on surfaces: these vectors span the space of every X-surface;
* on cobordisms: the vector of a graph with a cobordism `W` glued on is the image of the vector of
  the graph under the map of `W`;
* on disjoint unions: the vector of a disjoint union is the tensor product of the vectors;
* on closed connected manifolds: the vector is the scalar that the surgery formula gives for every
  surgery presentation of the graph and every representative set of simple objects.

See more: turaev-virelizier-3-dimensional-homotopy p.26
See more: turaev-virelizier-3-dimensional-homotopy p.27
See more: turaev-virelizier-3-dimensional-homotopy p.28 -/
def IsSurgeryHQFT (S : BraidedGCrossed k G C) (D : k) (φ : FundamentalGroup.Concat X x ≃* G)
    (H : HQFT.{0} X x 2 k) : Prop :=
  IsEilenbergMacLaneOneB G X ∧ ∃ hS : IsAnomalyFree S, hS.canonicalRank = D ∧
  ∃ v : ∀ {M : XManifold.{0} X x 2} (P : Filling S φ M), P.graph.IsUpright → H.space M,
    (∀ M : XManifold.{0} X x 2,
      Submodule.span k {y | ∃ (P : Filling S φ M) (hP : P.graph.IsUpright), y = v P hP} = ⊤) ∧
    (∀ (W : XCobordism.{0} X x 2) (P : Filling S φ W.xBase₀) (hP : P.graph.IsUpright)
      (Q : Filling S φ W.xBase₁) (hQ : Q.graph.IsUpright),
      Nonempty (P.Composite (.ofXCobordism S φ W (.refl _) (.refl _)) Q) →
        v Q hQ = H.τ W (v P hP)) ∧
    (∀ {M N L : XManifold.{0} X x 2} (U : M.DisjointUnion N L) (P : Filling S φ M)
      (hP : P.graph.IsUpright) (P' : Filling S φ N) (hP' : P'.graph.IsUpright)
      (Q : Filling S φ L) (hQ : Q.graph.IsUpright),
      (∃ U₀, Nonempty (ColouredCobordism.DisjointUnion U₀ (.ofXManifold U) P P' Q)) →
        H.tensorIso U (v Q hQ) = v P hP ⊗ₜ v P' hP') ∧
    ∀ (P : Filling S φ (Model.emptyX X x 2)) (hP : P.graph.IsUpright)
      (Q : SurgeryPresentation P.toXGraph) (D : Q.Drawing φ) (N : G → ℕ) (J : ∀ a, Fin (N a) → C)
      (hJ : S.grading.IsRepresentativeSet k N J),
      H.unitIso (Model.emptyX X x 2) inferInstance (v P hP) = Q.value D hS hJ

end DefectTQFT

end
