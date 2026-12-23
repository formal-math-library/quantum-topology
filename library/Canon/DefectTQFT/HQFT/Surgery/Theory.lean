/-
The surgery HQFT with gluing anomaly of a modular crossed category.
-/
import Canon.DefectTQFT.HQFT.Surgery
import Canon.DefectTQFT.HQFT.Surgery.Theory.Bordism
import Canon.FurtherTheory.GraphHQFT.SurgeryTheory
import Canon.Lemmas.HQFT.CircleModels

/-!
# The surgery theory with gluing anomaly

The theory that surgery constructs from a `G`-modular category and a square root `D` of the
dimension of its neutral component is the restriction to surfaces without marked points of the
non-degenerate theory on extended coloured cobordisms whose invariant of a closed connected manifold
`(M, Ω, n)` is `δ ^ (n - σ(L)) D ^ (-m - 1) ∑_λ (∏ dim λ) F(L_λ ∪ Ω)`.  It is given here by a vector
for each extended graph that fills a surface: the vectors span the space of every extended surface
and are carried by weighted cobordisms and by disjoint unions.

## Main definitions

* `DefectTQFT.ExtendedXSurface.Filling`: extended coloured graphs that fill an extended X-surface.
* `DefectTQFT.ExtendedColouredXGraph.surgeryValue`: the surgery formula with anomaly.
* `DefectTQFT.IsSurgeryExtendedHQFT`: a theory is the surgery HQFT with gluing anomaly.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory.GraphHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

namespace ExtendedXSurface

variable (X x) in
/-- The empty extended X-surface. -/
def empty : ExtendedXSurface X x where
  toXManifold := Model.emptyX X x 2
  lagrangian := ⊥
  isLagrangian :=
    have : IsEmpty (toClosedSurface (Model.emptyX X x 2)).carrier :=
      inferInstanceAs (IsEmpty PEmpty)
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _

theorem isEmpty_empty : IsEmpty (empty X x).toXManifold.M :=
  inferInstanceAs (IsEmpty PEmpty)

variable (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- An extended X-surface as an extended coloured surface without marked points. -/
def coloured (M : ExtendedXSurface X x) : ExtendedColouredSurface S φ where
  toColouredSurface := .ofXManifold S φ M.toXManifold
  lagrangian := M.lagrangian
  isLagrangian := M.isLagrangian

/-- The extended coloured graphs that fill the extended X-surface `M`: those from the empty surface
to `M`. -/
abbrev Filling (M : ExtendedXSurface X x) : Type _ :=
  ExtendedColouredXGraph ((empty X x).coloured S φ) (M.coloured S φ)

end ExtendedXSurface

open ExtendedXSurface

namespace ExtendedColouredXGraph

variable (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- A weighted X-cobordism as an extended coloured graph with no strata. -/
def ofXCobordism (W : WeightedXCobordism X x) :
    ExtendedColouredXGraph (W.base₀.coloured S φ) (W.base₁.coloured S φ) where
  toCobordism := .ofXCobordism S φ W.toXCobordism (.refl _) (.refl _)
  weight := W.weight

variable {S φ}

/-- The filling `Q` of the disjoint union `L` of `M` and `N` is the disjoint union of the fillings
`P` of `M` and `P'` of `N`, over the inclusions of `M` and `N` in `L`, and the weights are added. -/
def IsUnion {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : M.Filling S φ)
    (P' : N.Filling S φ) (Q : L.Filling S φ) : Prop :=
  (∃ U₀ U₁, (∀ m, U₁.i.toFun m = U.toDisjointUnion.i m) ∧
    (∀ m, U₁.j.toFun m = U.toDisjointUnion.j m) ∧ Nonempty (ColouredCobordism.DisjointUnion U₀ U₁
      P.toCobordism P'.toCobordism Q.toCobordism)) ∧ Q.weight = P.weight + P'.weight

/-- The signature `σ(L)` of the linking matrix of the surgery link `L` of a presentation, which has
the framing numbers on the diagonal. -/
def signature {P : GGraph X x} (Q : SurgeryPresentation P) : ℤ :=
  ((Q.link.toSphere.linkingMatrix fun i => (Q.tube.corePair i).sphereLinkingNumber 0 1).map
    (Int.cast : ℤ → ℝ)).signature

variable [PivotalCategoryB C]

/-- The scalar `δ ^ (n - σ) D ^ (-m - 1) ∑_λ (∏ dim λ) F(L_λ ∪ Ω)` of the **surgery formula**, for a
graph `Ω` of weight `n` in a closed connected manifold presented by a surgery link `L` with `m`
components and signature `σ`.  Over an algebraically closed field it depends neither on the link nor
on its drawing nor on the representatives of the simple objects:
`ComplementaryLemmas.ExtendedQuotient.surgeryValue_eq_surgeryValue`.  In an anomaly free category `Δ` is
such a `D` (`DefectTQFT.isNeutralRank_canonicalRank`), and with `D = Δ` it is the formula of
Turaev–Virelizier: `DefectTQFT.surgeryValue_eq_sum_colours`.

See more: cmrss-reshetikhin-turaev-tqfts p.13
See more: cmrss-reshetikhin-turaev-tqfts p.8
See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: wider than Turaev–Virelizier p.28: its hypotheses, anomaly free and `D` the canonical rank `Δ`, are dropped, as on p.2. Under them `δ = 1` and this is its value for every weight; without them this is `τ(M, n)` of CMRSS p.13 for `G`-graphs; `δ = D / Δ₋` (p.8); `F` read off a drawing. In full: common generalisation of Turaev–Virelizier p.28 (`G`-graphs, anomaly free, `D = Δ`) and CMRSS p.13 (`G = 1`, factor `δ ^ (n - σ)`): any square root `D` of the dimension; `δ = D / Δ₋`, with the neutral Gauss sum of the inverse twists; `F` is read off a drawing, as in `SurgeryPresentation`; the category is any `G`-modular one; square roots `D` are those of Turaev–Virelizier p.2 and CMRSS p.8, `-Δ` among them; in the anomaly free case with the canonical rank `D = Δ`, `δ = 1` and no weight enters; otherwise the weight `n` and the factor `δ ^ (n - σ)` are added, as without this factor the value depends on the link; `G`-graphs, presentations and the sum over link colours are those of Turaev–Virelizier. -/
def surgeryValue (P : (empty X x).Filling S φ) (Q : SurgeryPresentation P.toXGraph)
    (T : Q.Drawing φ) (hS : S.IsGModular) (D : {D : k // IsNeutralRank S D}) {N : G → ℕ}
    {J : ∀ a, Fin (N a) → C} (hJ : S.grading.IsRepresentativeSet k N J) : k :=
  (D / neutralGaussSum S (J 1) (hJ.mem 1) false) ^ (P.weight - signature Q) *
    (D ^ (-(Q.components : ℤ) - 1) * Q.colourSum T hS.2.2.1 hJ)

end ExtendedColouredXGraph

variable [PivotalCategoryB C]

/-- The theory `E` with target a `K(G, 1)` is the **surgery HQFT** `τ_B`, with gluing anomaly, of
the `G`-modular category `S` and the square root `D` of the dimension of its neutral component.
Vectors `v P` of the upright coloured graphs `P` that fill a surface span its space, cobordisms act
on them by gluing, and a graph in a closed manifold has the scalar of the surgery formula.

Convention: any `G`-modular category and square root `D` of its dimension (Turaev–Virelizier p.2), so with the Lagrangians and weights that p.3 omits (CMRSS p.12, p.13); p.26 is the anomaly free case `D = Δ`, needing none. No marked points; only vectors of upright graphs; given by conditions, not a quotient. In full: the HQFT `τ_B`, not the graph HQFT that extends it: only upright graphs that fill unmarked surfaces are kept; any square root `D` of the dimension, so with Lagrangians, weights and `δ = D / Δ₋` as CMRSS p.13 for `G = 1`; Turaev–Virelizier p.26 is the anomaly free case `D = Δ`, without these; square roots `D` are those of Turaev–Virelizier p.2, whose p.3 leaves Lagrangians and weights out, `-Δ` among them; the theory generalises the theory `τ_B` of an anomaly free category, which is the one for its canonical rank, the case `D = Δ`, `δ = 1`, to any rank `D`, and such a general theory exists only with Lagrangians and weights; the surfaces have no marked points; the theory is given by the conditions above, not built as a quotient of spaces spanned by graphs; of the non-degenerate graph theory only the vectors of upright graphs that fill unmarked surfaces are kept; the surgery formula is asked for connected closed fillings, and the others follow by `⊗`; the drawings are those of `SurgeryPresentation`, whose existence is not asked.

This space is the quotient of the span of the graphs by the right radical of the pairing with graphs
out of the surface: `ComplementaryLemmas.ExtendedQuotient.isSurgeryExtendedHQFT_iff_quotient`.  Over an
algebraically closed field `E` exists and is unique:
`ComplementaryLemmas.ExtendedQuotient.exists_isSurgeryExtendedHQFT_iff_isIsomorphic`.  For `G = 1` it is
the Reshetikhin–Turaev theory, spanned by all coloured ribbon graphs:
`ComplementaryLemmas.SurgeryRT.isSurgeryExtendedHQFT_iff_isIsomorphic_rtTheory`.  For `S` anomaly free and
`D = Δ` it is that of Turaev–Virelizier:
`ComplementaryLemmas.SurgeryQuotient.isSurgeryExtendedHQFT_iff_isIsomorphic`.  In characteristic zero every
theory with such vectors for all coloured graphs, upright or not, is this one:
`ComplementaryLemmas.ExtendedQuotient.isSurgeryExtendedHQFT_of_forall_graph`.

See more: cmrss-reshetikhin-turaev-tqfts p.13
See more: turaev-virelizier-3-dimensional-homotopy p.28
See more: turaev-virelizier-3-dimensional-homotopy p.26 -/
def IsSurgeryExtendedHQFT (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) (E : ExtendedHQFT X x k) : Prop :=
  IsEilenbergMacLaneOneB G X ∧ ∃ (hS : S.IsGModular) (hD : IsNeutralRank S D),
  ∃ v : ∀ {M : ExtendedXSurface X x} (P : M.Filling S φ), P.graph.IsUpright → E.space M,
    (∀ M : ExtendedXSurface X x,
      Submodule.span k {y | ∃ (P : M.Filling S φ) (hP : P.graph.IsUpright), y = v P hP} = ⊤) ∧
    (∀ (W : WeightedXCobordism X x) (P : W.base₀.Filling S φ) (hP : P.graph.IsUpright)
      (Q : W.base₁.Filling S φ) (hQ : Q.graph.IsUpright),
      P.IsComposite (.ofXCobordism S φ W) Q → v Q hQ = E.τ W (v P hP)) ∧
    (∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : M.Filling S φ)
      (hP : P.graph.IsUpright) (P' : N.Filling S φ) (hP' : P'.graph.IsUpright)
      (Q : L.Filling S φ) (hQ : Q.graph.IsUpright), ExtendedColouredXGraph.IsUnion U P P' Q →
        E.tensorIso U (v Q hQ) = v P hP ⊗ₜ v P' hP') ∧
    ∀ (P : (empty X x).Filling S φ) (hP : P.graph.IsUpright)
      (Q : SurgeryPresentation P.toXGraph) (T : Q.Drawing φ) (N : G → ℕ) (J : ∀ a, Fin (N a) → C)
      (hJ : S.grading.IsRepresentativeSet k N J),
      E.unitIso (empty X x) isEmpty_empty (v P hP) = P.surgeryValue Q T hS ⟨D, hD⟩ hJ

end DefectTQFT

end
