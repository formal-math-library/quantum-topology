/-
Lasagna algebras made of the foam-theoretic Khovanov–Rozansky homology.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant

/-!
# The lasagna algebra of `gl_N` foam homology

The functorial `gl_N` homology built from foams makes a lasagna algebra.  We characterise it: a
lasagna algebra is the one of foam homology when it has, on the blackboard framed link of every
drawn diagram, the homology of that diagram in the framed normalisation, when a cobordism put in
a shell acts exactly by the maps of the movies that present it, and when split diagrams multiply
foam classes by putting foams side by side, as the Künneth homomorphism does.

## Main definitions

* `FoamCat.IsOrientedShellOver D S`: an oriented cobordism put in a shell.
* `FoamCat.IsSplitUnion X Y Z`: two drawn links side by side.
* `FoamCat.IsSplitProduct N k x y z`: `z` is the class of foams of `x` and `y` put side by side.
* `FoamCat.IsFoamKhRAlgebra A`: `A` is the lasagna algebra of foam homology.
-/

open scoped Manifold ContDiff DirectSum TensorProduct
open Knot GlFoam

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3

/-- The set `F` of pairs of vectors, as the positive bases of a surface, orients the cobordism `S`
put in the shell: a pair in `F` of vectors at a point of the shell is the image of a pair that,
reversed, is positive for `S`.  For a cobordism is oriented by (direction of the link, upwards) at
both ends and the surface of a diagram by (outwards, direction of the link). -/
def OrientsShell (F : Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) {m m' : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (S : LinkCobordism L L') : Prop :=
  ∀ q ∈ S.surface, ∀ u v,
    ((⟨Lasagna.radialPoint q, fderiv ℝ Lasagna.radialPoint q u⟩,
      ⟨Lasagna.radialPoint q, fderiv ℝ Lasagna.radialPoint q v⟩) :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ F →
      0 < Knot.wedge (S.coframe q) v u

/-- The diagram is the cobordism `S` put in the shell, with its orientation. -/
def IsOrientedShellOver {K K' : Lasagna.SphereLink}
    (D : Lasagna.Diagram (fun _ : Unit => K) K') {m m' : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (S : LinkCobordism L L') : Prop :=
  D.IsShellOver S ∧ OrientsShell D.surface.frames S

/-- The bidegree in which `KhR.part` of a drawn link is the part of bidegree `p = (h, q)` of the
blackboard framed link: it is `(h, q + (N - 1) w)`, with `w` the writhe. -/
def framedDegree (N : ℕ) (X : DrawnLink) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, p.2 + ((N : ℤ) - 1) * ∑ c, X.diagram.crossingSign c)

/-- The number of a crossing of two diagrams side by side: those of the first come first. -/
def joinedNumber (D D' : DrawnDiagram) : Fin D.numCrossings ⊕ Fin D'.numCrossings → ℕ :=
  Sum.elim (fun c => (c : ℕ)) fun c => D.numCrossings + c

/-- The diagram `D''` is `D`, left of the axis `x = 0`, next to `D'`, right of it: its segments are
those of the two and its crossings are those of `D` followed by those of `D'`. -/
def IsSideBySide (D D' D'' : DrawnDiagram) : Prop :=
  (∀ e, (D.tail e).1 < 0) ∧ (∀ e, 0 < (D'.tail e).1) ∧
    D.numCrossings + D'.numCrossings = D''.numCrossings ∧
    ∃ f : Fin D.numEdges ⊕ Fin D'.numEdges ≃ Fin D''.numEdges,
      (∀ x, D''.tail (f x) = Sum.elim D.tail D'.tail x ∧
        D''.head (f x) = Sum.elim D.head D'.head x) ∧
      ∀ x (c : Fin D''.numCrossings), (c : ℕ) = joinedNumber D D' x →
        D''.overEdge c = f (Sum.map D.overEdge D'.overEdge x) ∧
        D''.underEdge c = f (Sum.map D.underEdge D'.underEdge x)

/-- The drawn link `Z` is the split union of `X`, left of the plane `x₀ = 0`, and `Y`, right of
it: its link is the union of theirs, and its diagram is theirs side by side, placed as they are. -/
def IsSplitUnion (X Y Z : DrawnLink) : Prop :=
  (∀ x ∈ X.link.carrier, x 0 < 0) ∧ (∀ x ∈ Y.link.carrier, 0 < x 0) ∧
    Z.link.carrier = X.link.carrier ∪ Y.link.carrier ∧
    IsSideBySide X.diagram Y.diagram Z.diagram ∧
    Set.EqOn Z.chart X.chart (diagramSupport X.diagram) ∧
    Set.EqOn Z.chart Y.chart (diagramSupport Y.diagram)

open Metric in
/-- A two-ball diagram with straight surface: the balls are those of a split diagram and each point
of a link is joined by a segment to the same point of the outer sphere. -/
def IsStraightSplit {L : Bool → Lasagna.SphereLink} {T : Lasagna.SphereLink}
    (E : Lasagna.Diagram L T) : Prop :=
  (∀ b, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (E.ball b).toFun p = Lasagna.splitCentre b + (1 / 4 : ℝ) • p) ∧
  E.surface.carrier = {x | ∃ b, ∃ p ∈ (L b).carrier,
    x ∈ segment ℝ (Lasagna.splitCentre b + (1 / 4 : ℝ) • (p : EuclideanSpace ℝ (Fin 4)))
      (p : EuclideanSpace ℝ (Fin 4))}

/-- The state `t` makes the choices of `r` at the first crossings and those of `r'` at the
others. -/
def IsJointState {D D' D'' : DrawnDiagram} (r : D.State) (r' : D'.State) (t : D''.State) : Prop :=
  ∀ x (c : Fin D''.numCrossings), (c : ℕ) = joinedNumber D D' x →
    (t c : ℕ) = Sum.elim (fun c => (r c : ℕ)) (fun c => (r' c : ℕ)) x

/-- The foam `W` consists of the foams `F` and `G`, side by side: it has the triangles of both,
with their thicknesses and decorations. -/
def IsFoamUnion {Γ Γ' Γ'' : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween PlaneWeb.empty Γ') (W : FoamBetween PlaneWeb.empty Γ'') : Prop :=
  ∃ f : Fin F.numTriangles ⊕ Fin G.numTriangles ≃ Fin W.numTriangles,
    (∀ s, W.vertex (f (.inl s)) = F.vertex s ∧
      ∃ h : F.thickness (F.toFoam.facet s) = W.thickness (W.toFoam.facet (f (.inl s))),
        W.decoration (W.toFoam.facet (f (.inl s))) =
          castDecoration h (F.decoration (F.toFoam.facet s))) ∧
    ∀ s, W.vertex (f (.inr s)) = G.vertex s ∧
      ∃ h : G.thickness (G.toFoam.facet s) = W.thickness (W.toFoam.facet (f (.inr s))),
        W.decoration (W.toFoam.facet (f (.inr s))) =
          castDecoration h (G.decoration (G.toFoam.facet s))

variable (N : ℕ) (k : Type) [CommRing k]

open Classical in
/-- The chain at zero, with coefficients in `k`, of the foam `F` into the resolution `r`. -/
def foamChain {D : DrawnDiagram} {i : ℤ} (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1)) : D.SpecialChain N ℤ k i :=
  1 ⊗ₜ[ℤ] Submodule.Quotient.mk (LinearMap.single (SymPoly N ℤ)
    (fun s : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution s.1)) r
    (StateSpace.foamClass N ℤ F))

/-- The class `z` is the product of the classes `x` and `y` of diagrams that lie side by side: `x`
and `y` are the classes of cycles made of foams, and `z` is the class of the combination of these
foams put side by side in pairs, the tensor product of the two cycles. -/
def IsSplitProduct {D D' D'' : DrawnDiagram} (x : KhR N k D) (y : KhR N k D')
    (z : KhR N k D'') : Prop :=
  ∃ (i j i' j' : ℤ)
    (cx : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))))
    (cy : ↥(D'.specialPart N ℤ k i' j' ⊓
      LinearMap.ker (D'.specialDifferential N ℤ k i' (i' + 1))))
    (cz : ↥(D''.specialPart N ℤ k (i + i') (j + j') ⊓
      LinearMap.ker (D''.specialDifferential N ℤ k (i + i') (i + i' + 1))))
    (m n : ℕ) (a : Fin m → k) (b : Fin n → k)
    (r : Fin m → {r : D.State // D.stateDegree r = i})
    (r' : Fin n → {r : D'.State // D'.stateDegree r = i'})
    (t : Fin m → Fin n → {r : D''.State // D''.stateDegree r = i + i'})
    (F : ∀ u, FoamBetween PlaneWeb.empty (D.resolution (r u).1))
    (G : ∀ v, FoamBetween PlaneWeb.empty (D'.resolution (r' v).1))
    (W : ∀ u v, FoamBetween PlaneWeb.empty (D''.resolution (t u v).1)),
    (∀ u v, IsJointState (r u).1 (r' v).1 (t u v).1 ∧ IsFoamUnion (F u) (G v) (W u v)) ∧
    cx.1 = ∑ u, a u • foamChain N k (r u) (F u) ∧
    cy.1 = ∑ v, b v • foamChain N k (r' v) (G v) ∧
    cz.1 = ∑ u, ∑ v, (a u * b v) • foamChain N k (t u v) (W u v) ∧
    x = KhR.of N k D i j (Submodule.Quotient.mk cx) ∧
    y = KhR.of N k D' i' j' (Submodule.Quotient.mk cy) ∧
    z = KhR.of N k D'' (i + i') (j + j') (Submodule.Quotient.mk cz)

variable {N k}

open Metric in
/-- The identifications `e` are natural in the link: when an isotopy `G` of the sphere joins the
identity to `g` and carries `K` to `K'` through links of `ℝ³` with track `S`, they turn the
transport of `g` into the map of every movie presenting `S`. -/
def IsTransportNatural (A : Lasagna.Theory.{0} k N)
    (e : ∀ (X : DrawnLink) (K : Lasagna.SphereLink), Lasagna.IsVerticalLink K X.link →
      ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)) : Prop :=
  ∀ (X Y : DrawnLink) (K K' : Lasagna.SphereLink) (hK : Lasagna.IsVerticalLink K X.link)
    (hK' : Lasagna.IsVerticalLink K' Y.link)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hgK : K.IsMappedTo g K')
    (G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G q.1 q.2) →
      (∀ x, G 0 x = x) → (∀ x, G 1 x = g x) →
      ∀ (S : LinkCobordism X.link Y.link) (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
          (x, t) ∈ S.carrier ↔ stereoInv x ∈ G t '' K.carrier) →
        IsMovieMap N k X Y S f → ∀ p (x : A.space K p),
          (e Y K' hK' p (A.transport g hg K K' hgK p x)).1 = f (e X K hK p x).1

/-- The lasagna algebra `A` over `k` is **functorial `gl_N` Khovanov–Rozansky homology**, built
from foams.

* On the vertically framed link of a drawn link `X` of writhe `w` it has in bidegree `(h, q)` the
  homology of the diagram in bidegree `(h, q + (N - 1) w)`, by chosen isomorphisms.
* Under these a diagram that is a cobordism in a shell acts by the map of every movie of the
  cobordism, with no scalar or sign left free.
* They turn the transport of a diffeomorphism of the sphere into the map of every movie of the track
  of an isotopy from the identity to it.
* A straight two-ball diagram from two drawn links side by side to their split union puts the foams
  of two classes side by side: the Künneth homomorphism.

This is the algebra of the source: cut open along a tree, a lasagna diagram puts the foams of the
classes side by side and applies the map of a movie (`FoamCat.isFoamKhRAlgebra_iff_formula`).  For
`N ≥ 1` there is one over every principal ideal domain
(`StatementNotions.exists_isFoamKhRAlgebra_of_one_le`), and over every ring any two are isomorphic
(`FoamCat.exists_algebraEquiv`).

See more: mww-invariants-4-manifolds p.12
See more: mww-invariants-4-manifolds p.24
See more: mww-invariants-4-manifolds p.26
Convention: characterised, not constructed (the axioms carry this to all links and diagrams); framed q is that of `KhR.part` less `(N - 1)` times the writhe; `ℝ³` lies in the sphere by inverse stereographic projection; monoidality: foams side by side. -/
def IsFoamKhRAlgebra (A : Lasagna.Theory.{0} k N) : Prop :=
  ∃ e : ∀ (X : DrawnLink) (K : Lasagna.SphereLink), Lasagna.IsVerticalLink K X.link →
      ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p),
    IsTransportNatural A e ∧
    (∀ (X Y Z : DrawnLink) (L : Bool → Lasagna.SphereLink) (T : Lasagna.SphereLink)
      (hX : Lasagna.IsVerticalLink (L false) X.link) (hY : Lasagna.IsVerticalLink (L true) Y.link)
      (hZ : Lasagna.IsVerticalLink T Z.link) (E : Lasagna.Diagram L T),
      IsSplitUnion X Y Z → IsStraightSplit E →
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)) (z : KhR N k Z.diagram),
        IsSplitProduct N k (e X _ hX _ (v false)).1 (e Y _ hY _ (v true)).1 z →
          (e Z T hZ _ (A.evaluate E d v)).1 = z) ∧
    ∀ (X Y : DrawnLink) (K K' : Lasagna.SphereLink) (hK : Lasagna.IsVerticalLink K X.link)
      (hK' : Lasagna.IsVerticalLink K' Y.link) (S : LinkCobordism X.link Y.link)
      (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram)
      (E : Lasagna.Diagram (fun _ : Unit => K) K'),
      IsOrientedShellOver E S → IsMovieMap N k X Y S f → ∀ p (x : A.space K p),
        (e Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e X K hK p x).1

end FoamCat

end
