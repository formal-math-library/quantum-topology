/-
The lasagna algebra of foam homology: the map of every lasagna diagram, through a tree.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra

/-!
# The lasagna algebra of `gl_N` homology

A lasagna diagram is cut open along a tree that joins its spheres: what is left of the ball is
`ℝ³ × [0, 1]`, in which the surface is a cobordism from the input links, side by side, to the
output link.  The map of the diagram is the map of this cobordism after the monoidality map of
the homology of links of `ℝ³`.  A lasagna algebra is that of `gl_N` foam homology when this holds
for every diagram and every way to cut it open.

## Main definitions

* `FoamCat.IsSeenAs K g X`: the framed link `K` of the sphere is seen as the drawn link `X`.
* `FoamCat.IsTreeChart D X g g₀ Φ`: `Φ` makes `ℝ³ × [0, 1]` of what is left of `D` outside a tree.
* `FoamCat.IsRow X Y`, `FoamCat.IsRowProduct N k x y`: drawn links side by side, and the product of
  their classes.
* `FoamCat.IsKhRAlgebra A`: `A` is the lasagna algebra of foam homology.
-/

open scoped Manifold ContDiff
open Knot GlFoam Metric

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3

/-- The framed link `K` of the 3-sphere is seen as the drawn link `X` of `ℝ³`, with its blackboard
framing, when the diffeomorphism `g` of the sphere takes some point off `K` to the centre of
projection. -/
def IsSeenAs (K : Lasagna.SphereLink)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (X : DrawnLink) : Prop :=
  (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
    ∃ K' : Lasagna.SphereLink, K.IsMappedTo g K' ∧ Lasagna.IsVerticalLink K' X.link

variable {n : ℕ} {L : Fin n → Lasagna.SphereLink} {T : Lasagna.SphereLink}

/-- The map `Φ` identifies `ℝ³ × [0, 1]` with what is left of the ball of the diagram `D` when the
input balls and a neighbourhood of a tree that joins them to the outer sphere are removed.  At
height `1` it is the outer sphere less a point, seen by `g₀`.  At height `0` it is the boundary
connected sum of the input spheres less a point each, from left to right: a convex open set around
the `i`-th link is carried to the `i`-th sphere, as seen by `g i`. -/
def IsTreeChart (D : Lasagna.Diagram L T) (X : Fin n → DrawnLink)
    (g : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (g₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ContDiff ℝ ∞ Φ ∧ Set.InjOn Φ {q | 0 ≤ q.2 ∧ q.2 ≤ 1} ∧
  (∀ q, 0 ≤ q.2 → q.2 ≤ 1 → Function.Bijective (fderiv ℝ Φ q)) ∧
  (∀ x, Φ (x, 1) = g₀.symm (stereoInv x)) ∧
  (∀ q, 0 ≤ q.2 → q.2 < 1 → Φ q ∈ ball 0 1) ∧
  (∀ q, 0 < q.2 → q.2 ≤ 1 → ∀ i, Φ q ∉ (D.ball i).image) ∧
  ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin 3)),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ (U i).Nonempty ∧ (X i).link.carrier ⊆ U i ∧
      ∀ x ∈ U i, Φ (x, 0) = (D.ball i).sphereMap ((g i).symm (stereoInv x))) ∧
    ∀ i j, i < j → ∀ x ∈ U i, ∀ y ∈ U j, x 0 < y 0

/-- The surface of the diagram `D` is the image of the cobordism `S` under `Φ`, with its
orientation. -/
def IsCobordismIn (D : Lasagna.Diagram L T)
    (Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4)) {m m' : ℕ}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}
    (S : LinkCobordism M M') : Prop :=
  D.surface.carrier = Φ '' S.surface ∧
    ∀ q ∈ S.surface, ∀ u v,
      ((⟨Φ q, fderiv ℝ Φ q u⟩, ⟨Φ q, fderiv ℝ Φ q v⟩) :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ D.surface.frames →
        0 < Knot.wedge (S.coframe q) v u

/-- The diagram `D''` is `D` with `D'` on its right: a vertical line separates the two, the segments
of `D''` are theirs and its crossings are those of `D` followed by those of `D'`. -/
def IsJoined (D D' D'' : DrawnDiagram) : Prop :=
  (∃ c : ℝ, (∀ e, (D.tail e).1 < c) ∧ ∀ e, c < (D'.tail e).1) ∧
    D.numCrossings + D'.numCrossings = D''.numCrossings ∧
    ∃ f : Fin D.numEdges ⊕ Fin D'.numEdges ≃ Fin D''.numEdges,
      (∀ x, D''.tail (f x) = Sum.elim D.tail D'.tail x ∧
        D''.head (f x) = Sum.elim D.head D'.head x) ∧
      ∀ x (c : Fin D''.numCrossings), (c : ℕ) = joinedNumber D D' x →
        D''.overEdge c = f (Sum.map D.overEdge D'.overEdge x) ∧
        D''.underEdge c = f (Sum.map D.underEdge D'.underEdge x)

/-- The drawn links `Y 0, …, Y n` set the drawn links `X i` side by side, from left to right: `Y 0`
is empty, and `Y (i + 1)` is `Y i` with `X i` on its right. -/
def IsRow (X : Fin n → DrawnLink) (Y : Fin (n + 1) → DrawnLink) : Prop :=
  (Y 0).numComponents = 0 ∧ ∀ i : Fin n,
    (Y i.succ).link.carrier = (Y i.castSucc).link.carrier ∪ (X i).link.carrier ∧
    IsJoined (Y i.castSucc).diagram (X i).diagram (Y i.succ).diagram ∧
    Set.EqOn (Y i.succ).chart (Y i.castSucc).chart (diagramSupport (Y i.castSucc).diagram) ∧
    Set.EqOn (Y i.succ).chart (X i).chart (diagramSupport (X i).diagram)

variable (N : ℕ) (k : Type) [CommRing k]

/-- The class `z` is that of the empty foam. -/
def IsEmptyClass {D : DrawnDiagram} (z : KhR N k D) : Prop :=
  ∃ (i j : ℤ) (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1))
    (c : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1)))),
    F.numTriangles = 0 ∧ c.1 = foamChain N k r F ∧
    z = KhR.of N k D i j (Submodule.Quotient.mk c)

/-- The class `y n` is the product of the classes `x i` of drawn links side by side: `y 0` is the
class of the empty foam, and `y (i + 1)` is made of the foams of `y i` and of `x i`, side by
side. -/
def IsRowProduct {X : Fin n → DrawnLink} {Y : Fin (n + 1) → DrawnLink}
    (x : ∀ i, KhR N k (X i).diagram) (y : ∀ j, KhR N k (Y j).diagram) : Prop :=
  IsEmptyClass N k (y 0) ∧ ∀ i : Fin n, IsSplitProduct N k (y i.castSucc) (x i) (y i.succ)

variable {N k}

/-- The lasagna algebra `A` is **`gl_N` Khovanov–Rozansky homology**, built from foams.

A framed link of the sphere that is seen as a drawn link `X` of writhe `w` has in bidegree `(h, q)`
the homology of the diagram of `X` in bidegree `(h, q + (N - 1) w)`.  For every lasagna diagram and
every identification of what is left of it outside a tree with `ℝ³ × [0, 1]`, the map of the
diagram is the monoidality map, which puts foams side by side, followed by the map of the
cobordism that the surface is in `ℝ³ × [0, 1]`.

See more: mww-invariants-4-manifolds p.26
See more: mww-invariants-4-manifolds p.24
See more: mww-invariants-4-manifolds p.12
Convention: a property of lasagna algebras: the formula holds for all choices of points, tree and movie, so the well-definedness is in the existence of such an algebra; framed q is that of `KhR.part` less `(N - 1)` times the writhe; monoidality: foams side by side. -/
def IsKhRAlgebra (A : Lasagna.Theory.{0} k N) : Prop :=
  ∃ e : ∀ K g X, IsSeenAs K g X → ∀ p : ℤ × ℤ,
      A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p),
    ∀ (n : ℕ) (L : Fin n → Lasagna.SphereLink) (T : Lasagna.SphereLink) (D : Lasagna.Diagram L T)
      (g : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (g₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (X : Fin n → DrawnLink) (Z : DrawnLink) (hX : ∀ i, IsSeenAs (L i) (g i) (X i))
      (hZ : IsSeenAs T g₀ Z) (Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4))
      (Y : Fin (n + 1) → DrawnLink) (S : LinkCobordism (Y (Fin.last n)).link Z.link)
      (f : KhR N k (Y (Fin.last n)).diagram →ₗ[k] KhR N k Z.diagram),
      IsTreeChart D X g g₀ Φ → IsRow X Y → IsCobordismIn D Φ S →
      IsMovieMap N k (Y (Fin.last n)) Z S f →
      ∀ (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) (y : ∀ j, KhR N k (Y j).diagram),
        IsRowProduct N k (fun i => (e (L i) (g i) (X i) (hX i) (d i) (v i)).1) y →
          (e T g₀ Z hZ _ (A.evaluate D d v)).1 = f (y (Fin.last n))

end FoamCat

end
