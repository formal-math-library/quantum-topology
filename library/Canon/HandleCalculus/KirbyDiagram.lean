/-
Kirby diagrams of 4-dimensional handlebodies and of closed 4-manifolds.
-/
import Canon.Kirby.Dotted
import Canon.Manifold.OrientedManifold
import Canon.Trisection.Diagram

/-!
# Kirby diagrams

A Kirby diagram is a framed link in the 3-sphere some of whose components carry a dot and form
an unlink.  A dotted circle stands for a 1-handle and a framed circle for a 2-handle.  The
dotted circles of `Kirby.IsDottedPresentation` are round circles in a standard position; a
diagram here has its dotted circles anywhere and presents what an isotopic diagram in standard
position presents.

## Main definitions

* `HandleCalculus.KirbyDiagram`: framed links whose dotted components are a `0`-framed unlink.
* `HandleCalculus.KirbyDiagram.IsIsotopic`: isotopy of diagrams.
* `HandleCalculus.KirbyDiagram.Presents`: the oriented 4-manifold presented by a diagram.
* `HandleCalculus.KirbyDiagram.IsClosed`: the handlebody of the diagram can be capped off, its
  boundary being a connected sum of copies of `S¹ × S²`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace HandleCalculus

variable {n : ℕ}

/-- The map `Δ` is a spanning disc of the component `i` of the link `L`: it is smooth, it embeds
the closed unit disc of `ℂ`, and `Δ (exp (t * I))` is the point `L i t`. -/
def IsSpanningDisc (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n)
    (Δ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ Δ ∧ Set.InjOn Δ (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Δ z)) ∧
    ∀ t : ℝ, Δ (Complex.exp (t * Complex.I)) = L i t

/-- The maps `Δ i`, `i ∈ s`, are spanning discs of the components of `L` in `s` without common
points.  Other components of `L` may cross them. -/
def IsSpanningDiscFamily (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (s : Set (Fin n)) (Δ : Fin n → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  (∀ i ∈ s, IsSpanningDisc L i (Δ i)) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Δ i '' closedBall 0 1) (Δ j '' closedBall 0 1)

/-- A **Kirby diagram**: a framed link in the 3-sphere with a set of dotted components.  The
dotted components have framing `0` and are an unlink: they bound disjoint embedded discs, which
the other components may cross.  A dotted circle stands for a 1-handle and every other
component, with its framing, for a 2-handle.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Bobtcheva–Messia, HKR-type invariants of 4-thickenings of 2-dimensional CW
complexes, arXiv:math/0206307, §5.1)
Convention: a link in the sphere stands for its diagrams; a dotted circle is recorded with framing `0`; there may be no component and no dot. -/
structure KirbyDiagram where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The framed link. -/
  link : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) numComponents
  /-- The components with a dot. -/
  dotted : Set (Fin numComponents)
  /-- A dotted component has framing `0`. -/
  framing_dotted : ∀ i ∈ dotted, link.framing i = 0
  /-- The dotted components are an unlink. -/
  exists_discs : ∃ Δ, IsSpanningDiscFamily link.toLink dotted Δ

namespace KirbyDiagram

/-- The diagrams `D` and `D'` are **isotopic**: after renumbering and reversing components the
links are isotopic, by an isotopy that matches the framings and the dots.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Bobtcheva–Messia, HKR-type invariants of 4-thickenings of 2-dimensional CW
complexes, arXiv:math/0206307, §5.2, moves (a) and (f))
Convention: components are neither ordered nor oriented; isotopy is smooth isotopy of links in the sphere, which keeps framings. -/
def IsIsotopic (D D' : KirbyDiagram) : Prop :=
  ∃ (e : Fin D'.numComponents ≃ Fin D.numComponents) (ε : Fin D'.numComponents → Bool),
    ((D.link.toLink.sublink e.toEmbedding).reorient ε).IsotopicB D'.link.toLink ∧
      (∀ j, D'.link.framing j = D.link.framing (e j)) ∧
      ∀ j, j ∈ D'.dotted ↔ e j ∈ D.dotted

/-- The diagram `D` **presents** the oriented 4-manifold `(W, o)`: some isotopic diagram has its
dotted circles in standard position and presents it in the sense of
`Kirby.IsDottedPresentation`.  So `W` is the 4-ball with the 1- and 2-handles of the diagram,
or it is closed and is this handlebody capped with a boundary connected sum of copies of
`S¹ × B³`.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Casali–Cristofori, Kirby diagrams, trisections and gems of PL 4-manifolds:
relationships, results and open problems, arXiv:2502.01757, §2.1)
Convention: a relation, for `W` over any model: with boundary the handlebody, without boundary a capping of it; the orientation extends that of the ball; at the corner tori only continuity is asked, so the rounded boundary is fixed up to homeomorphism. -/
def Presents (D : KirbyDiagram) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (W : Type*) [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] (o : Manifold.Orientation I W) : Prop :=
  ∃ D' : KirbyDiagram, D.IsIsotopic D' ∧ Kirby.IsDottedPresentation D'.link D'.dotted W o

/-- The diagram `D` is **closed**: it presents a handlebody whose boundary is a connected sum of
finitely many copies of `S¹ × S²`, the 3-sphere for none.  The sum of `k` copies is given as the
frontier of the standard boundary connected sum `Trisection.model k` of `k` copies of `S¹ × B³`.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Casali–Cristofori, Kirby diagrams, trisections and gems of PL 4-manifolds:
relationships, results and open problems, arXiv:2502.01757, §2.1)
Convention: the boundary is compared by homeomorphism, which in dimension three is the same as diffeomorphism (Moise); that it can then be capped is a theorem. -/
def IsClosed (D : KirbyDiagram) : Prop :=
  ∃ W : Manifold.OrientedManifold.{0} (𝓡∂ 4), D.Presents W.carrier W.orientation ∧
    ∃ k : ℕ, Nonempty (↥((𝓡∂ 4).boundary W.carrier) ≃ₜ ↥(frontier (Trisection.model k)))

end KirbyDiagram

end HandleCalculus

end
