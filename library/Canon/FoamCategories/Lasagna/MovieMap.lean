/-
The maps that movies of link cobordisms induce on Khovanov–Rozansky homology.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Knot.CobordismStack
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Maps of movies

A link cobordism is presented by a movie: it is cut, up to isotopy relative to its ends, into
planar isotopies, Reidemeister moves over discs and flat Morse pieces over discs, between drawn
links.  The map of the movie is the composite of the maps of these pieces.

## Main definitions

* `FoamCat.IsPlanarEvent`, `FoamCat.IsMoveEvent`, `FoamCat.IsFlatEvent`: the pieces and their maps.
* `FoamCat.IsMovieMap`: the maps of the movies presenting a cobordism.
-/

open GlFoam Knot AlgebraicTopology
open scoped Manifold ContDiff

namespace FoamCat

variable (N : ℕ) (k : Type) [CommRing k]

/-- The cobordism is traced by the smooth family of links `Φ`. -/
def IsTracedBy (X Y : DrawnLink) (E : LinkCobordism X.link Y.link)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents) :
    Prop :=
  (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (Φ t).carrier

/-- The part of a drawn diagram that an isotopy between diagrams has to follow exactly: the segments
in no crossing and the ends of all segments.  Inside a crossing only the ladders of the resolutions
are followed, which need not sit on the two strands in the same way in quadrilaterals of different
shapes. -/
def markedSupport (D : DrawnDiagram) : Set (ℝ × ℝ) :=
  Set.range D.tail ∪ plainSupport D

/-- An isotopy of the plane, possibly renumbering the crossings: the cobordism is traced by links
drawn by one diagram under homeomorphisms `H t` that start at the placement of `X` and end, on the
plain segments and the corners of the crossings, at that of `Y` after an isotopy `ψ` between the
diagrams, whose map is the map of the event. -/
def IsPlanarEvent (X Y : DrawnLink) (E : LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) : Prop :=
  ∃ (ψ : PlaneIsotopy) (σ : Fin X.diagram.numCrossings ≃ Fin Y.diagram.numCrossings)
    (F : GradedChainMap N X.diagram Y.diagram 0)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents)
    (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
    IsIsotopyMap ψ σ F ∧ f = F.homologyMap k ∧ IsTracedBy X Y E Φ ∧
    Continuous (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (H t)) ∧
    Set.EqOn (H 0) X.chart (diagramSupport X.diagram) ∧
    Set.EqOn (H 1) (fun x => Y.chart (ψ.toFun 1 x)) (markedSupport X.diagram)

/-- A Reidemeister move over a disc: the placements agree outside it, the cobordism is traced by
links that do not change outside the cylinder over it and have a regular projection at all times
but one, and the map is that of the move. -/
def IsMoveEvent (X Y : DrawnLink) (E : LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) : Prop :=
  ∃ (U : Set (ℝ × ℝ)) (F : GradedChainMap N X.diagram Y.diagram 0)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents)
    (t₀ : ℝ),
    IsReidemeisterMap U F ∧ f = F.homologyMap k ∧ IsTracedBy X Y E Φ ∧
    Set.EqOn X.chart Y.chart (interior U)ᶜ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ t₀ → ∃ P : Diagram.PlaneDiagram X.numComponents,
      P.IsProjectionOf (Φ t)

/-- A flat piece over a disc without crossings: the placements agree outside it, the cobordism
does not change outside the cylinder over it and inside lies at one height, where at every time
its projection is the level of a piece of foam moved by homeomorphisms `H t`.  The map is that of
this piece with the sign `(-1) ^ e`, where `2 e` is the Euler characteristic of the cobordism with
the components of its start less those of its end: births and merging saddles have the sign `1`,
deaths and splitting saddles the sign `-1`. -/
def IsFlatEvent (X Y : DrawnLink) (E : LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) : Prop :=
  ∃ (U : Set (ℝ × ℝ)) (T : LocalTerm N) (d : ℤ) (F : GradedChainMap N X.diagram Y.diagram d)
    (z₀ : ℝ) (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
    IsFlatMap U T F ∧
    f = ((eulerCharacteristic E.surface + X.numComponents - Y.numComponents) / 2).negOnePow •
      F.homologyMap k ∧
    Set.EqOn X.chart Y.chart (interior U)ᶜ ∧
    Continuous (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.EqOn (H t) X.chart (interior U)ᶜ) ∧
    Set.EqOn (H 0) X.chart (diagramSupport X.diagram) ∧
    Set.EqOn (H 1) Y.chart (diagramSupport Y.diagram) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support)

/-- The values of Khovanov–Rozansky homology on link cobordisms between drawn links: the maps
that the movies presenting the cobordism `S` induce on `KhR`, that is the maps on homology of the
chain maps of their pieces.  The map of a single event when `S` is isotopic, relative to the
boundary, to its cobordism, and composites when `S` is isotopic to a stack.  An event is a planar
isotopy, a Reidemeister move in a disc or a flat piece such as a birth, a death or a saddle.
Third moves are braid-like, the cyclic ones being composites of these and second moves.

For `2 ≤ N` each cobordism has exactly one such map
(`FloerLinks.TwoColours.hasOneMovieMap`), whichever movie and whichever maps of its moves are
taken.

See more: mww-invariants-4-manifolds p.12
See more: mww-invariants-4-manifolds p.11
See more: robert-wagner-closed-formula-evaluation p.42
Convention: deaths and splitting saddles carry the sign -1, so that a sphere with N-1 dots is 1 as in the source; in Robert–Wagner's elementary maps (p.42) it is -1. A relation, with one map for each presenting movie; that it is single-valued is functoriality (proved, N ≥ 2), not built in; Morse pieces are flat. -/
inductive IsMovieMap : (X Y : DrawnLink) → LinkCobordism X.link Y.link →
    (KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) → Prop
  | event {X Y : DrawnLink} {E S : LinkCobordism X.link Y.link}
      {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} :
      IsPlanarEvent N k X Y E f ∨ IsMoveEvent N k X Y E f ∨ IsFlatEvent N k X Y E f →
      S.IsotopicB E → IsMovieMap X Y S f
  | comp {X Y Z : DrawnLink} {S₁ : LinkCobordism X.link Y.link}
      {S₂ : LinkCobordism Y.link Z.link} {S : LinkCobordism X.link Z.link}
      {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
      {g : KhR N k Y.diagram →ₗ[k] KhR N k Z.diagram} :
      IsMovieMap X Y S₁ f → IsMovieMap Y Z S₂ g → S.IsotopicB (S₁.stack S₂) →
      IsMovieMap X Z S (g.comp f)

end FoamCat
