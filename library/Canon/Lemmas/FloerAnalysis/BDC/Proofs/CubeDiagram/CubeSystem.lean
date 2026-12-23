import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PartialResolution
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareData
import Canon.Manifold3.BranchedCover

/-!
# A system that carries the double covers of all resolutions

At each crossing of a diagram a kept square of one system of circles has a crosscut between its
two alpha sides. A crossing smoothed one way or the other changes the alpha circle through the
square into the crosscut and one of the two arcs into which the ends of the crosscut divide the
circle, and the systems so changed are Heegaard diagrams of the double covers of the smoothed
diagrams.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.2.

## Main definitions

* `FloerAnalysis.BDC.CutSquares`: kept squares with crosscuts;
* `FloerAnalysis.BDC.CutSquares.resolved`: the alpha circles of a resolution;
* `FloerAnalysis.BDC.CubeSystem`: the system of a diagram.
-/

noncomputable section

open Set Function Metric Manifold3 Diagram
open scoped Manifold

namespace FloerAnalysis.BDC

open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] CurveFrame.toSquareMap

/-- Kept squares on different alpha circles of a diagram with one basepoint, each an embedded closed
disc with a crosscut from one of its alpha sides to the other. The corner fixes which of the two
arcs of a circle is which. -/
structure CutSquares (H : PointedHeegaardDiagram) (X : Type) extends KeptSquares H X where
  numBasepoints_eq : H.numBasepoints = 1
  parity_corner : ∀ c, frame.toSquareMap.parity (corner c) = true
  /-- The alpha circle through a square. -/
  circle : X → Fin (H.genus + H.numBasepoints - 1)
  circle_injective : Injective circle
  corner_mem_circle : ∀ c, ((corner c).1 : H.surface) ∈ H.curves.alpha (circle c)
  /-- The closed square. -/
  disc : X → closedBall (0 : ℂ) 1 → H.surface
  disc_isEmbedding : ∀ c, Topology.IsEmbedding (disc c)
  disc_open : ∀ c, disc c '' {z | ‖(z : ℂ)‖ < 1} =
    (ownSystem H H.curves).regionSet (dartRegion frame.isTransverse (corner c))
  /-- The crosscut. -/
  cut : X → ℝ → H.surface
  cut_continuousOn : ∀ c, ContinuousOn (cut c) (Icc 0 1)
  cut_injOn : ∀ c, InjOn (cut c) (Icc 0 1)
  cut_zero : ∀ c, cut c 0 ∈ frame.edgeArc true (corner c) \ (ownSystem H H.curves).crossings
  cut_one : ∀ c, cut c 1 ∈
    frame.edgeArc true (frame.edgeStep false (corner c)) \ (ownSystem H H.curves).crossings
  cut_inner : ∀ c, ∀ t ∈ Ioo (0 : ℝ) 1,
    cut c t ∈ (ownSystem H H.curves).regionSet (dartRegion frame.isTransverse (corner c))

namespace CutSquares

variable {H : PointedHeegaardDiagram} {X : Type} (K : CutSquares H X)

/-- The part of the circle through a square that stays, when a crosscut with the ends of `γ` is
added: the one through the first corner for `b = false`, through the corner across the first
rung for `b = true`. -/
def keptArc (γ : ℝ → H.surface) (c : X) (b : Bool) : Set H.surface :=
  connectedComponentIn (H.curves.alpha (K.circle c) \ {γ 0, γ 1})
    (bif b then ((K.frame.edgeStep false (K.corner c)).1 : H.surface) else (K.corner c).1)

/-- The alpha circle with the given index after the crossings in `S` have been smoothed as `s`
prescribes, by the crosscuts `γ`. -/
def resolved (γ : X → ℝ → H.surface) (S : Finset X) (s : X → Bool)
    (i : Fin (H.genus + H.numBasepoints - 1)) : Set H.surface :=
  {p | ((∀ c ∈ S, K.circle c ≠ i) ∧ p ∈ H.curves.alpha i) ∨
    ∃ c ∈ S, K.circle c = i ∧ (p ∈ γ c '' Icc 0 1 ∨ p ∈ K.keptArc (γ c) c (s c))}

theorem resolved_of_forall_ne {γ : X → ℝ → H.surface} {S : Finset X} {s : X → Bool}
    {i : Fin (H.genus + H.numBasepoints - 1)} (h : ∀ c ∈ S, K.circle c ≠ i) :
    K.resolved γ S s i = H.curves.alpha i := by
  refine Subset.antisymm ?_ fun p hp => Or.inl ⟨h, hp⟩
  rintro p (⟨-, hp⟩ | ⟨c, hc, he, -⟩)
  exacts [hp, absurd he (h c hc)]

theorem resolved_circle {γ : X → ℝ → H.surface} {S : Finset X} {s : X → Bool} {c : X}
    (hc : c ∈ S) :
    K.resolved γ S s (K.circle c) = γ c '' Icc 0 1 ∪ K.keptArc (γ c) c (s c) := by
  refine Subset.antisymm ?_ fun p hp => Or.inr ⟨c, hc, rfl, hp⟩
  rintro p (⟨h, -⟩ | ⟨d, -, he, hp⟩)
  · exact absurd rfl (h c hc)
  · exact K.circle_injective he ▸ hp

/-- The circles so changed, carried by `ι`, and the beta sets `β` form a Heegaard diagram. As `H` has
one basepoint, its genus is that of `H`. -/
def IsDiagram {Y : Type} [TopologicalSpace Y] [T2Space Y] (γ : X → ℝ → H.surface)
    (β : Fin (H.genus + H.numBasepoints - 1) → Set H.surface) (S : Finset X) (s : X → Bool)
    (ι : H.surface → Y) (H₁ H₂ : Set Y) : Prop :=
  Topology.IsEmbedding ι ∧ range ι = H₁ ∩ H₂ ∧
    ∃ a b : Fin (H.genus + H.numBasepoints - 1) → Circle → Y,
      IsHeegaardDiagram (H.genus + H.numBasepoints - 1) H₁ H₂ a b ∧
        (∀ i, range (a i) = ι '' K.resolved γ S s i) ∧ ∀ i, range (b i) = ι '' β i

end CutSquares

/-- A system of circles with a crosscut of a kept square at every crossing of `E` whose changes
by the crosscuts are Heegaard diagrams of the double covers of the resolutions of `E`. -/
structure CubeSystem (E : PD) where
  /-- The diagram. -/
  diagram : PointedHeegaardDiagram
  /-- Its squares. -/
  squares : CutSquares diagram E.Crossing
  /-- Every resolution is some Heegaard diagram. -/
  isDiagram : ∀ (S : Finset E.Crossing) (s : E.State),
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (ι : diagram.surface → Y)
      (H₁ H₂ : Set Y), squares.IsDiagram squares.cut diagram.curves.beta S s ι H₁ H₂
  /-- Every resolution is a diagram of the double cover of every link that it presents. -/
  cover : ∀ (S : Finset E.Crossing) (s : E.State) (R : PD),
    E.IsResolution (fun c => if c ∈ S then some (s c) else none) R →
    ∀ (o' : R.Orientation) {n : ℕ}
      (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      R.IsDiagramOfSphere o' Lk →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ι : diagram.surface → Y)
      (H₁ H₂ : Set Y),
      IsDoubleBranchedCover π Lk.carrier ∧
        squares.IsDiagram squares.cut diagram.curves.beta S s ι H₁ H₂

end FloerAnalysis.BDC

end
