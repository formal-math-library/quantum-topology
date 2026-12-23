/-
Diagrams on a slice of a knot.
-/
import Canon.Knot.Morse
import Canon.Jacobi.TangleSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Diagrams on a slice of a knot

For a knot `K` in `ℝ³` and two heights `a < b`, the slice `K^{[a,b]}` is the part of the knot
between these heights: a union of arcs of the knot, each oriented as the knot. The space
`A_ℂ^{K,[a,b]}` is spanned by the Jacobi diagrams whose legs lie on these arcs, modulo the STU
relations and the diagrams with an isolated chord.

The slice is described through the parameters of the knot: it is a set of parameters, and an arc
of the slice is named by the parameter in `[0, 2π)` at which it starts.

## Main definitions

* `Kontsevich.SliceSpace K a b`: the space `A_ℂ^{K,[a,b]}`.

## Auxiliary definitions

* `Kontsevich.SliceSpace.sliceSet K a b`: the parameters of the slice.
* `Kontsevich.SliceSpace.IsStart K a b s`: an arc of the slice starts at the parameter `s`.
* `Kontsevich.SliceSpace.Site K a b`: the arcs of the slice, or the whole knot when the slice is
  all of it; `Kontsevich.SliceSpace.kind K a b` tells the two cases apart.
* `Kontsevich.SliceSpace.HasIsolatedChord D`: a Jacobi diagram on a skeleton has an isolated
  chord; `Kontsevich.SliceSpace.oneTerm κ`: the span of the classes of these diagrams.
* `Kontsevich.SliceSpace.mk`, `Kontsevich.SliceSpace.of`: the class of a combination of diagrams
  and of one diagram.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open Jacobi

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

namespace SliceSpace

/-- The parameters of the slice `K^{[a,b]}` of the knot `K`: the parameters at which the height
of the knot lies in `[a, b]`. -/
def sliceSet (a b : ℝ) : Set ℝ :=
  K.height 0 ⁻¹' Set.Icc a b

/-- An arc of the slice `K^{[a,b]}` starts at the parameter `s`: from `s` on the knot stays in
the slice for a while, and before `s` it is outside the slice at parameters as close to `s` as one
likes. -/
def IsStart (a b s : ℝ) : Prop :=
  (∃ ε > 0, Set.Icc s (s + ε) ⊆ sliceSet K a b) ∧ ∀ ε > 0, ¬ Set.Ioo (s - ε) s ⊆ sliceSet K a b

/-- The components of the slice `K^{[a,b]}` on which the legs of a diagram lie. When the slice is
not the whole knot these are its arcs, each named by the parameter in `[0, 2π)` at which it
starts; a component that is a single point is not an arc. When the slice is the whole knot there
is one component, the knot itself, named by the parameter `0`. -/
def Site (a b : ℝ) : Type :=
  {s : ℝ // (s ∈ Set.Ico 0 (2 * Real.pi) ∧ IsStart K a b s) ∨
    (s = 0 ∧ sliceSet K a b = Set.univ)}

open Classical in
/-- The kind of a component of the slice `K^{[a,b]}`: a circle when the slice is the whole knot,
and an interval otherwise. -/
def kind (a b : ℝ) (_ : Site K a b) : SiteKind :=
  if sliceSet K a b = Set.univ then SiteKind.circle else SiteKind.interval

/-- A Jacobi diagram on a skeleton has an isolated chord: an edge joins two legs `p` and `q` of
one component of the skeleton, and the stretch of this component between `p` and `q` is closed,
that is, every leg joined through the graph to a leg of the stretch lies on the stretch. Two legs
that follow each other and are joined by an edge are the case of an empty stretch. -/
def HasIsolatedChord {S : Type} (D : TangleDiagram S) : Prop :=
  ∃ (s : S) (l₁ u l₂ : List D.L) (p q : D.L), D.legs s = l₁ ++ p :: (u ++ q :: l₂) ∧
    D.graph.pair (Sum.inr p) = Sum.inr q ∧
    ∀ x ∈ u, ∀ y : D.L, D.graph.Linked (Sum.inr x) (Sum.inr y) → y ∈ u

/-- The one-term relations among the Jacobi diagrams on a skeleton, over the complex numbers: the
subspace of the space of diagrams spanned by the classes of the diagrams with an isolated
chord. -/
def oneTerm {S : Type} (κ : S → SiteKind) : Submodule ℂ (TangleSpace ℂ κ) :=
  Submodule.span ℂ
    {x | ∃ D : TangleDiagram S, HasIsolatedChord D ∧ x = TangleSpace.of ℂ κ D}

end SliceSpace

/-- The space `A_ℂ^{K,[a,b]}` of diagrams on the slice `K^{[a,b]}` of a knot `K` in `ℝ³`, the part
of the knot on which the height lies between `a` and `b`: the complex vector space spanned by the
Jacobi diagrams whose skeleton is the slice, with the orientation of the knot, modulo the STU
relations along the arcs of the slice and modulo the diagrams with an isolated chord. The
components of the skeleton are the arcs of the slice; the legs of a diagram on an arc are kept in
their order along the knot. An isolated chord is an edge that joins two legs of one arc while no
other part of the diagram crosses it: every leg joined through the graph to a leg between its two
ends lies between them as well. For a Morse knot and heights `a < b` between the least and the
greatest height of the knot this is the space of the source.

See more: bar-natan-vassiliev-invariants p.24
See more: bar-natan-vassiliev-invariants p.24

Convention: taken for every knot and all heights, the arcs being the maximal intervals of parameters in the slice; a component that is a single point carries no legs; a slice that is the whole knot is a circle; AS and IHX are imposed with STU, from which they follow. -/
def SliceSpace (a b : ℝ) : Type 1 :=
  TangleSpace ℂ (SliceSpace.kind K a b) ⧸ SliceSpace.oneTerm (SliceSpace.kind K a b)
deriving AddCommGroup, Module ℂ

namespace SliceSpace

/-- The class, in the space of the slice `K^{[a,b]}`, of a combination of Jacobi diagrams on the
slice taken modulo the STU relations. -/
def mk (a b : ℝ) : TangleSpace ℂ (kind K a b) →ₗ[ℂ] SliceSpace K a b :=
  Submodule.mkQ _

/-- The class of a Jacobi diagram on the slice `K^{[a,b]}` in the space of the slice. -/
def of (a b : ℝ) (D : TangleDiagram (Site K a b)) : SliceSpace K a b :=
  mk K a b (TangleSpace.of ℂ (kind K a b) D)

end SliceSpace

end Kontsevich

end
