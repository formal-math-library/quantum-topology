import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Framed
import Canon.Geometry.Manifold.GenericMap.Chambering

/-!
# Twist graphics and special edges

A framing of a surface over the plane is described by more than the graphic of critical values: the
framing given by the map to the plane is opposite to the chosen one along a curve, whose image is
the twist graphic. At a Morse point one arc of the twist graphic and one edge of the chambering
graph, the special edge, end.

## Main definitions

* `ComplementaryLemmas.TwistGraphic`: the twist graphic drawn beside the graphic of critical values.
* `ComplementaryLemmas.IsSpecialStem`: the first piece of a special edge.
* `GenericMap.PlanarDiagram.IsTwistAdapted`: a planar diagram of the square in general position to a
  twist graphic and with a special edge at each Morse point.
* `GenericMap.PlanarDiagram.IsFoldedAt`: the two sheets that are folded together along a fold arc.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

open GenericMap

/-- A twist graphic `Υ` beside a graphic of critical values `Ψ` in a region `X` of the plane: the
image of the curve on a framed surface along which the framing is opposite to the one given by the
map to the plane. It consists of finitely many smooth arcs on which the height is a coordinate and
of two finite sets of points: the twist births and deaths (`turn`), where two arcs meet in a
highest or a lowest point, and the crossing points, where two arcs meet on a fold arc of `Ψ` and
touch it to first order from its folded side. Arcs may cross fold arcs and each other, but not at
their ends, and at most one arc passes through a point of `Ψ`, at most two through another point.
At each Morse point of `Ψ` exactly one arc ends, on the side of the height on which the two fold
arcs lie.

See more: pstragowski-dualizable-objects-bicategories p.74, pstragowski-dualizable-objects-bicategories p.75
Convention: the twist graphic is the extended one, whose arcs are drawn up to the Morse points. Figure 23 is read as: one arc at each Morse point, on the side of the two fold arcs. Figure 25 is read as contact of exactly first order. The definition on p.74 is the case in which `X` is the whole plane. -/
structure TwistGraphic {X : Set (Fin 2 → ℝ)} (Ψ : Graphic2D X) where
  /-- The arcs. -/
  Arc : Type
  /-- There are finitely many arcs. -/
  [finite_arc : Finite Arc]
  /-- The points of an arc, without its ends in the interior of the region. -/
  arc : Arc → Set (Fin 2 → ℝ)
  /-- The twist births and deaths. -/
  turn : Finset (Fin 2 → ℝ)
  /-- The crossing points. -/
  crossing : Finset (Fin 2 → ℝ)
  arc_subset : ∀ a, arc a ⊆ X
  point_subset : (↑turn ∪ ↑crossing : Set (Fin 2 → ℝ)) ⊆ interior X
  isConnected : ∀ a, _root_.IsConnected (arc a)
  /-- The height is a coordinate on every arc. -/
  isLocalGraph : ∀ a, ∀ p ∈ arc a, ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (p 1) ∧
    ∃ U ∈ 𝓝 p, arc a ∩ U = {q | q 0 = g (q 1)} ∩ U ∩ X
  /-- Where an arc does not reach the frontier of the region, it ends at a birth, a death, a
  crossing point or a Morse point. -/
  closure_subset : ∀ a, closure (arc a) ∩ X ⊆ arc a ∪ ↑turn ∪ ↑crossing ∪ ↑Ψ.morse
  disjoint_point : ∀ a, Disjoint (arc a) (↑turn ∪ ↑crossing ∪ ↑Ψ.morse ∪ ↑Ψ.cusp)
  disjoint_foldCrossing : ∀ a c c', c ≠ c' → Disjoint (arc a) (Ψ.curve c ∩ Ψ.curve c')
  /-- Fold-twist interchanges are transversal. -/
  transverse_fold : ∀ a c, ∀ p ∈ arc a ∩ Ψ.curve c, p ∈ interior X ∧
    tangentConeAt ℝ (arc a) p ≠ tangentConeAt ℝ (Ψ.curve c) p
  /-- Twist-twist interchanges are transversal and lie off the graphic of critical values. -/
  transverse_arc : ∀ a b, a ≠ b → ∀ p ∈ arc a ∩ arc b, p ∈ interior X ∧ p ∉ Ψ.locus ∧
    tangentConeAt ℝ (arc a) p ≠ tangentConeAt ℝ (arc b) p
  no_triple : ∀ (a : Fin 3 ↪ Arc) (p : Fin 2 → ℝ), ¬ ∀ i, p ∈ arc (a i)
  /-- Near a twist birth or death the twist graphic is a smooth curve on which the height has a
  nondegenerate maximum or minimum. -/
  turn_model : ∀ p ∈ turn, p ∉ Ψ.locus ∧ ∃ h : ℝ → ℝ, ContDiffAt ℝ ∞ h (p 0) ∧
    deriv h (p 0) = 0 ∧ deriv (deriv h) (p 0) ≠ 0 ∧
    ∃ U ∈ 𝓝 p, ((⋃ a, arc a) ∪ ↑turn ∪ ↑crossing) ∩ U = {q | q 1 = h (q 0)} ∩ U
  /-- Near a crossing point the twist graphic is a smooth curve that touches a fold arc from the
  side on which the fold arc has two sheets more. -/
  crossing_model : ∀ p ∈ crossing, ∃ c, p ∈ Ψ.smoothFold c ∧ ∃ f g : ℝ → ℝ,
    ContDiffAt ℝ ∞ f (p 1) ∧ ContDiffAt ℝ ∞ g (p 1) ∧ deriv g (p 1) = deriv f (p 1) ∧
    0 < ((Ψ.foldIndex c : ℤ) : ℝ) * (deriv (deriv g) (p 1) - deriv (deriv f) (p 1)) ∧
    ∃ U ∈ 𝓝 p, Ψ.curve c ∩ U = {q | q 0 = f (q 1)} ∩ U ∧
      ((⋃ a, arc a) ∪ ↑turn ∪ ↑crossing) ∩ U = {q | q 0 = g (q 1)} ∩ U
  /-- Exactly one arc ends at each Morse point. -/
  existsUnique_morse : ∀ p ∈ Ψ.morse, ∃! a, p ∈ closure (arc a)
  /-- That arc leaves the Morse point on the side of the height on which the fold arcs leave it. -/
  morse_side : ∀ (p : Ψ.morse) (a : Arc), p.1 ∈ closure (arc a) → ∀ᶠ q in 𝓝[arc a] p.1,
    0 < (((Ψ.morseIndex p).1 : ℤ) : ℝ) * (q 1 - p.1 1)

instance {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Υ : TwistGraphic Ψ) : Finite Υ.Arc :=
  Υ.finite_arc

/-- The twist graphic as a set of points: its arcs, births, deaths and crossing points. -/
def TwistGraphic.locus {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Υ : TwistGraphic Ψ) :
    Set (Fin 2 → ℝ) :=
  (⋃ a, Υ.arc a) ∪ ↑Υ.turn ∪ ↑Υ.crossing

/-- `A` is the first piece of a special edge at the Morse point `p`, that is, of an edge of the
chambering graph with one end at `p`. It leaves `p` on the side of the height on which the fold arcs
leave it, the height is a coordinate on it, and it meets the graphic only in `p`. It ends at a
vertex of `Γ`, and the rest of the edge, which belongs to `Γ`, continues it smoothly. -/
def IsSpecialStem {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Γ : ChamberingGraph Ψ) (p : Ψ.morse)
    (A : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (g : ℝ → ℝ) (b : ℝ), 0 < (((Ψ.morseIndex p).1 : ℤ) : ℝ) * (b - p.1 1) ∧
    ContinuousOn g (uIcc (p.1 1) b) ∧ A = (fun t => ![g t, t]) '' uIcc (p.1 1) b ∧
    A ⊆ interior X ∧ A ∩ Ψ.locus = {p.1} ∧ A ∩ Γ.skeleton 1 = {![g b, b]} ∧
    ![g b, b] ∈ Γ.skeleton 0 ∧ ∀ q ∈ A, q ≠ p.1 → ∃ h : ℝ → ℝ, ContDiffAt ℝ ∞ h (q 1) ∧
      ∃ U ∈ 𝓝 q, (Γ.skeleton 1 ∪ A) ∩ U = {y | y 0 = h (y 1)} ∩ U

end ComplementaryLemmas

namespace GenericMap

/-- The chambering graph `Γ` together with the first pieces `stem p` of the special edges. -/
def ChamberingGraph.wall {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Γ : ChamberingGraph Ψ)
    (stem : Ψ.morse → Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  Γ.skeleton 1 ∪ ⋃ p, stem p

namespace PlanarDiagram

/-- The twist graphic `Υ` and the special edges with first pieces `stem p` fit the planar diagram
`D` of the square. The graphic, the chambering graph and `Υ` do not meet the left and the right side
of the square, and the chambering graph with its special edges meets `Υ` only where an edge crosses
an arc transversally. -/
def IsTwistAdapted (D : PlanarDiagram (Icc 0 1)) (Υ : ComplementaryLemmas.TwistGraphic D.graphic)
    (stem : D.graphic.morse → Set (Fin 2 → ℝ)) : Prop :=
  D.IsBoundaryAdapted ∧ Disjoint Υ.locus {y | y 0 = 0 ∨ y 0 = 1} ∧
  Disjoint Υ.locus (D.chambering.skeleton 0) ∧
  Disjoint (↑Υ.turn ∪ ↑Υ.crossing) (D.chambering.skeleton 1) ∧
  (∀ a, ∀ p ∈ Υ.arc a ∩ D.chambering.skeleton 1,
    tangentConeAt ℝ (Υ.arc a) p ≠ tangentConeAt ℝ (D.chambering.skeleton 1) p) ∧
  (∀ p, ComplementaryLemmas.IsSpecialStem D.chambering p (stem p) ∧ Disjoint (stem p) Υ.locus) ∧
  Pairwise fun p q => Disjoint (stem p) (stem q)

variable {X : Set (Fin 2 → ℝ)} (D : PlanarDiagram X)

/-- The points of the region `r` of the chart `i`, a component of the chart without the graphic. -/
def regionSet (i : D.ι) (r : ConnectedComponents ↥(D.cover i \ D.graphic.locus)) :
    Set (Fin 2 → ℝ) :=
  {y | ∃ h : y ∈ D.cover i \ D.graphic.locus, ConnectedComponents.mk ⟨y, h⟩ = r}

/-- The sheets over the region `r` of the chart `i`. -/
abbrev RegionSheets (i : D.ι) (r : ConnectedComponents ↥(D.cover i \ D.graphic.locus)) : Type :=
  (D.sheetData.loc i).Sheets (D.sheetData.region i r)

/-- The sheet `t` over the region `r` is one of the two sheets that are folded together along the
fold arc through `q`: it continues no sheet on the other side of that arc. -/
def IsFoldedAt (i : D.ι) (r : ConnectedComponents ↥(D.cover i \ D.graphic.locus))
    (t : D.RegionSheets i r) (q : Fin 2 → ℝ) : Prop :=
  ∃ c, ∃ hq : q ∈ D.cover i ∩ D.graphic.smoothFold c, ∃ r₀,
    ∃ e : D.RegionSheets i r₀ → D.RegionSheets i r,
      (D.sheetData.loc i).IsInclAt (D.sheetData.arcs.wall i c (.mk ⟨q, hq⟩)) e ∧ t ∉ range e

/-- The sheet `t` over the region `r` is one of the two sheets that are folded together along the
fold arcs that leave the Morse point `p`. -/
def IsFoldedNear (i : D.ι) (r : ConnectedComponents ↥(D.cover i \ D.graphic.locus))
    (t : D.RegionSheets i r) (p : Fin 2 → ℝ) : Prop :=
  ∀ᶠ q in 𝓝[D.graphic.locus \ {p}] p, D.IsFoldedAt i r t q

end PlanarDiagram

end GenericMap
