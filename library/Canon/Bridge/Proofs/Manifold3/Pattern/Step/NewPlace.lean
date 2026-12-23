/-
Places and links of the new faces of a cut region over a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Placing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedDrawing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionOfSurface

/-!
# Where the new faces are

A face of the fine pattern is at its pushed point and a line is the lifted new side; both sides of
the surface look alike.  Two faces of the pattern are linked along their pushed edge, and a label
with a face on the rim along a straight rung in the chart of the band: from the last marked corner
below the face if the face lies in a run of that label, from the next corner otherwise.

## Main definitions

* `Manifold3.Pattern.Cut.Triangulation.Pushed.placeAt`,
  `Manifold3.Pattern.Cut.Triangulation.Pushed.linkAt`: places and links on one side.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.rung`: the rung from a label to a position.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.newPlace`,
  `Manifold3.Pattern.Cut.Triangulation.Pushed.newLink`: those of the cut region.

This file contains auxiliary definitions only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp)

/-- The corners back to the last one in a place or on a new side. -/
def back (x : P.Corner) : ℕ :=
  sInf {k : ℕ | P.base.bandChart P.collar x (-(k : ℝ), 0) ∈
    (⋃ u, st.place u) ∪ p ⁻¹' c.newSides}

variable [T2Space W] (label : G × Pos → F ⊕ NewSideLine c p)

/-- The coarse position at or before a position of the fine pattern. -/
abbrev coarse (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) : G × Pos := x.1.1.1

/-- The time of the pushed point of a position of the fine pattern, read in the square of the
coarse one. -/
def height (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) : ℝ :=
  Function.invFunOn (fun r => P.base.bandChart P.collar (P.foot (coarse x)) (r, 1))
    (Icc (P.time (coarse x)) (P.stop (coarse x)))
    (P.drawing.point ((liftedRegion τ S hb).faceBoundary x))

open scoped Classical in
/-- The lower end of the rung from a label. -/
def lowEnd (t : F ⊕ NewSideLine c p) (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) : ℝ :=
  if label (coarse x) = t then -(P.back (P.foot (coarse x)) : ℝ) else 1

/-- The rung from a label to a position. -/
def rung (t : F ⊕ NewSideLine c p) (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) : Set W :=
  P.base.bandChart P.collar (P.foot (coarse x)) ''
    ((fun s : ℝ => ((1 - s) * P.lowEnd label t x + s * P.height x, s)) '' Icc 0 1)

/-- The place of a face of one side. -/
def placeAt : NewSideLine c p ⊕ (liftedRegion τ S hb).Face → Set W :=
  Sum.elim (fun l => l.1) fun q => {P.drawing.point q}

/-- The link of two labels or faces of one side; faces apart are not linked, as only cells move with
the group. -/
def linkAt : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face →
    (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face → Set W
  | .inl _, .inl _ => ∅
  | .inr q, .inr q' =>
    ⋃ _ : (liftedRegion τ S hb).fineRegion.graph.Adj q q', P.drawing.cell {q, q'}
  | .inl t, .inr q => ⋃ x ∈ {x | (liftedRegion τ S hb).faceBoundary x = q}, P.rung label t x
  | .inr q, .inl t => ⋃ x ∈ {x | (liftedRegion τ S hb).faceBoundary x = q}, P.rung label t x

variable [Fintype Pos]
  (hrim : {x : τ.K.stdRealization |
      ∃ y, (x : τ.Vertex → ℝ) ∈ AbstractSimplicialComplex.closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

/-- The place of a new face of the cut region. -/
def newPlace :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    (τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal).New →
      Set W :=
  fun n => P.placeAt n.1

/-- The link of two child faces of the cut region one of which is new. -/
def newLink :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    (st.skeleton c hp w₀ hX).Kept ⊕
        (τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
          hideal).New →
      (st.skeleton c hp w₀ hX).Kept ⊕
        (τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
          hideal).New →
      Set W :=
  letI := vertexAction c.C hp w₀ st.deck
  letI := lineAction c st.deck
  let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
  fun a d => P.linkAt R.label (R.base a) (R.base d)

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
