/-
The fine pattern of a cut surface drawn above a band along the rim.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.FineDrawing
import Canon.Lemmas.Combinatorics.FinePattern.Band.Push

/-!
# The pushed pattern

The surface carries a second drawn complex with a band along the rim, and the triangulation of the
cut is placed in it so that its rim positions follow each other along the squares of the band,
the places of the stage at their corners, and the traces of the cut manifold are straight: above
the band on its trace edges, in the band on segments from the corners below.  The fine pattern
pushed along the band is the drawing of the new faces.

## Main definitions and results

* `Manifold3.Pattern.Cut.Triangulation.Pushed`: such a band.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.drawing`: the pushed fine pattern.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.locallyFiniteCells_drawing`: it is locally finite.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation

/-- A band along the rim of a lifted surface, above which a triangulation is placed. -/
structure Pushed (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e)
    {Pos : Type} {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
    (hb : IsBoundary (smallFaces τ.K) b next) (hp : Canon.IsUniversalCover p) where
  /-- The vertices of the surface with the band. -/
  Base : Type
  /-- Their equality is decidable. -/
  decEq : DecidableEq Base
  /-- Their graph. -/
  graph : SimpleGraph Base
  /-- The corners of the band. -/
  Corner : Type
  /-- The vertex at a corner. -/
  cornerVertex : Corner → Base
  /-- The successor along the rim. -/
  succ : Equiv.Perm Corner
  /-- The collar. -/
  collar : Collar graph cornerVertex succ
  /-- The surface drawn. -/
  base : Drawing (cliques graph) W
  /-- It is drawn locally finitely. -/
  locallyFinite : base.LocallyFiniteCells
  /-- It fills the lifted surface. -/
  support_base : base.support = p ⁻¹' c.C.surface
  /-- The square of a position. -/
  foot : G × Pos → Corner
  /-- The time of a position in its square. -/
  time : G × Pos → ℝ
  /-- The time of the next position, read in the same square. -/
  stop : G × Pos → ℝ
  /-- Times are in a square. -/
  time_mem : ∀ y, time y ∈ Ico (0 : ℝ) 1
  /-- Each corner has a position. -/
  exists_seat : ∀ x, ∃ y, foot y = x ∧ time y = 0
  /-- The position at a time. -/
  rimPoint_eq : ∀ y, S.rimPoint b y = base.bandChart collar (foot y) (time y, 0)
  /-- The arc from a position goes forward along the bottom. -/
  rimArc_eq : ∀ y, S.rimArc hb y =
    base.bandChart collar (foot y) '' (Icc (time y) (stop y) ×ˢ {0})
  /-- The positions follow each other along the squares. -/
  next_cases : ∀ y, time y < stop y ∧
    ((foot (liftNext hb S.isCocycle y) = foot y ∧ time (liftNext hb S.isCocycle y) = stop y) ∨
      (stop y = 1 ∧ foot (liftNext hb S.isCocycle y) = succ (foot y) ∧
        time (liftNext hb S.isCocycle y) = 0))
  /-- The group on the corners. -/
  act : G → Corner → Corner
  /-- It moves the squares. -/
  chart_act : ∀ g x z, z.2 ∈ Icc (0 : ℝ) 1 →
    base.bandChart collar (act g x) z = st.deck g • base.bandChart collar x z
  /-- It moves the square of a position. -/
  foot_mul : ∀ g y, foot (g * y.1, y.2) = act g (foot y)
  /-- It keeps the time of a position. -/
  time_mul : ∀ g y, time (g * y.1, y.2) = time y
  /-- The push commutes with the group. -/
  push_smul : ∀ g, ∀ z ∈ p ⁻¹' c.C.surface,
    base.pushMap collar (st.deck g • z) = st.deck g • base.pushMap collar z
  /-- Places lie at corners. -/
  time_place : ∀ y u, S.rimPoint b y ∈ st.place u → time y = 0
  /-- **The traces**: above the band on the trace edges, in it straight to the ends of those. -/
  traces_eq : m'.traces = closure (c.q ⁻¹' (m.traces \ c.C.surface)) ∪ c.q ⁻¹' (p ''
    (base.pushMap collar '' (p ⁻¹' (Subtype.val '' (τ.e '' complexPart τ.T))) ∪
      ⋃ y ∈ {y : G × Pos | ∃ s ∈ τ.T, b y.2 ∈ s},
        base.bandChart collar (foot y) '' ((fun t : ℝ => (t * time y, t)) '' Icc 0 1)))
  /-- The vertices on the surface are pushed inner vertices or corners. -/
  vertices_eq : ∀ z, p z ∈ c.q '' (m'.vertices ∩ (c.A ∪ c.B)) →
    (∃ u : G × τ.Vertex, u.2 ∉ range b ∧ base.pushMap collar (S.pointAt u) = z) ∨
      ∃ y, time y = 0 ∧ S.rimPoint b y = z

attribute [local instance] Pushed.decEq

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p}

/-- The fine pattern is drawn on the lifted surface. -/
theorem support_fineDrawing_subset :
    (fineDrawing τ S hb hp).support ⊆ p ⁻¹' c.C.surface := by
  have hcard : ∀ t ∈ liftFaces (smallFaces τ.K) S.shift, t.card ≤ 3 := fun t ht => by
    rw [← Finset.card_image_iff.2 ht.2.1]
    rcases ht.1.2 with h | h <;> omega
  refine (((Drawing.support_subdivide (S.drawing hp).subdivide.subdivide
      (isClosedComplex_cliques _) fun _ h => h.1).trans
    (Drawing.support_subdivide (S.drawing hp).subdivide
      (isClosedComplex_cliques _) fun _ h => h.1)).trans
    (Drawing.support_subdivide (S.drawing hp)
      (isClosedComplex_liftFaces (isClosedComplex_smallFaces τ.K)) hcard)).subset.trans ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
  obtain ⟨σ, hσ⟩ := LiftedSurface.exists_isLift ht
  show p (S.develop hp x) ∈ c.C.surface
  rw [hσ.proj_develop hp hxt]
  exact Subtype.prop _

namespace Pushed

variable (P : Pushed τ S hb hp)

theorem support_fineDrawing_subset_base :
    (fineDrawing τ S hb hp).support ⊆ P.base.support :=
  P.support_base.symm ▸ support_fineDrawing_subset

variable [T2Space W]

/-- **The fine pattern pushed along the band.** -/
def drawing : Drawing (cliques (liftedRegion τ S hb).fineRegion.graph) W :=
  P.base.pushed P.collar (fineDrawing τ S hb hp) P.support_fineDrawing_subset_base P.locallyFinite

/-- It is drawn locally finitely. -/
theorem locallyFiniteCells_drawing [T2Space X] [LocallyPathConnectedSpace W]
    [LocallyCompactSpace W] : P.drawing.LocallyFiniteCells :=
  Drawing.LocallyFiniteCells.pushed _ _ _ _ _ (locallyFiniteCells_fineDrawing τ S hb hp)

/-- It fills what the band leaves of the lifted surface. -/
theorem support_drawing [LocallyPathConnectedSpace W] [T2Space X] [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) : P.drawing.support = (P.base.shrink P.collar).support := by
  rw [drawing, Drawing.support_pushed, support_fineDrawing τ S hb hp hX, ← P.support_base,
    Drawing.image_pushMap]

end Pushed

end Cut.Triangulation

end Manifold3.Pattern

end
