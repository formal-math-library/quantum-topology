/-
Cobordisms with a finger pushed down to the outgoing end at a site.
-/
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.DGGPR.Proofs.Spanning.Finger.Band
import Canon.DGGPR.Proofs.Spanning.Finger.Site

/-!
# Pushed down fingers

Over the plane of a site the outgoing collar of a cobordism is a window of space.  A finger is
pushed down at the site when the graph in the part of the collar below `5` consists of the
straight ribbons over the marked points and the arch in the window, and when a column of the cube
over a free part of the top face shows the arch as a part of one ribbon and nothing else, the
chart carrying it to the window near the arch.

## Main definitions

* `DGGPR.Finger.Site.outWindow`: the window in the collar.
* `DGGPR.Finger.Column`, `DGGPR.Finger.Site.IsPushedDown`: pushed down fingers.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Manifold

noncomputable section

universe v u

namespace DGGPR.Finger

variable {C : Type u}

/-- The window of the outgoing collar over the plane of a site. -/
def Site.outWindow {R S : DecoratedSurface C} (σ : Site S) (W : BordismB R.surface S.surface)
    (p : E3) : W.carrier :=
  W.outCollar (halfLineMk (p 2), σ.plane (planePart p))

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {R S : DecoratedSurface C}
  {W : BordismB R.surface S.surface}

/-- A column of the cube at the top face which the chart of a graph carries onto the window of a
site near the arch; one ribbon runs along the arch below height `5` with the direction across
it as framing, and nothing else of the drawing comes there. -/
structure Column (σ : Site S) (T : CobordismGraph (S := R) (S' := S) W) where
  /-- The centre of the column. -/
  center : ℝ × ℝ
  /-- Its radius. -/
  width : ℝ
  width_pos : 0 < width
  /-- The height in the cube of a height in the collar. -/
  height : ℝ → ℝ
  contDiff_height : ContDiff ℝ ∞ height
  deriv_height_neg : ∀ u, deriv height u < 0
  height_zero : height 0 = 1
  height_pos : ∀ u, 0 < height u
  mem_openSquare : ∀ a : E2,
    ((center.1 + squash width a 0, center.2 + squash width a 1) : ℝ × ℝ) ∈ openSquare
  nonempty_nhd : T.nhd.Nonempty
  eventually_chart : ∀ b : ℝ, arch b 2 < 5 → ∀ᶠ p in 𝓝 (arch b),
    windowMap center width height p ∈ T.nhd ∧
      T.chart nonempty_nhd (windowMap center width height p) = σ.outWindow W p
  /-- The ribbon along the arch. -/
  ribbon : Fin T.diagram.graph.ribbons
  /-- Its parameter at a parameter of the arch. -/
  time : ℝ → ℝ
  contDiff_time : ContDiff ℝ ∞ time
  outward_mul_deriv_time_pos : ∀ b, 0 < outward (T.diagram.graph.dir ribbon) * deriv time b
  time_mem : ∀ b : ℝ, b ^ 2 < 19 / 25 → time b ∈ Ioo (0 : ℝ) 1
  colour_ribbon : T.diagram.colouring.ribbon ribbon = σ.spot.colour
  strand_time : ∀ b : ℝ, b ^ 2 < 19 / 25 →
    T.diagram.strand ribbon (time b) = windowMap center width height (arch b) ∧
      T.diagram.framing ribbon (time b) =
        fderiv ℝ (windowMap center width height) (arch b) acrossDir
  strand_mem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : E3, p 2 < 5 →
    T.diagram.strand r s = windowMap center width height p →
      r = ribbon ∧ ∃ b : ℝ, b ^ 2 < 19 / 25 ∧ p = arch b ∧ s = time b
  plaque_ne : ∀ c, ∀ q ∈ unitSquare, ∀ p : E3, p 2 < 5 →
    T.diagram.plaque c q ≠ windowMap center width height p

/-- A finger is pushed down at the site: below height `5` of the outgoing collar the graph
consists of the straight ribbons over the marked points and of the arch, without coupons, and a
column of the cube shows the arch. -/
structure Site.IsPushedDown (σ : Site S) (T : CobordismGraph (S := R) (S' := S) W) : Prop where
  support_iff : ∀ q, halfLineCoord q.1 < 5 → (W.outCollar q ∈ T.support ↔
    q.2 ∈ MarkedPoint.pt '' S.marks ∨ ∃ b, W.outCollar q = σ.outWindow W (arch b))
  figure_eq : {z ∈ T.figure.1 | z.1 ∈ W.outCollar '' {q | halfLineCoord q.1 < 5}} =
    ribbonsOver (collarLine W.outCollar true) S.marks {v | -outward true * v ∈ Ioo 0 5} ∪
      archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 < 5}
  disjoint_coupon : ∀ w ∈ T.figure.2,
    Disjoint (range w.1) (W.outCollar '' {q | halfLineCoord q.1 < 5})
  exists_column : Nonempty (Column σ T)

end DGGPR.Finger

end
