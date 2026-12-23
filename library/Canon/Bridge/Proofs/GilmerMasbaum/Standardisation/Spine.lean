/-
Banded lollipop graphs drawn in the plane.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Standard
import Canon.Lemmas.Jordan.Components
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Planar spines

A planar spine draws a banded graph with `g` distinguished loops in the plane less `g` points:
each vertex is a square under an orientation preserving diffeomorphism of the plane, each edge
an embedded band that continues the squares straight out of its two windows, and each loop goes
round one of the points, with nothing else on the inner side of the curve along its outside.

## Main definitions

* `Standardisation.PlanarSpine nV nE g`: the planar spines.
* `Standardisation.PlanarSpine.outerCurve`, `innerCurve`: the curves along a loop.
* `Standardisation.PlanarSpine.core`: the part of the spine that carries the states.
-/

noncomputable section

open Set Filter Complex
open scoped Manifold ContDiff Topology

namespace Standardisation

/-- The points of a band in use: `[0, 1] × [-2, 2]`. -/
def bandRect : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-2 : ℝ) 2

/-- The middle part `[0, 1] × [-1, 1]` of a band. -/
def bandCore : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1

/-- The second coordinate, in its band, of the outer side of a loop whose beginning is in the
slot `k`. -/
def outerSide (k : Fin 3) : ℝ := if k = 1 then -(3 / 2) else 3 / 2

/-- A banded graph with `g` loops drawn in the plane less `g` points. -/
structure PlanarSpine (nV nE g : ℕ) where
  /-- The ends of an edge. -/
  ends : Fin nE → Bool → Fin nV
  /-- The loops. -/
  loop : Fin g → Fin nE
  /-- The slot of each end of an edge at its vertex. -/
  slot : Fin nE → Bool → Fin 3
  /-- The coordinates round a vertex. -/
  chart : Fin nV → ℂ ≃ₘ[ℝ] ℂ
  /-- The coordinates along an edge. -/
  band : Fin nE → ℂ → ℂ
  /-- The point inside each loop. -/
  puncture : Fin g → ℂ
  /-- The vertex coordinates preserve the orientation. -/
  det_chart : ∀ v z, 0 < (fderiv ℝ (chart v) z).det
  /-- An edge is embedded near its rectangle, with the orientation kept. -/
  band_embedded : ∀ e, ∃ O, IsOpen O ∧ bandRect ⊆ O ∧ ContDiffOn ℝ ∞ (band e) O ∧
    InjOn (band e) O ∧ ∀ z ∈ O, 0 < (fderiv ℝ (band e) z).det
  /-- An edge continues the vertex coordinates straight out of its windows. -/
  band_eq : ∀ e b, ∀ z ∈ bandRect, z.re = (if b then 1 else 0) →
    band e =ᶠ[𝓝 z] fun z => chart (ends e b) (arm (slot e b) b z)
  /-- Different edges are disjoint. -/
  disjoint_band : ∀ e e', e ≠ e' → Disjoint (band e '' bandRect) (band e' '' bandRect)
  /-- Different squares are disjoint. -/
  disjoint_square : ∀ v w, v ≠ w → Disjoint (chart v '' stdSquare) (chart w '' stdSquare)
  /-- An edge meets the squares only in its windows. -/
  band_inter_square : ∀ e v, ∀ z ∈ bandRect, band e z ∈ chart v '' stdSquare →
    ∃ b : Bool, ends e b = v ∧ z.re = if b then 1 else 0
  /-- The loops are different edges. -/
  loop_injective : Function.Injective loop
  /-- A loop has both ends at one vertex. -/
  ends_loop : ∀ i, ends (loop i) true = ends (loop i) false
  /-- A loop leaves its vertex by the two upper slots. -/
  slot_loop : ∀ i b, slot (loop i) b ≠ 0

namespace PlanarSpine

variable {nV nE g : ℕ} (S : PlanarSpine nV nE g)

/-- The vertex of a loop. -/
def leaf (i : Fin g) : Fin nV := S.ends (S.loop i) false

/-- The curve along the outside of a loop. -/
def outerCurve (i : Fin g) : Set ℂ :=
  S.band (S.loop i) '' (Icc (0 : ℝ) 1 ×ℂ {outerSide (S.slot (S.loop i) false)}) ∪
    S.chart (S.leaf i) '' outerArc

/-- The curve along the inside of a loop. -/
def innerCurve (i : Fin g) : Set ℂ :=
  S.band (S.loop i) '' (Icc (0 : ℝ) 1 ×ℂ {-outerSide (S.slot (S.loop i) false)}) ∪
    S.chart (S.leaf i) '' innerArc

/-- The parts of the squares and of the edges that carry the states: inner rectangles, arms at
the used slots and middle parts of the edges. -/
def core : Set ℂ :=
  (⋃ v, S.chart v '' stateRect) ∪
    (⋃ e, ⋃ b, S.chart (S.ends e b) '' armRect (S.slot e b)) ∪ ⋃ e, S.band e '' bandCore

/-- The loops are unnested: the middle of the vertex of a loop is on the inner side of its outer
curve, where nothing else of the graph is, and on whose inner curve's inner side is its point. -/
structure IsUnnested : Prop where
  /-- The middle of the vertex of a loop is inside its outer curve. -/
  centre_mem : ∀ i, S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)
  /-- The point of a loop is inside its inner curve. -/
  puncture_mem : ∀ i, S.puncture i ∈ Jordan.inside (S.innerCurve i)
  /-- The other squares are not inside. -/
  square_notMem : ∀ i v, v ≠ S.leaf i →
    Disjoint (S.chart v '' stdSquare) (Jordan.inside (S.outerCurve i))
  /-- The other edges are not inside. -/
  band_notMem : ∀ i e, e ≠ S.loop i →
    Disjoint (S.band e '' bandRect) (Jordan.inside (S.outerCurve i))
  /-- The other points are not inside. -/
  other_puncture_notMem : ∀ i j, j ≠ i → S.puncture j ∉ Jordan.inside (S.outerCurve i)

/-- The edges that are not loops connect the vertices without a cycle. -/
def IsTree : Prop :=
  (∀ v w, Relation.ReflTransGen (fun a b => ∃ e ∉ range S.loop,
    (S.ends e false = a ∧ S.ends e true = b) ∨ S.ends e false = b ∧ S.ends e true = a) v w) ∧
    Fintype.card {e // e ∉ range S.loop} + 1 = nV

end PlanarSpine

end Standardisation
