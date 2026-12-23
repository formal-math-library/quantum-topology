/-
Framed links obtained by inserting crossingless diagrams in a box of a three-manifold.
-/
import Canon.Export.Skein.ColouredLink
import Canon.TemperleyLieb.Diagram
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Insertion of Temperley–Lieb diagrams in a box

A tangle outside a box of an oriented 3-manifold `M`, with banded ends on two rows of points in
the middle plane of the box, turns every Temperley–Lieb diagram on these points into a framed
link: draw the diagram in the middle plane with its blackboard framing and keep the tangle
outside.  The box is a coordinate space `φ : ℝ³ → M`, the points are `(x i, -1, 0)` and
`(y j, 1, 0)`, and outside the square `[-1, 1]²` of the middle plane the strands run straight to
infinity, so that all these links coincide outside a compact box, the image of the closed cube
`[-1, 1]³`.

## Main definitions

* `Export.IsBoxInsertion o φ x y L`: the framed links `L D`, one for each diagram `D`, are
  obtained by inserting the diagrams in the box `φ` at the points `x`, `y` and completing them by
  one tangle outside.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

/-- The point of `ℝ³` at height `0` over the point `w` of the plane. -/
def boxPlane (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w.1, w.2, 0]

variable {m n : ℕ}

/-- The ends of a diagram in the plane: the bottom points `(x i, -1)`, numbered from the left,
and the top points `(y j, 1)`. -/
def boxEnd (x : Fin m → ℝ) (y : Fin n → ℝ) : Fin m ⊕ Fin n → ℝ × ℝ :=
  Sum.elim (fun i => (x i, -1)) fun j => (y j, 1)

/-- The vertical half-lines that continue a drawing below the bottom points and above the top
points. -/
def boxTails (x : Fin m → ℝ) (y : Fin n → ℝ) : Set (ℝ × ℝ) :=
  {w | w.2 ≤ -1 ∧ ∃ i, w.1 = x i} ∪ {w | 1 ≤ w.2 ∧ ∃ j, w.1 = y j}

/-- The plane set `T` is a crossingless drawing of the diagram `D` in the square without circles:
the union of embedded arcs, one from each end to the end paired with it by `D`, inside the open
square except for their ends, two arcs with different ends being disjoint. -/
def IsSquareDrawing (x : Fin m → ℝ) (y : Fin n → ℝ) (D : TemperleyLiebB.Diagram m n)
    (T : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : Fin m ⊕ Fin n → ℝ → ℝ × ℝ,
    (∀ p, ContinuousOn (γ p) (Icc 0 1) ∧ InjOn (γ p) (Icc 0 1) ∧
      γ p 0 = boxEnd x y p ∧ γ p 1 = boxEnd x y (D.1 p) ∧
      MapsTo (γ p) (Ioo 0 1) (Ioo (-1) 1 ×ˢ Ioo (-1) 1)) ∧
    (∀ p, γ (D.1 p) '' Icc 0 1 = γ p '' Icc 0 1) ∧
    (∀ p q, q ≠ p → q ≠ D.1 p → Disjoint (γ p '' Icc 0 1) (γ q '' Icc 0 1)) ∧
    T = ⋃ p, γ p '' Icc 0 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The compact box: the image under `φ` of the closed cube `[-1, 1]³`. -/
def closedBox (φ : EuclideanSpace ℝ (Fin 3) → M) : Set M :=
  φ '' {p | ∀ i, |p i| ≤ 1}

/-- The centre lines of the bands `b`. -/
def centreLines {k : ℕ} (b : Fin k → ℝ × ℝ → M) : Set M :=
  {p | ∃ i s, b i (s, 0) = p}

/-- The bands `b` are flat in the box `φ`, with the same side up: wherever they are inside it
they lie in the plane of height `0`, and the coordinates of the plane there have positive
Jacobian in the parameters of the band. -/
def IsFlatInBox (φ : EuclideanSpace ℝ (Fin 3) → M) {k : ℕ} (b : Fin k → ℝ × ℝ → M) : Prop :=
  ∀ i s t, |t| < 1 → b i (s, t) ∈ range φ →
    ∃ g : ℝ × ℝ → ℝ × ℝ, (∀ᶠ p in 𝓝 (s, t), b i p = φ (boxPlane (g p))) ∧
      0 < (fderiv ℝ g (s, t)).det

/-- The framed links `L D`, one for each Temperley–Lieb diagram `D` from `m` to `n` points, are
obtained by **inserting** the diagrams in a box at the points `x`, `y` and completing them by one
and the same tangle outside.  The box `φ` is an orientation preserving smooth embedding of `ℝ³`
and the points are on the rows `(x i, -1, 0)` and `(y j, 1, 0)`, increasing and strictly between
`-1` and `1`.  In the box each link has the blackboard framing of the middle plane, all its bands
having the same side up, around a crossingless drawing of its diagram in the square without
circles, continued by straight vertical lines outside the square; outside the compact box, the
image of the closed cube around the square, all the links coincide, bands and centre lines.

See more: standard textbooks
Convention: the coordinates extend beyond the compact box to all of space, where the tangle outside arrives straight and flat; its banded ends have the side of the plane, so no strand comes back with a half twist. -/
structure IsBoxInsertion [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)
    (φ : EuclideanSpace ℝ (Fin 3) → M) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (L : TemperleyLiebB.Diagram m n → Skein.FramedLink I M) : Prop where
  /-- The box is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ
  /-- The box is oriented as the manifold. -/
  preserves : (Manifold.Orientation.euclidean 3).Preserves o φ
  /-- The box is embedded. -/
  injective : Function.Injective φ
  /-- The bottom points are numbered from the left. -/
  strictMono_bottom : StrictMono x
  /-- The top points are numbered from the left. -/
  strictMono_top : StrictMono y
  /-- The bottom points are in the square. -/
  abs_bottom_lt : ∀ i, |x i| < 1
  /-- The top points are in the square. -/
  abs_top_lt : ∀ j, |y j| < 1
  /-- The links are flat drawings of their diagrams in the box and coincide outside it. -/
  exists_bands : ∃ (k : TemperleyLiebB.Diagram m n → ℕ) (b : ∀ D, Fin (k D) → ℝ × ℝ → M),
    (∀ D, IsBandParametrisation (L D) (b D) ∧ IsFlatInBox φ (b D) ∧
      ∃ T, IsSquareDrawing x y D T ∧
        centreLines (b D) ∩ range φ = (fun w => φ (boxPlane w)) '' (T ∪ boxTails x y)) ∧
    ∀ D D', centreLines (b D) \ closedBox φ = centreLines (b D') \ closedBox φ ∧
      (L D : Set M) \ closedBox φ = (L D' : Set M) \ closedBox φ

end Export
