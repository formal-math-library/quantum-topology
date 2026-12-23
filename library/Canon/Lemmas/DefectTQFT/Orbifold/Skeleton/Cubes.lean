/-
Ribbon graphs drawn in cubes about the points and along the lines dual to a triangulation.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Drawing

/-!
# Cubes along the dual of a triangulation

A neighbourhood of the points and lines dual to a triangulation consists of balls about the points
and tubes along the lines.  A ribbon graph is drawn in them when it shows a given picture in every
ball and parallel ribbons in every tube.

## Main definitions

* `DefectTQFT.AreDualCubes t ball tube`: balls about the points and tubes along the lines.
* `DefectTQFT.IsDrawnIn ball tube P G`: the figure `G` shows in them the pictures `P s` and parallel
  ribbons.
* `DefectTQFT.pointCoupon`: the picture of a coupon with one ribbon for each line.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u}

/-- The rows of ribbons on one side of the point dual to a tetrahedron, from left to right: those of
the lines dual to the faces `023` and `012`, or `013` and `123`. -/
def rowProduct (R : Fin 4 → FreeMonoidalCategory (C × Bool)) (side : Bool) :
    FreeMonoidalCategory (C × Bool) :=
  bif side then (R 1).tensor (R 3) else (R 2).tensor (R 0)

/-- The half of the cube on the side where the line dual to the face without the vertex `i` is at the
point dual to a tetrahedron. -/
def lineHalf (i : Fin 4) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  Block.tube fun _ => if i = 1 ∨ i = 2 then Block.lHalf else Block.rHalf

variable {X Y : ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The line dual to the face without the vertex `i` begins at the point dual to the tetrahedron `s`,
upwards; otherwise it ends there, from below. -/
def LineBegins (s : t.toTriangulation.Simplex 3) (i : Fin 4) : Prop :=
  t.sign s = 1 ↔ i = 1 ∨ i = 3

/-- The line dual to the triangle `F` begins at a point and ends at a point, not at an end of the
bordism. -/
def IsInnerLine (F : t.toTriangulation.Simplex 2) : Prop :=
  (∃ s i, s.face i = F ∧ LineBegins t s i) ∧ ∃ s i, s.face i = F ∧ ¬LineBegins t s i

/-- **Balls about the points and tubes along the lines** dual to the triangulation `t`.  The lower
half of a tube is the left or right half of the top quarter of the ball where its line begins, and
its top quarter is the left or right half of the lower half of the ball where the line ends. -/
structure AreDualCubes (ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier)
    (tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier) : Prop where
  isOrientedCube_ball (s : t.toTriangulation.Simplex 3) : IsOrientedCube W.orientation (ball s)
  isOrientedCube_tube {F : t.toTriangulation.Simplex 2} (hF : IsInnerLine t F) :
    IsOrientedCube W.orientation (tube F)
  /-- The ball of a tetrahedron lies in it. -/
  ball_subset (s : t.toTriangulation.Simplex 3) :
    ball s '' Icc 0 1 ⊆ t.toTriangulation.simplex s.1
  tube_begin {s : t.toTriangulation.Simplex 3} {i : Fin 4} (hF : IsInnerLine t (s.face i))
    (h : LineBegins t s i) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc 0 1) :
    tube (s.face i) (squeeze false p) = ball s (squeeze true (squeeze true (lineHalf i p)))
  tube_end {s : t.toTriangulation.Simplex 3} {i : Fin 4} (hF : IsInnerLine t (s.face i))
    (h : ¬LineBegins t s i) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc 0 1) :
    tube (s.face i) (squeeze true (squeeze true p)) = ball s (squeeze false (lineHalf i p))
  /-- The balls are disjoint. -/
  disjoint_ball : Pairwise fun s s' => Disjoint (ball s '' Icc 0 1) (ball s' '' Icc 0 1)
  /-- Between its ends a tube does not meet the balls. -/
  disjoint_ball_tube {F : t.toTriangulation.Simplex 2} (hF : IsInnerLine t F)
    (s : t.toTriangulation.Simplex 3) :
    Disjoint (ball s '' Icc 0 1) (tube F '' {p ∈ Icc 0 1 | p.2.2 ∈ Ioo (1 / 2) (3 / 4)})
  /-- Between their ends the tubes are disjoint. -/
  disjoint_tube {F F' : t.toTriangulation.Simplex 2} (hF : IsInnerLine t F)
    (hF' : IsInnerLine t F') (h : F ≠ F') :
    Disjoint (tube F '' {p ∈ Icc 0 1 | p.2.2 ∈ Ioo (1 / 2) (3 / 4)})
      (tube F' '' {p ∈ Icc 0 1 | p.2.2 ∈ Ioo (1 / 2) (3 / 4)})

variable {t} in
/-- The points of the balls and tubes. -/
def cubePoints (ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier)
    (tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier) : Set W.carrier :=
  (⋃ s, ball s '' Icc 0 1) ∪ ⋃ (F) (_ : IsInnerLine t F), tube F '' Icc 0 1

variable [Category.{v} C] [MonoidalCategory C]

/-- Pictures at the points dual to the tetrahedra, between the rows `R` of the triangles. -/
abbrev PointPictures [RightRigidCategory C]
    (R : t.toTriangulation.Simplex 2 → FreeMonoidalCategory (C × Bool)) : Type _ :=
  ∀ s : t.toTriangulation.Simplex 3, RibbonDiagramB C
    (rowProduct (fun i => R (s.face i)) (!decide (t.sign s = 1)))
    (rowProduct (fun i => R (s.face i)) (decide (t.sign s = 1)))

variable [RightRigidCategory C] {t}

/-- The figure `G` shows the pictures `P s` in the balls, with parallel ribbons below and above, and
the rows `R F` of parallel ribbons in the tubes. -/
structure IsDrawnIn (ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier)
    (tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier)
    {R : t.toTriangulation.Simplex 2 → FreeMonoidalCategory (C × Bool)} (P : PointPictures t R)
    (G : DGGPR.BordismFigure C W.carrier) : Prop where
  part_ball (s : t.toTriangulation.Simplex 3) : ManifoldFigure.part G (ball s '' Icc 0 1) =
    Figure.image (𝓡∂ (2 + 1)) (ball s)
      ((RibbonDiagramB.id _).comp ((P s).comp (RibbonDiagramB.id _))).figure
  part_tube {F : t.toTriangulation.Simplex 2} (hF : IsInnerLine t F) :
    ManifoldFigure.part G (tube F '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) (tube F) (RibbonDiagramB.id (R F)).figure

/-- The coupon `f` at the point dual to a tetrahedron as a picture, with one ribbon for each line. -/
def pointCoupon (M : Fin 4 → C) : ∀ {side : Bool},
    (lineProduct M (!side) ⟶ lineProduct M side) →
      RibbonDiagramB C (rowProduct (fun i => .of (M i, true)) (!side))
        (rowProduct (fun i => .of (M i, true)) side)
  | true, f => .coupon _ _ f
  | false, f => .coupon _ _ f

/-- Morphisms between the objects of the rows of four lines, side by side. -/
def rowMap {R R' : Fin 4 → FreeMonoidalCategory (C × Bool)}
    (b : ∀ i, RibbonDiagramB.obj (R i) ⟶ RibbonDiagramB.obj (R' i)) : ∀ side : Bool,
    RibbonDiagramB.obj (rowProduct R side) ⟶ RibbonDiagramB.obj (rowProduct R' side)
  | true => b 1 ⊗ₘ b 3
  | false => b 2 ⊗ₘ b 0

end DefectTQFT

end
