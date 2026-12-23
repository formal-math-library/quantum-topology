/-
The figure of the dual graph of a system of tetrahedra in space.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Combinatorics
import Canon.RibbonGraph.InManifold

/-!
# The dual graph in space

A system of tetrahedra in a set of space has the images of the pieces of the model as its dual
graph.  When it is smooth along them this is a figure of space, read inside the set without the
ends at the free faces.

## Main definitions

* `DefectTQFT.DualModel.pieceFigure`: the figure of the piece in the model.
* `DefectTQFT.DualModel.crossFigure`: the point where a strand crosses a common face.
* `DefectTQFT.TetraSystem.spaceChart`, `DefectTQFT.TetraSystem.spaceSew`: the charts in space.
* `DefectTQFT.TetraSystem.IsInnerRegular`: systems in space that are smooth along their pieces.
* `DefectTQFT.TetraSystem.DualData.spaceFigure`: the coloured dual graph in space.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open RibbonGraphB

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C]

namespace DualModel

/-- The figure of the piece in one tetrahedron of the sign `pos`: the legs before their ends,
directed away from the coupon at outgoing faces and towards it at incoming ones, and the coupon,
read upside down in a negative tetrahedron. -/
def pieceFigure (pos : Bool) (obj : Fin 4 → C) (f : Arrow C) : Figure C :=
  ({z | ∃ j, ∃ t ∈ Ico (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (leg j t, (a * outward (pos == isUpper j)) • deriv (leg j) t,
        b • legFraming j t + c • deriv (leg j) t, obj j)},
    {(unitSquare.domRestrict fun q => square (q.1, if pos then q.2 else 1 - q.2), f)})

/-- The point where a strand of the colour `col` crosses a common face, in the sewn chart: it runs
upwards and is framed along the first direction of the face. -/
def crossFigure (col : C) : Figure C :=
  ({z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (0, a • (0, 0, 1), b • (1, 0, 0) + c • (0, 0, 1), col)}, ∅)

end DualModel

namespace TetraSystem

variable {K : Set (ℝ × ℝ × ℝ)} (T : TetraSystem K (Subtype.val ⁻¹' frontier K))

/-- A tetrahedron of a system in a set of space, in the coordinates of the model. -/
def spaceChart (t : Fin T.card) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  T.chart t p

/-- The sewn chart of two faces, in space. -/
def spaceSew (a b : Fin T.card × Fin 4) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  T.sew a b w

/-- A system in a set of space is **regular inside** when each tetrahedron is smooth near its
piece, with its sign, and two tetrahedra together are smooth near the barycentre of a common
face.  Nothing is asked at the free faces. -/
structure IsInnerRegular : Prop where
  /-- Smoothness along the pieces. -/
  smooth_chart : ∀ t, ∀ p ∈ DualModel.square '' unitSquare ∪
    ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (T.spaceChart t) q
  /-- The sign is that of the determinant. -/
  det_chart : ∀ t, ∀ p ∈ DualModel.square '' unitSquare ∪
    ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1, 0 < (if T.positive t then (1 : ℝ) else -1) *
      det3 (fderiv ℝ (T.spaceChart t) p (1, 0, 0)) (fderiv ℝ (T.spaceChart t) p (0, 1, 0))
        (fderiv ℝ (T.spaceChart t) p (0, 0, 1))
  /-- Smoothness across the common faces. -/
  smooth_sew : ∀ a b, T.mate a = some b → ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (T.spaceSew a b) q
  /-- The sewn charts are immersions. -/
  det_sew : ∀ a b, T.mate a = some b →
    det3 (fderiv ℝ (T.spaceSew a b) 0 (1, 0, 0)) (fderiv ℝ (T.spaceSew a b) 0 (0, 1, 0))
      (fderiv ℝ (T.spaceSew a b) 0 (0, 0, 1)) ≠ 0

variable [MonoidalCategory C] {T}

/-- The coloured dual graph in space: the pieces, and the points where the strands cross the
common faces, directed away from the tetrahedron they leave. -/
def DualData.spaceFigure (d : T.DualData C) : Figure C :=
  (⨆ t, Figure.map (T.spaceChart t)
      (DualModel.pieceFigure (T.positive t) (fun j => d.obj (t, j)) (Arrow.mk (d.coupon t)))) ⊔
    ⨆ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
      Figure.map (T.spaceSew a b) (DualModel.crossFigure (d.obj a))

end TetraSystem

end DefectTQFT

end
