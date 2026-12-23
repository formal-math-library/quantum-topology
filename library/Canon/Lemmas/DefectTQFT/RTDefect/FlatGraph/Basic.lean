/-
Flat ribbon graphs on a closed oriented surface.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Squares

/-!
# Flat graphs on a surface

A flat graph on an oriented closed surface has smooth regular curves, running upwards through
positive smooth squares, apart except where they are attached, and no free end.  In a thickening of
the surface it has a figure, framed across the surface.

## Main definitions

* `FieldTheoryResults.RTDefect.FlatGraph`: flat graphs.
* `FieldTheoryResults.RTDefect.FlatGraph.thickenedFigure`: the figure in a thickening.
-/

open Set CategoryTheory MonoidalCategory DefectTQFT.RTDefect DGGPR
open RibbonGraphB (level unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- A flat graph on a closed oriented surface. -/
structure FlatGraph (F : BordismB.ClosedOrientedManifold 2) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] where
  /-- The graph. -/
  graph : RibbonGraphB
  /-- Its colours. -/
  colouring : graph.Colouring C
  /-- The ribbons. -/
  curve : Fin graph.ribbons → ℝ → F.carrier
  /-- The coupons. -/
  square : Fin graph.coupons → ℝ × ℝ → F.carrier
  dir_eq : ∀ r, graph.dir r = true
  annular_eq : ∀ r, graph.annular r = false
  curve_smooth : ∀ r, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (curve r)
  curve_regular : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 2) (curve r) s (1 : ℝ) ≠ 0
  square_smooth : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (square c)
  square_positive : ∀ c, ∀ q ∈ unitSquare,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt F.orientation
      (square c) q
  curve_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    curve r s = curve r' s' → r = r' ∧ s = s'
  square_injective : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    square c q = square c' q' → c = c' ∧ q = q'
  curve_square : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, curve r s = square c q →
    ∃ e top, (r, e) ∈ graph.legs c top ∧ s = level e ∧ q.2 = level top
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun b x => b.2 = !top ∧
      IsAttachedAt (curve b.1) (square c) (level b.2) x top) (graph.legs c top) xs
  attached : ∀ r e, ∃ c top, (r, e) ∈ graph.legs c top

namespace FlatGraph

variable {F : BordismB.ClosedOrientedManifold 2} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The levels of the unit interval. -/
theorem level_mem (b : Bool) : level b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [level]

/-- The points of a flat graph. -/
def points (P : FlatGraph F C) : Set F.carrier :=
  (⋃ c, P.square c '' unitSquare) ∪ ⋃ r, P.curve r '' Icc 0 1

/-- They form a compact set. -/
theorem isCompact_points (P : FlatGraph F C) : IsCompact P.points :=
  (isCompact_iUnion fun c => isCompact_unitSquare.image (P.square_smooth c).continuous).union
    (isCompact_iUnion fun r => isCompact_Icc.image (P.curve_smooth r).continuous)

/-- The figure of a flat graph in a thickening of its surface. -/
def thickenedFigure {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
    (P : FlatGraph F C) (Φ : F.carrier × ℝ → M) : BordismFigure C M :=
  ({z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ⟨Φ (P.curve r s, 0),
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (P.curve r u, 0)) s 1,
        b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Φ (P.curve r s, t)) 0 1 +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (P.curve r u, 0)) s 1,
        P.colouring.ribbon r⟩},
    {w | ∃ c, w.2 = Arrow.mk (P.colouring.coupon c) ∧
      IsSameCoupon (fun q : unitSquare => Φ (P.square c q, 0)) w.1})

end FlatGraph

end FieldTheoryResults.RTDefect

end
