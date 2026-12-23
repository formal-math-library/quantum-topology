import Canon.Bridge.Proofs.Skein.Ribbon.SpaceMove
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow
import Canon.RibbonDiagram.Figure
import Canon.RibbonGraph.InManifold
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PictureCores
import Canon.Bridge.Proofs.Skein.Ribbon.Labels

/-!
# What a graph shows in a region of an embedded space

Drawings ask for framings in the plane, and moves near a graph keep only the side to which the
framing points. So pictures are compared after their framings are flattened to the plane. A graph is
moved in a region when it is isotopic to the new one and has the same picture elsewhere. A graph
shows a figure of the cube through affine coordinates when its cores and coupons are those of the
figure and the normals of the figure complete direction and framing to positive frames.

## Main definitions

* `RibbonSkein.OtherBridge.flatten`, `RibbonSkein.OtherBridge.planeDet`.
* `RibbonSkein.OtherBridge.HasArcs`: near its points the ribbons of a picture are smooth arcs.
* `RibbonSkein.OtherBridge.IsMovedIn`: isotopic and the same outside a region.
* `RibbonSkein.OtherBridge.slabChart`: the cube as a slab of the space of drawings.
* `RibbonSkein.OtherBridge.ShowsFigure`: the graph shows a figure of the cube in such coordinates.
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture coord)

universe u v w

section Planar

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- How much the framing at a point turns the direction anticlockwise, seen in the plane of the
drawing. -/
def planeDet (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  coord 0 d.direction * coord 1 d.framed - coord 1 d.direction * coord 0 d.framed

/-- The point with its framing projected to the plane of the drawing. -/
def flattenPoint (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (⟨d.framed.proj, (!₂[coord 0 d.framed, coord 1 d.framed, 0] : (EuclideanSpace ℝ (Fin 3)))⟩,
      d.direction, d.colour)

/-- The picture with its framings projected to the plane of the drawing. -/
def flatten (P : SpacePicture κ Coupon) : SpacePicture κ Coupon :=
  (flattenPoint '' P.ribbons, P.coupons)

/-- Flattening does not change how the framing turns the direction. -/
theorem planeDet_flattenPoint (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    planeDet (flattenPoint d) = planeDet d := by
  simp [planeDet, flattenPoint, coord]

/-- A flattened point is framed to the left when the framing turns the direction anticlockwise. -/
theorem isFramedLeft_flattenPoint {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))} :
    Canon.Skein.IsFramedLeft (flattenPoint d) ↔ 0 < planeDet d := by
  rw [← planeDet_flattenPoint d]
  exact ⟨fun h => h.2, fun h => ⟨by simp [flattenPoint, coord], h⟩⟩

/-- Flattening keeps the cores. -/
theorem cores_flatten (P : SpacePicture κ Coupon) : (flatten P).cores = P.cores := by
  show (fun d => (d.framed.proj, d.2)) '' (flattenPoint '' P.ribbons) = _
  rw [image_image]
  rfl

/-- Near every point of the set the ribbons of the picture are one smooth arc, run injectively over
a compact interval, which may stop at the point, and point along it. -/
def HasArcs (Q : SpacePicture κ Coupon) (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ q ∈ Q.ribbonSet, q ∈ U → ∃ (γ : ℝ → (EuclideanSpace ℝ (Fin 3))) (J : Set ℝ)
      (N : Set (EuclideanSpace ℝ (Fin 3))),
    ContDiff ℝ ∞ γ ∧ γ 0 = q ∧ deriv γ 0 ≠ 0 ∧ Convex ℝ J ∧ IsCompact J ∧ (0 : ℝ) ∈ J ∧
      J.Nontrivial ∧ IsOpen N ∧ q ∈ N ∧ InjOn γ J ∧ Q.ribbonSet ∩ N = γ '' J ∩ N ∧
      ∀ d ∈ Q.ribbons, ∀ t ∈ J, d.framed.proj = γ t →
        ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : (EuclideanSpace ℝ (Fin 3))) = r • deriv γ t

end Planar

section Shown

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The second graph is isotopic to the first and has the same picture outside the image of the
region. -/
def IsMovedIn (φ : (EuclideanSpace ℝ (Fin 3)) → M) (C : Set (EuclideanSpace ℝ (Fin 3)))
    (T T' : ClosedEmbeddedRibbonGraph κ Coupon I M) : Prop :=
  T.IsIsotopic T' ∧
    (RibbonPicture.ofGraph T'.1).restrict (φ '' C)ᶜ = (RibbonPicture.ofGraph T.1).restrict (φ '' C)ᶜ

variable {φ : (EuclideanSpace ℝ (Fin 3)) → M} {C C' : Set (EuclideanSpace ℝ (Fin 3))}
    {T T' T'' : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- A graph is moved to itself in any region. -/
theorem IsMovedIn.refl : IsMovedIn φ C T T :=
  ⟨Relation.EqvGen.refl _, rfl⟩

/-- Two moves in one region make one. -/
theorem IsMovedIn.trans (h : IsMovedIn φ C T T') (h' : IsMovedIn φ C T' T'') :
    IsMovedIn φ C T T'' :=
  ⟨Relation.EqvGen.trans _ _ _ h.1 h'.1, h'.2.trans h.2⟩

/-- A move can be undone in the same region. -/
theorem IsMovedIn.symm (h : IsMovedIn φ C T T') : IsMovedIn φ C T' T :=
  ⟨Relation.EqvGen.symm _ _ h.1, h.2.symm⟩

end Shown

/-- The cube `[0, 1]³` of expressions as the part of the space of drawings between two heights:
the second coordinate runs from left to right, the third is the height and the first points to
the viewer. -/
def slabChart (a b : ℝ) (p : ℝ × ℝ × ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  !₂[2 * p.2.1 - 1, a + p.2.2 * (b - a), 2 * p.1 - 1]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A point of the unit square as a pair in the unit interval of the plane. -/
def squarePoint (q : RibbonGraphB.unitSquare) : Icc (0 : ℝ × ℝ) 1 :=
  ⟨q.1, ⟨⟨q.2.1.1, q.2.2.1⟩, ⟨q.2.1.2, q.2.2.2⟩⟩⟩

/-- In the slab between the heights `a` and `b` of the embedded space the graph shows the figure:
the same coupons, and at the same points the same directions and colours, with the normals of the
figure completing direction and framing to positive frames of space. -/
structure ShowsFigure (φ : (EuclideanSpace ℝ (Fin 3)) → M) (a b : ℝ)
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) (F : RibbonGraphB.Figure V) : Prop where
  coupon_subset : ∀ c ∈ ((spacePicture φ T).restrict (Canon.Skein.columnBox a b)).coupons,
    ∃ w ∈ F.2, w.2 = labelArrow c.2 ∧
      RibbonGraphB.IsSameCoupon (fun q : RibbonGraphB.unitSquare => slabChart a b (w.1 q))
          (c.1 ∘ squarePoint)
  coupon_covered : ∀ w ∈ F.2,
    ∃ c ∈ ((spacePicture φ T).restrict (Canon.Skein.columnBox a b)).coupons,
      w.2 = labelArrow c.2 ∧
        RibbonGraphB.IsSameCoupon (fun q : RibbonGraphB.unitSquare => slabChart a b (w.1 q))
          (c.1 ∘ squarePoint)
  ribbonSet_eq : ((spacePicture φ T).restrict (Canon.Skein.columnBox a b)).ribbonSet =
    (fun z => slabChart a b z.1) '' F.1
  agree : ∀ d ∈ (spacePicture φ T).ribbons, ∀ z ∈ F.1, d.framed.proj = slabChart a b z.1 →
    d.colour = z.2.2.2 ∧
      (∃ r : ℝ, 0 < r ∧
          fderiv ℝ (slabChart a b) z.1 z.2.1 = r • (d.direction.2 : (EuclideanSpace ℝ (Fin 3)))) ∧
      0 < Matrix.det (Matrix.of ![(d.direction.2 : (EuclideanSpace ℝ (Fin 3))).ofLp,
          (d.framed.2 : (EuclideanSpace ℝ (Fin 3))).ofLp,
        (fderiv ℝ (slabChart a b) z.1 z.2.2.1).ofLp])

end RibbonSkein.OtherBridge
