/-
Pictures of planar arc diagrams.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.Lemmas.Jordan.Theta
import Canon.Topology.Isotopy

/-!
# Pictures of planar arc diagrams

A picture of a planar arc diagram consists of the unit disc with round holes, a base point on each
of the circles, and disjoint embedded arcs, closed or with both ends on the circles.  Pictures are
considered up to isotopies of the plane.

## Main definitions

* `BarNatan.HoledDisc`: the unit disc with holes and base points.
* `BarNatan.ArcPicture`: pictures of planar arc diagrams.
* `BarNatan.ArcPicture.Isotopic`: planar isotopy.
* `BarNatan.ArcPicture.IsRecord`: the records of a picture.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan

/-- The closed unit disc, the output disc, with round holes labelled by `ι`, the input discs, and
with a base point on each of the circles, `none` standing for the outer circle and `some i` for the
boundary of the hole `i`. -/
structure HoledDisc (ι : Type) where
  /-- The centre of the hole `i`. -/
  centre : ι → ℂ
  /-- The radius of the hole `i`. -/
  radius : ι → ℝ
  radius_pos : ∀ i, 0 < radius i
  closedBall_subset : ∀ i, closedBall (centre i) (radius i) ⊆ ball 0 1
  pairwise_disjoint : Pairwise fun i j =>
    Disjoint (closedBall (centre i) (radius i)) (closedBall (centre j) (radius j))
  /-- The direction in which the base point of a circle is seen from its centre. -/
  start : Option ι → Circle

namespace HoledDisc

variable {ι : Type} (H : HoledDisc ι)

/-- The point of the circle `c` at the angle `θ`, counterclockwise from its base point. -/
def point (c : Option ι) (θ : ℝ) : ℂ :=
  c.elim 0 H.centre + c.elim 1 H.radius * (H.start c * Circle.exp θ : Circle)

/-- The disc with the open holes removed. -/
def surface : Set ℂ := closedBall 0 1 \ ⋃ i, ball (H.centre i) (H.radius i)

/-- The points of the disc off the holes and the circles. -/
def inner : Set ℂ := ball 0 1 \ ⋃ i, closedBall (H.centre i) (H.radius i)

end HoledDisc

/-- A picture of a planar arc diagram: a disc with holes and finitely many disjoint embedded arcs,
each of which is closed or joins two marked points of the circles and otherwise runs off the
circles.  The marked points of a circle are numbered counterclockwise from its base point; each is
an end of an arc. -/
structure ArcPicture (ι : Type) (ks : ι → ℕ) (k : ℕ) extends HoledDisc ι where
  /-- The angle from the base point of its circle to a marked point, counterclockwise. -/
  angle : ArcEnd ι ks k → ℝ
  angle_mem : ∀ x, angle x ∈ Ioo 0 (2 * π)
  angle_outer : StrictMono fun q : Fin k => angle (Sum.inl q)
  angle_hole : ∀ i, StrictMono fun p : Fin (ks i) => angle (Sum.inr ⟨i, p⟩)
  /-- The arcs. -/
  arcs : Set (Set ℂ)
  finite_arcs : arcs.Finite
  disjoint_arcs : arcs.PairwiseDisjoint id
  closed_or_ends : ∀ A ∈ arcs, Jordan.IsJordanCurve A ∧ A ⊆ toHoledDisc.inner ∨
    ∃ x y, Jordan.IsArc A (toHoledDisc.point (ArcDiagram.circle x) (angle x))
        (toHoledDisc.point (ArcDiagram.circle y) (angle y)) ∧
      A \ {toHoledDisc.point (ArcDiagram.circle x) (angle x),
        toHoledDisc.point (ArcDiagram.circle y) (angle y)} ⊆ toHoledDisc.inner
  exists_arc : ∀ x, ∃ A ∈ arcs, toHoledDisc.point (ArcDiagram.circle x) (angle x) ∈ A

namespace ArcPicture

section Pictures

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} (P P' : ArcPicture ι ks k)

/-- The marked points. -/
def mark (x : ArcEnd ι ks k) : ℂ := P.point (ArcDiagram.circle x) (P.angle x)

/-- The regions into which the arcs cut the disc with the holes removed. -/
def regions : Set (Set ℂ) :=
  {R | ∃ z ∈ P.surface \ ⋃₀ P.arcs, R = connectedComponentIn (P.surface \ ⋃₀ P.arcs) z}

/-- The homeomorphism `h` of the plane is the end of an isotopy of the plane and carries the disc,
its holes with their labels, the base points and the arcs of the picture `P` onto those of `P'`. -/
def IsIsotopy (h : ℂ ≃ₜ ℂ) : Prop :=
  (Homeomorph.refl ℂ).IsotopicB h ∧ h '' closedBall 0 1 = closedBall 0 1 ∧
    (∀ i, h '' closedBall (P.centre i) (P.radius i) = closedBall (P'.centre i) (P'.radius i)) ∧
    (∀ c, h (P.point c 0) = P'.point c 0) ∧ (h '' ·) '' P.arcs = P'.arcs

/-- Planar isotopy: an isotopy of the plane carries one picture onto the other. -/
def Isotopic : Prop := ∃ h, P.IsIsotopy P' h

end Pictures

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The closed arcs and the regions of the picture `P`, numbered by `L` and `R`, are those of the
record `c`.  The conditions are, in this order: an arc of `P` joins every marked point to its
partner; `L` numbers the closed arcs and `R` the regions; the region of a marked point is next to it
on its circle, on the side from which the circles are run through, counterclockwise around the holes
and clockwise along the outer circle; the region at a base point contains it; and the two sides of a
closed arc are the regions that touch it. -/
structure IsNumbering (P : ArcPicture ι ks k) (c : PlanarArcCode ι ks k)
    (L : Fin c.toArcDiagram.loops → Set ℂ) (R : Fin c.regions → Set ℂ) : Prop where
  pair : ∀ x, ∃ A ∈ P.arcs, Jordan.IsArc A (P.mark x) (P.mark (c.toArcDiagram.pair x))
  closed_arcs : BijOn L univ {A ∈ P.arcs | Jordan.IsJordanCurve A}
  regions : BijOn R univ P.regions
  region_outer : ∀ q, ∀ᶠ θ in 𝓝[>] P.angle (Sum.inl q),
    P.point none θ ∈ R (c.region (Sum.inl q))
  region_hole : ∀ y, ∀ᶠ θ in 𝓝[<] P.angle (Sum.inr y),
    P.point (some y.1) θ ∈ R (c.region (Sum.inr y))
  base : ∀ i, P.point i 0 ∈ R (c.base i)
  sides : ∀ l r, r ∈ c.sides l ↔ (L l ∩ closure (R r)).Nonempty

/-- The record `c` is a record of the picture `P`. -/
def IsRecord (P : ArcPicture ι ks k) (c : PlanarArcCode ι ks k) : Prop :=
  ∃ L R, P.IsNumbering c L R

end ArcPicture

end BarNatan
