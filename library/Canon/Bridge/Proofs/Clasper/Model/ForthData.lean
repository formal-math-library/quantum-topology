/-
Maps from the models of the other part of the library into the domains of star charts.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Atlas
import Canon.Bridge.Proofs.Clasper.Polar.Signs
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Other.Proofs.FiniteType.Clasper.Basic

/-!
# Maps from the clasper models into the domains of star charts

A clasper with an atlas of star charts gives a clasper of the other part of the library once there are maps
from the models of that library into the chart domains which agree on the joints, take the
hairpins to polar curves and the framing planes to polar surfaces along them.  These properties
are collected in `Clasper.ForthModel`, which is about the models alone.

## Main definitions

* `Clasper.constituentEquiv`, `Clasper.placeEquiv`: the numbering.
* `Clasper.endFlip`: the change from the coordinates at the first end of an edge.
* `Clasper.ForthModel`: the data in the models.
-/

open Set Function Module Real Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

open Canon.Clasper (Constituent)

/-- The change from the coordinates at the first end of a band to those at the end `b`, for a band
with twist `tw`. -/
def endFlip (b tw : Bool) : ℝ × ℂ → ℝ × ℂ := cond b (stdFlip tw) id

/-- Maps from the models of the constituents and of the edge into the domains of star charts,
defined near the regions, with the curves and surfaces into which they take hairpins and framing
planes, in the polar coordinates of the slots. -/
structure ForthModel where
  /-- The map at a constituent. -/
  chart : Constituent → EuclideanSpace ℝ (Fin 3) → ℝ × ℂ
  /-- Where it is defined. -/
  source : Constituent → Set (EuclideanSpace ℝ (Fin 3))
  /-- The map at an edge, by its twist, in the coordinates of its first end. -/
  edge : Bool → EuclideanSpace ℝ (Fin 3) → ℝ × ℂ
  /-- Where it is defined. -/
  edgeSource : Set (EuclideanSpace ℝ (Fin 3))
  /-- The radius of the image of a hairpin. -/
  radius : Constituent → ℝ → ℝ
  /-- The height of the image of a framing plane over the given distance from the image of the
  hairpin. -/
  height : Constituent → ℝ → ℝ → ℝ
  /-- The vertical projection at a disk-leaf. -/
  leafPlane : ℝ × ℝ → ℂ
  isOpen_source : ∀ k, IsOpen (source k)
  region_subset : ∀ k, k.region ⊆ source k
  mapsTo_chart : ∀ k, MapsTo (chart k) (source k) (starDomain k)
  contDiffOn_chart : ∀ k, ContDiffOn ℝ ∞ (chart k) (source k)
  injOn_chart : ∀ k, InjOn (chart k) (source k)
  preservesAt_chart : ∀ k, ∀ p ∈ source k, (Manifold.Orientation.euclidean 3).PreservesAt
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) (chart k) p
  /-- The map at a constituent stays in the near halves of the boxes of the bands. -/
  re_lt : ∀ k, ∀ p ∈ source k, ∀ (j : Fin 3), ∀ q ∈ stdOverlap, chart k p = slotRot j q →
    q.2.re < 13 / 5
  isOpen_edgeSource : IsOpen edgeSource
  edgeRegion_subset : Canon.Clasper.edgeRegion ⊆ edgeSource
  mapsTo_edge : ∀ tw, MapsTo (edge tw) edgeSource stdOverlap
  contDiffOn_edge : ∀ tw, ContDiffOn ℝ ∞ (edge tw) edgeSource
  injOn_edge : ∀ tw, InjOn (edge tw) edgeSource
  preservesAt_edge : ∀ tw, ∀ p ∈ edgeSource, (Manifold.Orientation.euclidean 3).PreservesAt
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) (edge tw) p
  /-- The maps agree on the joints. -/
  joined : ∀ (k : Constituent) (j : Fin k.numEnds) (b tw : Bool), ∃ s, ∀ p ∈ Canon.Clasper.joint,
    chart k (k.turn j p) = slotRot (endSlotOf k j)
      (endFlip b tw (edge tw (Canon.Clasper.edgeTurn b (Canon.Clasper.joinMap s p))))
  /-- Apart from the joints the images of the regions are disjoint. -/
  mem_joint : ∀ (k : Constituent) (j : Fin k.numEnds) (b tw : Bool), ∀ p ∈ k.region,
    ∀ r ∈ Canon.Clasper.edgeRegion, chart k p = slotRot (endSlotOf k j) (endFlip b tw (edge tw r)) →
      p ∈ k.turn j '' Canon.Clasper.joint
  /-- The vertical lines of a disk-leaf are vertical. -/
  vertical : ∀ p ∈ Canon.Clasper.slab, (chart .diskLeaf p).2 = leafPlane (p 0, p 1)
  injOn_leafPlane : InjOn leafPlane (Icc (-3) 6 ×ˢ Icc (-2) 2)
  ball_subset : ball (0 : ℂ) (1 / 2) ⊆ leafPlane '' (Ioo (-1 / 2) 4 ×ˢ Ioo (-1 / 2) (1 / 2))
  contDiff_radius : ∀ k, ContDiff ℝ ∞ (radius k)
  periodic_radius : ∀ k, Periodic (radius k) (2 * π)
  contDiff_height : ∀ k, ContDiff ℝ ∞ (uncurry (height k))
  periodic_height : ∀ k a, Periodic (fun φ => height k φ a) (2 * π)
  radius_band : ∀ k φ, 9 / 10 ≤ cos φ →
    radius k φ = Polar.coreRadius φ ∧ height k φ 0 = Polar.coreHeight φ
  radius_bounds : ∀ k φ, 1 / 2 < radius k φ ∧ radius k φ ≤ Polar.radiusBound φ ∧ |height k φ 0| < 1
  node_sep : ∀ φ,
    (Polar.auxHeight φ = Polar.auxHeight (φ - 2 * π / 3) →
      radius .node φ < radius .node (φ - 2 * π / 3)) ∧
    (radius .node φ = radius .node (φ - 2 * π / 3) →
      0 < (Polar.auxHeight φ - Polar.auxHeight (φ - 2 * π / 3)) *
        (height .node φ 0 - height .node (φ - 2 * π / 3) 0))
  /-- The hairpin of half an edge goes onto the polar curve. -/
  core : ∀ (k : Constituent) (j : Fin k.numEnds) (b tw : Bool),
    chart k '' (k.turn j '' Canon.Clasper.hairpin) ∪ slotRot (endSlotOf k j) '' (endFlip b tw ''
        (edge tw '' (Canon.Clasper.edgeTurn b '' Canon.Clasper.hairpin))) =
      range fun φ => slotRot (endSlotOf k j) (Polar.polarPoint φ (radius k φ) (height k φ 0))
  /-- The polar surface near that curve is in the image of the framing plane. -/
  plane : ∀ (k : Constituent) (j : Fin k.numEnds) (b tw : Bool) (φ : ℝ),
    ∀ᶠ x : ℝ × ℝ in 𝓝 (φ, 0),
      slotRot (endSlotOf k j) (Polar.polarPoint x.1 (radius k x.1 + x.2) (height k x.1 x.2)) ∈
        chart k '' (k.turn j '' Canon.Clasper.framingPlane) ∪ slotRot (endSlotOf k j) ''
          (endFlip b tw '' (edge tw '' (Canon.Clasper.edgeTurn b '' Canon.Clasper.framingPlane)))

variable {nl nd nn : ℕ}

variable (nl nd nn) in
/-- The numbering of the constituents: leaves, disk-leaves, nodes. -/
def constituentEquiv : Fin (nl + (nd + nn)) ≃ Fin nl ⊕ Fin nd ⊕ Fin nn :=
  (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv).symm

/-- The place of an end of a constituent. -/
def endPlace (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (j : Fin (kindOf c).numEnds) :
    Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  placeEnd.symm ⟨c, j⟩

@[simp] theorem endConstituent_endPlace (c : Fin nl ⊕ Fin nd ⊕ Fin nn)
    (j : Fin (kindOf c).numEnds) : endConstituent (endPlace c j) = c := by
  rw [endPlace, ← (placeEnd_spec _).1, Equiv.apply_symm_apply]

@[simp] theorem endSlot_endPlace (c : Fin nl ⊕ Fin nd ⊕ Fin nn)
    (j : Fin (kindOf c).numEnds) : endSlot (endPlace c j) = endSlotOf (kindOf c) j := by
  rw [endPlace, ← (placeEnd_spec _).2, Equiv.apply_symm_apply]

/-- Every place is at an end of its constituent. -/
theorem exists_endPlace_eq (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ∃ c j, endPlace c j = x :=
  ⟨_, _, placeEnd.symm_apply_apply x⟩

variable (nl nd nn) in
/-- The ends of the numbered constituents are the places. -/
def placeEquiv : (Σ v, Fin (kindOf (constituentEquiv nl nd nn v)).numEnds) ≃
    Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  Equiv.ofBijective (fun x => endPlace (constituentEquiv nl nd nn x.1) x.2) ⟨by
      rintro ⟨v, i⟩ ⟨w, j⟩ h
      have hc := congrArg endConstituent h
      simp only [endConstituent_endPlace] at hc
      obtain rfl := (constituentEquiv nl nd nn).injective hc
      have hs := congrArg endSlot h
      simp only [endSlot_endPlace] at hs
      obtain rfl := Fin.castLE_injective _ hs
      rfl, fun x => by
      obtain ⟨c, j, rfl⟩ := exists_endPlace_eq x
      obtain ⟨v, rfl⟩ := (constituentEquiv nl nd nn).surjective c
      exact ⟨⟨v, j⟩, rfl⟩⟩

@[simp] theorem placeEquiv_apply
    (x : Σ v, Fin (kindOf (constituentEquiv nl nd nn v)).numEnds) :
    placeEquiv nl nd nn x = endPlace (constituentEquiv nl nd nn x.1) x.2 := rfl

end Clasper
