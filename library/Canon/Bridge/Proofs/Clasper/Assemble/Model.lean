/-
Maps from the star charts to the charts of the other part of the library's graph claspers.
-/
import Canon.Bridge.Proofs.Clasper.Polar.Support
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Oval

/-!
# Maps from star charts to the charts of the other part of the library

A graph clasper of the other part of the library has a chart for each constituent and for each edge, and a
star chart covers a constituent and half of each of its edges.  A `Clasper.StarModel` gives, in
the model spaces alone, maps from star charts into those two kinds of charts which fit together
over the joints and over the boxes where two star charts overlap.

## Main definitions

* `Clasper.starDomain k`: the domain of the star chart of a constituent of kind `k`.
* `Clasper.StarModel`: the maps and their laws.
* `Clasper.StarModel.IsCarrying`: isotopies of the star charts that carry the standard solid tori
  onto what the maps read as hairpins and framing planes.

## Main results

* `Clasper.eq_of_slotRot_eq_slotRot`: boxes of overlap at different slots are disjoint.
* `Clasper.slotRot_stdTube_mem_starDomain`: the standard solid tori lie in the domains.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

open Canon.Clasper (Constituent joint edgeTurn joinMap edgeRegion hairpin framingPlane)

/-- The slot of an end of a constituent. -/
abbrev endSlotOf (k : Constituent) (j : Fin k.numEnds) : Fin 3 := Fin.castLE k.numEnds_le j

/-- The domain of the star chart of a constituent of a given kind. -/
def starDomain : Constituent → Set (ℝ × ℂ)
  | .node => nodeDomain
  | .leaf => leafDomain
  | .diskLeaf => diskLeafDomain

/-- The box of overlap at an end of a constituent. -/
abbrev endBox (k : Constituent) (j : Fin k.numEnds) : Set (ℝ × ℂ) :=
  slotRot (endSlotOf k j) '' stdOverlap

/-- Boxes of overlap at different slots are disjoint. -/
theorem eq_of_slotRot_eq_slotRot {i j : Fin 3} {p q : ℝ × ℂ} (hp : p ∈ stdOverlap)
    (hq : q ∈ stdOverlap) (h : slotRot i p = slotRot j q) : i = j ∧ p = q := by
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, slotRot_injective i h⟩
  exfalso
  obtain ⟨-, hp2, -, -⟩ := hp
  obtain ⟨-, hq2, -, hq4⟩ := hq
  have hd : slotDir i * p.2 = slotDir j * q.2 := congrArg Prod.snd h
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rw [abs_lt] at hq4
  rcases slotDir_eq_mul_of_ne hij with hk | hk <;>
  · rw [hk, mul_assoc] at hd
    have h4 := congrArg Complex.re (mul_left_cancel₀ (slotDir_ne_zero i) hd)
    simp only [Complex.mul_re] at h4
    norm_num at h4 hp2 hq2
    nlinarith [mul_le_mul_of_nonneg_left hq4.2.le hs0, mul_le_mul_of_nonneg_left hq4.1.le hs0]

/-- The standard solid tori at the ends lie in the domain of the star chart. -/
theorem slotRot_stdTube_mem_starDomain (k : Constituent) (j : Fin k.numEnds) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 2) : slotRot (endSlotOf k j) (stdTube (t, w)) ∈ starDomain k := by
  have h := fun x => slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := 1) (nd := 1) (nn := 1)
    x t hw
  cases k with
  | node => exact h (Sum.inr (Sum.inr (0, endSlotOf .node j)))
  | leaf =>
    rw [show endSlotOf .leaf j = 0 from Fin.ext (Nat.lt_one_iff.1 j.isLt)]
    exact h (Sum.inl 0)
  | diskLeaf =>
    rw [show endSlotOf .diskLeaf j = 0 from Fin.ext (Nat.lt_one_iff.1 j.isLt)]
    exact h (Sum.inr (Sum.inl 0))

/-- The reversal of a band carries the joint to itself. -/
theorem joinMap_mem_joint (s : Bool) {r : Canon.UnknotTube.V} (hr : r ∈ joint) :
    joinMap s r ∈ joint := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hr
  refine ⟨?_, ?_, ?_⟩ <;> cases s <;> simp [joinMap] <;> constructor <;> linarith

/-- A model of the star charts in the charts of the other part of the library: maps to
constituent charts on the open sets `body`, and maps of the boxes of overlap to edge
charts, for each edge, given by the kinds of its constituents and the reversals of its joints, and
each of its ends, agreeing on joints and under the symmetries of the band. -/
structure StarModel where
  /-- The part of a star chart that goes to the constituent's chart. -/
  body : Constituent → Set (ℝ × ℂ)
  /-- The map to the constituent's chart. -/
  bodyMap : Constituent → ℝ × ℂ → Canon.UnknotTube.V
  /-- The map to the edge's chart at an end, by the kinds of the constituents at the two ends of
  the edge and the reversals of its two joints. -/
  endMap : (Bool → Constituent × Bool) → Bool → ℝ × ℂ → Canon.UnknotTube.V
  /-- The twist of an edge. -/
  twist : (Bool → Constituent × Bool) → Bool
  isOpen_body : ∀ k, IsOpen (body k)
  body_subset : ∀ k, body k ⊆ starDomain k
  cover : ∀ k, starDomain k ⊆ body k ∪ ⋃ j, endBox k j
  contDiffOn_bodyMap : ∀ k, ContDiffOn ℝ ∞ (bodyMap k) (body k)
  contDiffOn_endMap : ∀ d β, ContDiffOn ℝ ∞ (endMap d β) stdOverlap
  preservesAt_bodyMap : ∀ k, ∀ p ∈ body k,
    stdOr.PreservesAt (Manifold.Orientation.euclidean 3) (bodyMap k) p
  preservesAt_endMap : ∀ d β, ∀ q ∈ stdOverlap,
    stdOr.PreservesAt (Manifold.Orientation.euclidean 3) (endMap d β) q
  injOn_bodyMap : ∀ k, InjOn (bodyMap k) (body k)
  injOn_endMap : ∀ d β, InjOn (endMap d β) stdOverlap
  mapsTo_bodyMap : ∀ k, MapsTo (bodyMap k) (body k) k.region
  mapsTo_endMap : ∀ d β, MapsTo (endMap d β) stdOverlap edgeRegion
  /-- Only points of the box of overlap at an end go to the part of that end's joint that the
  edge's boxes cover. -/
  mem_endBox : ∀ k j, ∀ p ∈ body k, ∀ r ∈ joint, ∀ d β, (d β).1 = k → ∀ β', ∀ q ∈ stdOverlap,
    endMap d β' q = edgeTurn β (joinMap (d β).2 r) → bodyMap k p = k.turn j r → p ∈ endBox k j
  /-- In a box of overlap the two maps agree as the charts do on joints. -/
  agree : ∀ k j, ∀ q ∈ stdOverlap, slotRot (endSlotOf k j) q ∈ body k → ∀ d β, (d β).1 = k →
    ∃ r ∈ joint, bodyMap k (slotRot (endSlotOf k j) q) = k.turn j r ∧
      endMap d β q = edgeTurn β (joinMap (d β).2 r)
  /-- The two ends of an edge meet by the symmetry of the band. -/
  endMap_eq_iff : ∀ d, ∀ q ∈ stdOverlap, ∀ q' ∈ stdOverlap,
    endMap d false q = endMap d true q' ↔ q' = stdFlip (twist d) q

namespace StarModel

variable (m : StarModel)

/-- The point of a star chart reads as a point of `S` in the charts at its end. -/
def ReadsIn (k : Constituent) (j : Fin k.numEnds) (d : Bool → Constituent × Bool) (β : Bool)
    (S : Set Canon.UnknotTube.V) (p : ℝ × ℂ) : Prop :=
  (p ∈ m.body k ∧ m.bodyMap k p ∈ k.turn j '' S) ∨
    ∃ q ∈ stdOverlap, p = slotRot (endSlotOf k j) q ∧ m.endMap d β q ∈ edgeTurn β '' S

/-- Isotopies `ψ`, supported in the support regions of the chart domains, carry at their end the
standard solid tori onto what the model reads as hairpins and, near the cores, as framing
planes. -/
structure IsCarrying (ψ : Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) : Prop where
  support_subset : ∀ k, (ψ k).support ⊆ Polar.supportRegion (starDomain k)
  preserves : ∀ k, ∀ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
    o.Preserves o ((ψ k).diffeo 1)
  core : ∀ k j d β t, (d β).1 = k →
    m.ReadsIn k j d β hairpin ((ψ k).toFun 1 (slotRot (endSlotOf k j) (stdTube (t, 0))))
  body_surj : ∀ k j d β, (d β).1 = k → ∀ r ∈ hairpin,
    (∃ t, (ψ k).toFun 1 (slotRot (endSlotOf k j) (stdTube (t, 0))) ∈ m.body k ∧
      m.bodyMap k ((ψ k).toFun 1 (slotRot (endSlotOf k j) (stdTube (t, 0)))) = k.turn j r) ∨
    (r ∈ joint ∧ ∃ t, ∃ q ∈ stdOverlap,
      (ψ k).toFun 1 (slotRot (endSlotOf k j) (stdTube (t, 0))) = slotRot (endSlotOf k j) q ∧
        m.endMap d β q = edgeTurn β (joinMap (d β).2 r))
  end_surj : ∀ k j d β, (d β).1 = k → ∀ r ∈ hairpin,
    (∃ t, ∃ q ∈ stdOverlap,
      (ψ k).toFun 1 (slotRot (endSlotOf k j) (stdTube (t, 0))) = slotRot (endSlotOf k j) q ∧
        m.endMap d β q = edgeTurn β r) ∨
    (r ∈ joint ∧ ∃ t, (ψ k).toFun 1 (slotRot (endSlotOf k j) (stdTube (t, 0))) ∈ m.body k ∧
      m.bodyMap k ((ψ k).toFun 1 (slotRot (endSlotOf k j) (stdTube (t, 0)))) =
        k.turn j (joinMap (d β).2 r))
  plane : ∀ k j d β t, (d β).1 = k → ∀ᶠ a : ℝ in nhds 0,
    m.ReadsIn k j d β framingPlane
      ((ψ k).toFun 1 (slotRot (endSlotOf k j) (stdTube (t, (a : ℂ)))))

end StarModel

end Clasper
