/-
The bands at the slots of a node and its contents seen from the root.
-/
import Canon.Lemmas.Clasper.HexSurgery
import Canon.Lemmas.Clasper.RootedSlab.NodeSqueeze
import Canon.Lemmas.Clasper.TreeSurgery.PlaceSystem
import Canon.Lemmas.Clasper.TurnOver

/-!
# The regions at a node

The bands at the slots of a node are apart, and the contents of the node at its three slots, seen
from the root through the flip of either kind, lie in the contents of the node in the coordinates
of the root.

## Main definitions and results

* `Clasper.RootedSlab.slotContent`: what a node carries at a slot, in its own coordinates.
* `Clasper.RootedSlab.eq_of_slotDir_mul_band`: the bands are apart.
* `Clasper.RootedSlab.flip_mem_nodeContent`: the contents seen from the root.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.RootedSlab

/-- In the coordinates of a node, the disc at slot `0` and the discs with their bands at the
other slots. -/
def slotContent : Set ℂ :=
  closedBall (1 : ℂ) (21 / 10) ∪
    ⋃ k ∈ ({1, 2} : Set (Fin 3)), (fun v => slotDir k * v) '' (closedBall 1 (21 / 10) ∪ band)

/-- The contents of a node in the coordinates of the root are the flipped contents. -/
theorem mem_nodeContent_iff {z : ℂ} : z ∈ nodeContent ↔ 26 / 5 - z ∈ slotContent := Iff.rfl

/-- The band turned to another slot stays short of `6/5`. -/
theorem re_slotDir_mul_lt {k : Fin 3} (hk : k ≠ 0) {ζ : ℂ} (h : ζ ∈ band) :
    (slotDir k * ζ).re < 6 / 5 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : Real.sqrt 3 ≤ 1733 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  obtain ⟨b4, b5⟩ := abs_lt.1 h3
  have hk' : k = 1 ∨ k = 2 := by revert hk; revert k; decide
  rw [slotDir_eq_cases]
  rcases hk' with rfl | rfl
  · simp only [Complex.mul_re, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · simp only [Complex.mul_re, Matrix.cons_val]
    nlinarith

/-- The bands at different slots are apart. -/
theorem eq_of_slotDir_mul_band {j k : Fin 3} {a b : ℂ} (ha : a ∈ band) (hb : b ∈ band)
    (h : slotDir j * a = slotDir k * b) : j = k := by
  by_contra hne
  have e : b = slotDir (j - k) * a := by
    have h0 : slotDir k ≠ 0 := fun h0 => by simpa [h0] using norm_slotDir k
    refine mul_left_cancel₀ h0 ?_
    rw [← mul_assoc, ← slotDir_add, add_sub_cancel, h]
  have := re_slotDir_mul_lt (sub_ne_zero.2 hne) ha
  rw [← e] at this
  linarith [hb.1]

/-- A point of the cylinder of an end or over the band lies in the overlap box of no other
slot. -/
theorem slot_eq_of_mem_overlap {p q : ℝ × ℂ} (hp : p ∈ TreeSurgery.endCylinder ∨ p.2 ∈ band)
    (hq : q ∈ stdOverlap) {j k : Fin 3} (h : slotRot j p = slotRot k q) : j = k := by
  rcases hp with hp | hp
  · exact TreeSurgery.PlaceSystem.slot_eq_of_endCylinder hp hq h
  · exact eq_of_slotDir_mul_band hp ⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩ (congrArg Prod.snd h)

/-- The plane coordinate of a flip depends only on the plane coordinate. -/
theorem stdFlip_snd (b : Bool) (p : ℝ × ℂ) : (stdFlip b p).2 = (stdFlip b (0, p.2)).2 := by
  cases b <;> rfl

/-- Flips keep the absolute value of the height. -/
theorem abs_stdFlip_fst (b : Bool) (p : ℝ × ℂ) : |(stdFlip b p).1| = |p.1| := by
  cases b <;> simp [stdFlip]

/-- Conjugation keeps the disc and the band of a slot. -/
theorem conj_mem_disc_union_band {v : ℂ} (h : v ∈ closedBall (1 : ℂ) (21 / 10) ∪ band) :
    (starRingEnd ℂ) v ∈ closedBall (1 : ℂ) (21 / 10) ∪ band := by
  rcases h with h | ⟨h1, h2, h3⟩
  · left
    rw [mem_closedBall, dist_eq_norm] at h ⊢
    rwa [show (starRingEnd ℂ) v - 1 = (starRingEnd ℂ) (v - 1) by simp, RCLike.norm_conj]
  · exact Or.inr ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- Conjugation keeps the contents of a node. -/
theorem conj_mem_slotContent {v : ℂ} (h : v ∈ slotContent) :
    (starRingEnd ℂ) v ∈ slotContent := by
  rcases h with h | h
  · left
    rw [mem_closedBall, dist_eq_norm] at h ⊢
    rwa [show (starRingEnd ℂ) v - 1 = (starRingEnd ℂ) (v - 1) by simp, RCLike.norm_conj]
  · obtain ⟨k, hk, u, hu, rfl⟩ := mem_iUnion₂.1 h
    refine Or.inr (mem_iUnion₂.2 ⟨-k, ?_, (starRingEnd ℂ) u, conj_mem_disc_union_band hu, ?_⟩)
    · rcases hk with rfl | rfl
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)
    · rw [map_mul, conj_slotDir]

/-- **The contents of a node seen from the root.** -/
theorem flip_mem_nodeContent (b : Bool) {u : ℂ} (hu : u ∈ slotContent) :
    (stdFlip b (0, u)).2 ∈ nodeContent := by
  rw [mem_nodeContent_iff]
  cases b
  · show 26 / 5 - (26 / 5 - u) ∈ slotContent
    rwa [sub_sub_cancel]
  · show 26 / 5 - (26 / 5 - (starRingEnd ℂ) u) ∈ slotContent
    rw [sub_sub_cancel]
    exact conj_mem_slotContent hu

/-- The contents of a node lie in its domain, in every height less than `1`. -/
theorem mem_nodeDomain_of_mem_slotContent {u : ℂ} (hu : u ∈ slotContent) :
    ((0 : ℝ), u) ∈ nodeDomain := by
  have hball : ∀ v ∈ closedBall (1 : ℂ) (21 / 10), ((0 : ℝ), v) ∈ diskLeafDomain := fun v hv =>
    TreeSurgery.endCylinder_subset_diskLeafDomain
      ⟨by norm_num, by simpa [dist_eq_norm] using hv⟩
  rcases hu with hu | hu
  · have h := slotRot_mem_nodeDomain_of_mem_diskLeafDomain 0 (hball u hu)
    rwa [slotRot_zero] at h
  · obtain ⟨k, -, v, hv, rfl⟩ := mem_iUnion₂.1 hu
    refine slotRot_mem_nodeDomain_of_mem_diskLeafDomain k (q := ((0 : ℝ), v)) ?_
    rcases hv with hv | ⟨h1, h2, h3⟩
    · exact hball v hv
    · exact Or.inr ⟨by norm_num, show 0 < v.re by linarith, h2, h3⟩

/-- The contents of a node lie in its plane. -/
theorem nodeContent_subset_nodePlane : nodeContent ⊆ nodePlane := fun _ hz =>
  mem_nodeDomain_of_mem_slotContent (mem_nodeContent_iff.1 hz)

/-- Membership in the domain of a node depends on the height only through its being small. -/
theorem mem_nodeDomain_of_plane {h : ℝ} (hh : |h| < 1) {u : ℂ} (hu : ((0 : ℝ), u) ∈ nodeDomain) :
    (h, u) ∈ nodeDomain := by
  rcases hu with ⟨-, hu⟩ | hu
  · exact Or.inl ⟨hh, hu⟩
  · obtain ⟨k, ⟨h0, v⟩, ⟨-, h2, h3, h4⟩, e⟩ := mem_iUnion.1 hu
    have e' : slotDir k * v = u := congrArg Prod.snd e
    exact Or.inr (mem_iUnion.2 ⟨k, (h, v), ⟨hh, h2, h3, h4⟩, e' ▸ rfl⟩)

end Clasper.RootedSlab
