/-
Two new edges attached at a free place of a tree of places.
-/
import Canon.Lemmas.Clasper.TreeSurgery.EdgeFinger

/-!
# Branches of a tree of places

A tree of places grows by two edges at a place which is alone at its constituent.  This file
records which regions of the new edges avoid which regions of the old tree and of each other, and
what the maps of the new edges do to allowed points.

## Main results

* `Clasper.TreeSurgery.PlaceSystem.IsBranch`: the setting.
* `Clasper.TreeSurgery.PlaceSystem.IsBranch.apply_apply`: the two maps on allowed points.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.TreeSurgery.PlaceSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι V : Type*} (S : PlaceSystem o ι V)

/-- Two places at the constituent of a free place `y₀` whose edges lead to new constituents. -/
structure IsBranch (C : Set ι) (y₀ y₁ y₂ : ι) : Prop where
  /-- The old place is free. -/
  free : S.IsFree C y₀
  /-- The first new place is at its constituent. -/
  con₁ : S.con y₁ = S.con y₀
  /-- The second new place is at its constituent. -/
  con₂ : S.con y₂ = S.con y₀
  /-- The first new place is new. -/
  ne₁ : y₁ ≠ y₀
  /-- The second new place is new. -/
  ne₂ : y₂ ≠ y₀
  /-- The new places differ. -/
  ne₁₂ : y₁ ≠ y₂
  /-- The far constituent of the first edge is new. -/
  far₁ : ∀ y ∈ C, S.con y ≠ S.con (S.partner y₁)
  /-- The far constituent of the second edge is new. -/
  far₂ : ∀ y ∈ C, S.con y ≠ S.con (S.partner y₂)

/-- The tree grown by a branch. -/
def grown (C : Set ι) (y₁ y₂ : ι) : Set ι := C ∪ {y₁, S.partner y₁, y₂, S.partner y₂}

variable {S} {C : Set ι} {y₀ y₁ y₂ : ι}

namespace IsBranch

variable (h : S.IsBranch C y₀ y₁ y₂)
include h

/-- The two new edges can be exchanged. -/
theorem swap : S.IsBranch C y₀ y₂ y₁ :=
  ⟨h.free, h.con₂, h.con₁, h.ne₂, h.ne₁, h.ne₁₂.symm, h.far₂, h.far₁⟩

omit h in
/-- The grown tree does not depend on the order of the new edges. -/
theorem grown_comm (S : PlaceSystem o ι V) (C : Set ι) (y₁ y₂ : ι) :
    S.grown C y₁ y₂ = S.grown C y₂ y₁ := by
  ext z
  simp only [grown, mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

/-- The new places are not in the old tree. -/
theorem notMem : y₁ ∉ C ∧ S.partner y₁ ∉ C :=
  ⟨fun hy => h.ne₁ (h.free.2 y₁ hy h.con₁), fun hy => h.far₁ _ hy rfl⟩

/-- The old tree and the new places lie in the grown one. -/
theorem mem_grown : C ⊆ S.grown C y₁ y₂ ∧ y₀ ∈ S.grown C y₁ y₂ ∧ y₁ ∈ S.grown C y₁ y₂ ∧
    S.partner y₁ ∈ S.grown C y₁ y₂ :=
  ⟨subset_union_left, Or.inl h.free.1, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩

/-- The far constituents of the two edges differ. -/
theorem con_partner_ne₁₂ : S.con (S.partner y₁) ≠ S.con (S.partner y₂) := fun e =>
  h.ne₁₂ (S.eq_of_con_eq (h.con₁.trans h.con₂.symm) e)

/-- At the branching constituent no place of the grown tree is free. -/
theorem not_isFree : ¬ S.IsFree (S.grown C y₁ y₂) y₀ ∧ ¬ S.IsFree (S.grown C y₁ y₂) y₁ :=
  ⟨fun hf => h.ne₁ (hf.2 _ h.mem_grown.2.2.1 h.con₁),
    fun hf => h.ne₁ (hf.2 _ h.mem_grown.2.1 h.con₁.symm).symm⟩

/-- A free place of the grown tree is a new far end or another free place of the old tree. -/
theorem isFree_cases {x : ι} (hx : S.IsFree (S.grown C y₁ y₂) x) :
    x = S.partner y₁ ∨ x = S.partner y₂ ∨ (x ≠ y₀ ∧ S.IsFree C x) := by
  rcases hx.1 with hC | hC
  · exact Or.inr (Or.inr ⟨fun e => h.not_isFree.1 (e ▸ hx), hx.mono S h.mem_grown.1 hC⟩)
  · simp only [mem_insert_iff, mem_singleton_iff] at hC
    rcases hC with e | e | e | e
    · exact absurd (e ▸ hx) h.not_isFree.2
    · exact Or.inl e
    · exact absurd (grown_comm S C y₁ y₂ ▸ e ▸ hx) h.swap.not_isFree.2
    · exact Or.inr (Or.inl e)

/-- The tube of a new place and the cylinder at the far end of its edge meet neither the avoided
set of the old tree nor the cylinder of another of its free places. -/
theorem disjoint_new {x : ι} (hx : x ∈ C) (hx₀ : x ≠ y₀) :
    Disjoint (S.chart y₁ '' tubeRegion ∪ S.chart (S.partner y₁) '' endCylinder)
      (S.forb C ∪ S.chart x '' endCylinder) := by
  have hfar : ∀ w ∈ C, Disjoint (S.chart (S.partner y₁) '' endCylinder)
      (S.chart w '' endCylinder) := fun w hw => by
    refine S.disjoint_endCylinder (h.far₁ w hw).symm ?_
    rw [S.partner_partner]
    exact fun e => h.notMem.1 (e ▸ hw)
  have hnear : ∀ w ∈ C, w ≠ y₀ → Disjoint (S.chart y₁ '' tubeRegion)
      (S.chart w '' endCylinder) := fun w hw hw₀ => by
    refine Disjoint.mono_left
      (image_mono (tubeRegion_subset_innerCylinder.trans innerCylinder_subset)) ?_
    refine S.disjoint_endCylinder (fun e => hw₀ ?_) fun e => h.notMem.2 (e ▸ hw)
    exact h.free.2 w hw (e.symm.trans h.con₁)
  refine Disjoint.union_right ?_ (Disjoint.union_left (hnear x hx hx₀) (hfar x hx))
  rw [forb, disjoint_iUnion₂_right]
  intro w hw
  refine Disjoint.union_left ?_
    ((hfar w hw).mono_right (image_mono (S.forbAt_subset C w)))
  by_cases hw₀ : w = y₀
  · subst hw₀
    rw [forbAt, if_pos h.free, image_union]
    exact ((S.disjoint_lens h.con₁.symm h.ne₁.symm).symm.mono_left
      (image_mono (tubeRegion_subset_innerCylinder.trans innerCylinder_subset))).union_right
      (S.disjoint_tubeRegion h.con₁ h.ne₁)
  · exact (hnear w hw hw₀).mono_right (image_mono (S.forbAt_subset C w))

/-- The inner cylinders of a new edge meet the avoided set of the old tree only in the tube at
the branching place. -/
theorem disjoint_inner {K : Set M}
    (hK : K ⊆ S.chart y₁ '' innerCylinder ∪ S.chart (S.partner y₁) '' innerCylinder)
    (hK₀ : Disjoint K (S.chart y₀ '' tubeRegion)) : Disjoint K (S.forb C) := by
  rw [forb, disjoint_iUnion₂_right]
  intro w hw
  have hK' : K ⊆ S.chart y₁ '' endCylinder ∪ S.chart (S.partner y₁) '' endCylinder :=
    hK.trans (union_subset_union (image_mono innerCylinder_subset)
      (image_mono innerCylinder_subset))
  have hfar : Disjoint (S.chart (S.partner y₁) '' endCylinder)
      (S.chart w '' endCylinder) := by
    refine S.disjoint_endCylinder (h.far₁ w hw).symm ?_
    rw [S.partner_partner]
    exact fun e => h.notMem.1 (e ▸ hw)
  by_cases hw₀ : w = y₀
  · subst hw₀
    rw [forbAt, if_pos h.free, image_union]
    refine Disjoint.union_right (Disjoint.mono_left hK' ?_) hK₀
    exact ((S.disjoint_lens h.con₁.symm h.ne₁.symm).symm).union_left
      (hfar.mono_right (image_mono inter_subset_left))
  · refine Disjoint.mono hK' (image_mono (S.forbAt_subset C w)) (Disjoint.union_left ?_ hfar)
    exact S.disjoint_endCylinder (fun e => hw₀ (h.free.2 w hw (e.symm.trans h.con₁)))
      fun e => h.notMem.2 (e ▸ hw)

/-- The regions in which the two new edges act are disjoint. -/
theorem disjoint_edges : Disjoint (S.chart y₁ '' tubeRegion ∪
    S.chart (S.partner y₁) '' endCylinder)
    (S.chart y₂ '' tubeRegion ∪ S.chart (S.partner y₂) '' endCylinder) := by
  have e12 : S.con y₁ = S.con y₂ := h.con₁.trans h.con₂.symm
  have e1 : Disjoint (S.chart y₁ '' endCylinder) (S.chart (S.partner y₂) '' endCylinder) :=
    S.disjoint_endCylinder (e12 ▸ (S.con_partner_ne y₂).symm) fun e => h.ne₁₂
      (by rw [← S.partner_partner y₁, ← e, S.partner_partner])
  have e2 : Disjoint (S.chart (S.partner y₁) '' endCylinder) (S.chart y₂ '' endCylinder) :=
    S.disjoint_endCylinder (e12 ▸ S.con_partner_ne y₁) fun e => h.ne₁₂
      (by rw [e, S.partner_partner])
  have e3 : Disjoint (S.chart (S.partner y₁) '' endCylinder)
      (S.chart (S.partner y₂) '' endCylinder) :=
    S.disjoint_endCylinder h.con_partner_ne₁₂ fun e => S.con_partner_ne y₂
      (by rw [e, S.partner_partner]; exact e12)
  have hT : tubeRegion ⊆ endCylinder := tubeRegion_subset_innerCylinder.trans innerCylinder_subset
  exact ((S.disjoint_tubeRegion e12 h.ne₁₂).union_right
    (e1.mono_left (image_mono hT))).union_left ((e2.mono_right (image_mono hT)).union_right e3)

/-- The cylinders of one new edge meet those of the other only at the branching constituent. -/
theorem inter_subset :
    (S.chart y₁ '' innerCylinder ∪ S.chart (S.partner y₁) '' innerCylinder) ∩
      (S.chart y₂ '' innerCylinder ∪ S.chart (S.partner y₂) '' innerCylinder) ⊆
    S.chart y₁ '' innerCylinder ∩ S.chart y₂ '' innerCylinder := by
  have e12 : S.con y₁ = S.con y₂ := h.con₁.trans h.con₂.symm
  have hB := image_mono (f := S.chart y₁) innerCylinder_subset
  rintro p ⟨h1 | h1, h2 | h2⟩
  · exact ⟨h1, h2⟩
  · exact absurd (image_mono innerCylinder_subset h2) (disjoint_left.1
      (S.disjoint_endCylinder (e12 ▸ (S.con_partner_ne y₂).symm) fun e => h.ne₁₂
        (by rw [← S.partner_partner y₁, ← e, S.partner_partner])) (hB h1))
  · exact absurd (image_mono innerCylinder_subset h2) (disjoint_left.1
      (S.disjoint_endCylinder (e12 ▸ S.con_partner_ne y₁) fun e => h.ne₁₂
        (by rw [e, S.partner_partner])) (image_mono innerCylinder_subset h1))
  · exact absurd (image_mono innerCylinder_subset h2) (disjoint_left.1
      (S.disjoint_endCylinder h.con_partner_ne₁₂ fun e => S.con_partner_ne y₂
        (by rw [e, S.partner_partner]; exact e12)) (image_mono innerCylinder_subset h1))

/-- An allowed point of the grown tree avoids the cylinder of a new place and the tube at the far
end of its edge. -/
theorem allowed {p : M} (hp : p ∉ S.forb (S.grown C y₁ y₂)) :
    p ∉ S.chart y₁ '' endCylinder ∧ p ∉ S.chart (S.partner y₁) '' tubeRegion := by
  refine ⟨fun hm => hp (mem_iUnion₂.2 ⟨y₁, h.mem_grown.2.2.1, ?_⟩), fun hm =>
    hp (mem_iUnion₂.2 ⟨_, h.mem_grown.2.2.2, image_mono (S.tubeRegion_subset_forbAt _ _) hm⟩)⟩
  rwa [S.forbAt_of_not_isFree h.not_isFree.2]

/-- An allowed point of the grown tree avoids the cylinder of the branching place. -/
theorem allowed₀ {p : M} (hp : p ∉ S.forb (S.grown C y₁ y₂)) :
    p ∉ S.chart y₀ '' endCylinder := fun hm => by
  refine hp (mem_iUnion₂.2 ⟨y₀, h.mem_grown.2.1, ?_⟩)
  rwa [S.forbAt_of_not_isFree h.not_isFree.1]

/-- Off the cylinder at the far end of its edge the map of a new edge fixes allowed points. -/
theorem apply_eq_self {f₁ : M → M} (hf₁ : S.IsEdgeMap y₁ f₁) {p : M}
    (hp : p ∉ S.forb (S.grown C y₁ y₂))
    (hpz : p ∉ S.chart (S.partner y₁) '' endCylinder) : f₁ p = p :=
  hf₁.apply_of_notMem
    (fun hm => (h.allowed hp).1
      (image_mono (tubeRegion_subset_innerCylinder.trans innerCylinder_subset) hm))
    fun hm => hpz (image_mono edgeCylinder_subset hm)

/-- A moved allowed point stays in the region of its edge. -/
theorem apply_mem {f₁ : M → M} (hf₁ : S.IsEdgeMap y₁ f₁) {p : M}
    (hp : p ∉ S.forb (S.grown C y₁ y₂)) :
    f₁ p = p ∨ f₁ p ∈ S.chart y₁ '' tubeRegion ∪ S.chart (S.partner y₁) '' endCylinder :=
  (hf₁.apply_mem (fun hm => (h.allowed hp).1
      (image_mono (tubeRegion_subset_innerCylinder.trans innerCylinder_subset) hm))
    (h.allowed hp).2).imp_right fun hm => union_subset_union_right _
      (image_mono edgeCylinder_subset) hm

/-- **The two new maps on allowed points.**  In the cylinder at the far end of the second edge
only the second map acts, elsewhere only the first. -/
theorem apply_apply {f₁ f₂ : M → M} (hf₁ : S.IsEdgeMap y₁ f₁) (hf₂ : S.IsEdgeMap y₂ f₂) {p : M}
    (hp : p ∉ S.forb (S.grown C y₁ y₂)) :
    (p ∈ S.chart (S.partner y₂) '' endCylinder → f₁ p = p) ∧
      (p ∉ S.chart (S.partner y₂) '' endCylinder → f₂ (f₁ p) = f₁ p) := by
  have hp' : p ∉ S.forb (S.grown C y₂ y₁) := grown_comm S C y₁ y₂ ▸ hp
  refine ⟨fun hz => h.apply_eq_self hf₁ hp fun hz₁ => ?_, fun hz => ?_⟩
  · exact disjoint_left.1 h.disjoint_edges (Or.inr hz₁) (Or.inr hz)
  · rcases h.apply_mem hf₁ hp with e | e
    · rw [e, h.swap.apply_eq_self hf₂ hp' hz]
    · exact hf₂.apply_of_notMem (fun hm => disjoint_left.1 h.disjoint_edges e (Or.inl hm))
        fun hm => disjoint_left.1 h.disjoint_edges e
          (Or.inr (image_mono edgeCylinder_subset hm))

end IsBranch

end Clasper.TreeSurgery.PlaceSystem
