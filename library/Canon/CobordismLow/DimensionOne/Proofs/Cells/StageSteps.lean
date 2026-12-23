import Canon.CobordismLow.DimensionOne.Proofs.Cells.BaseClosure
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Inner
import Canon.CobordismLow.DimensionOne.Proofs.Cells.OuterClass

/-!
# The step at each stage

Every stage of a component is at most that of a cap or is `(n, c + 1, a)` with `2 ≤ n` and
`a ≤ c + 1`.  A stage that no component has adds no families; the others are inner stages
(`a ≤ c`) or outer ones (`a = c + 1`).

## Main results

* `CobordismLow.DimensionOne.Lists.stage_cases`: the stages of components.
* `CobordismLow.DimensionOne.Cells.exists_stage_or_isLocal`: stages without components.
* `CobordismLow.DimensionOne.Cells.mem_innerClass_of_shapes`: inner classes and shapes.
* `CobordismLow.DimensionOne.Cells.mem_innerClass_of_pull_labels`,
  `mem_outerClass_of_pull_labels`: the classes at a stage and merging of labels.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne

open Local

namespace Lists

variable {α : Type*} {k : ℕ}

/-- The stage of a parent has at least two turns, one slab and a first slab among the slabs. -/
theorem wordStage_of_isParentWord {p : Bool × List ℕ} (hp : IsParentWord p) :
    ∃ n c a, 2 ≤ n ∧ a ≤ c + 1 ∧ wordStage p.1 p.2 = mkStage n (c + 1) a := by
  obtain ⟨up, _ | ⟨x, r⟩⟩ := p
  · exact hp.elim
  obtain ⟨rfl, hx, hr⟩ := hp
  have hpos : 0 < (x :: r).toFinset.card := Finset.card_pos.2 ⟨x, by simp⟩
  obtain ⟨c, hc⟩ : ∃ c, (x :: r).toFinset.card = c + 1 :=
    ⟨(x :: r).toFinset.card - 1, by omega⟩
  refine ⟨r.length + 1, c, rank (x :: r) x, by have := List.length_pos_iff.2 hr; omega,
    hc ▸ (rank_mem (List.mem_cons_self ..)).2, ?_⟩
  simp only [wordStage, if_true, if_neg hx, hc]

/-- A component has at most the stage of a cap, or a stage with at least two turns. -/
theorem stage_cases {l : List (Crossing k α)} (hl : IsList l) :
    stage l ≤ mkStage 1 1 1 ∨
      ∃ n c a, 2 ≤ n ∧ a ≤ c + 1 ∧ stage l = mkStage n (c + 1) a := by
  have hw : wordStage (core l).1 (core l).2 = stage l :=
    wordStage_map (rank_mono _) (injOn_rank _) _
  rcases core_cases (isCoreWord_core hl) with ⟨-, h⟩ | ⟨-, h⟩ | h | ⟨h₁, h₂, h₃⟩
  · rw [← hw, h]
    exact Or.inl (mkStage_zero_le _)
  · rw [← hw, h]
    exact Or.inl (le_of_eq (by simp [wordStage, rank, Finset.filter_singleton]))
  · rw [← hw]
    exact Or.inr (wordStage_of_isParentWord h)
  · have e := (childWord_spec h₂ h₁).2.2.2.2
    rw [h₃, hw] at e
    rw [e]
    exact Or.inr (wordStage_of_isParentWord h₁)

end Lists

namespace Cells

open Lists

variable {m m' k n c a : ℕ}

/-- A stage that no component has adds no families. -/
theorem exists_stage_or_isLocal (σ : Stage) :
    (∃ (k : ℕ) (l : List (Pt k)), IsList l ∧ stage l = σ) ∨
      IsLocal (Sub.homOfLE (FamilyClass.sub_mono (stageBelow_le_stageUpTo σ))) := by
  by_cases h : ∃ (k : ℕ) (l : List (Pt k)), IsList l ∧ stage l = σ
  · exact Or.inl h
  · exact Or.inr (FamilyClass.isLocal_homOfLE_of_le (stageBelow_le_stageUpTo σ)
      fun _ k F hF i l hl ↦
      LowerSet.mem_Iio_iff.2 ((LowerSet.mem_Iic_iff.1 (hF i l hl)).lt_of_ne
        fun e ↦ h ⟨k, l, F.isList i l hl, e⟩))

/-- A family of at most one component up to an inner stage lies in its class. -/
theorem mem_innerClass_of_size_le_one (hn : 2 ≤ n) (ha : a ≤ c) {F : Family m k}
    (h : F.size ≤ 1) (hF : (stageUpTo (mkStage n (c + 1) a)).Mem F) :
    (innerClass hn ha).Mem F :=
  Or.inr ⟨h, hF⟩

/-- Among families of several components, the class of an inner stage depends only on the shapes
of the components. -/
theorem mem_innerClass_of_shapes (hn : 2 ≤ n) (ha : a ≤ c) {F : Family m k} {G : Family m' k}
    (h : 2 ≤ F.size) (hG : ∀ j, ∀ x ∈ G.lists j, ∃ i, ∃ l ∈ F.lists i, shape l = shape x)
    (hF : (innerClass hn ha).Mem F) : (innerClass hn ha).Mem G :=
  Or.inl (mem_stageClass_of_shapes hG (hF.resolve_right fun h' ↦ by omega))

/-- The components of a family are components of its images under maps of labels that forget no
label. -/
theorem exists_shape_pull_labels {F : Family m k} {φ : Fin m → Option (Fin m')}
    (hφ : ∀ i, φ i ≠ none) :
    ∀ i, ∀ l ∈ F.lists i, ∃ j, ∃ x ∈ (F.pull φ OrderHom.id).lists j, shape x = shape l := by
  intro i l hl
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hφ i)
  exact ⟨j, l, Family.mem_lists_pull.2 ⟨i, hj, l, hl,
    by rw [pieces_id (F.isList i l hl)]; exact List.mem_singleton_self l⟩, rfl⟩

/-- Merging the labels does not lead out of a class of stages. -/
theorem mem_stageClass_of_pull_labels {D : LowerSet Stage} {F : Family m k}
    (φ : Fin m → Option (Fin m')) (hφ : ∀ i, φ i ≠ none)
    (hF : (stageClass D).Mem (F.pull φ OrderHom.id)) : (stageClass D).Mem F :=
  mem_stageClass_of_shapes (exists_shape_pull_labels hφ) hF

/-- Merging the labels of several components does not lead out of an inner class. -/
theorem mem_innerClass_of_pull_labels (hn : 2 ≤ n) (ha : a ≤ c) {F : Family m k}
    (φ : Fin m → Option (Fin m')) (h : 2 ≤ F.size) (hφ : ∀ i, φ i ≠ none)
    (hF : (innerClass hn ha).Mem (F.pull φ OrderHom.id)) : (innerClass hn ha).Mem F :=
  mem_innerClass_of_shapes hn ha (by rwa [Family.size_pull_labels hφ])
    (exists_shape_pull_labels hφ) hF

/-- Merging the labels of several components does not lead out of an outer class. -/
theorem mem_outerClass_of_pull_labels (hn : 2 ≤ n) {F : Family m k}
    (φ : Fin m → Option (Fin m')) (h : 2 ≤ F.size) (hφ : ∀ i, φ i ≠ none)
    (hF : (outerClass n c).Mem (F.pull φ OrderHom.id)) : (outerClass n c).Mem F := by
  by_cases hb : (stageBelow (mkStage n (c + 1) (c + 1))).Mem (F.pull φ OrderHom.id)
  · exact Or.inl (mem_stageClass_of_pull_labels φ hφ hb)
  obtain ⟨hsize, ⟨i, s, hs, hshs⟩, j, x, hx, hxs⟩ :=
    shapes_of_mem_outerClass hF hb (by rwa [Family.size_pull_labels hφ])
  obtain ⟨i₀, -, hs'⟩ := exists_mem_of_mem_merge hs
  obtain ⟨j₀, -, hx'⟩ := exists_mem_of_mem_merge hx
  exact mem_outerClass_of_shapes hn ((Family.size_pull_labels hφ).symm.trans hsize)
    ⟨i₀, s, hs', hshs⟩ ⟨j₀, x, hx', hxs⟩

end Cells

end CobordismLow.DimensionOne
