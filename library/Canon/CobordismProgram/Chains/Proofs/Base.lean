import Canon.CobordismLow.DimensionOne.Proofs.Cells.Components
import Canon.CobordismLow.DimensionOne.Proofs.Lists.BaseShapes
import Canon.CobordismProgram.Chains.Proofs.Closure
import Canon.CobordismProgram.Chains.Proofs.Stages

/-!
# Straight walks and caps

The chains whose components are straight walks and caps are composites of those with one of them:
besides these and the empty list only the two straight walks of a cap cut at the top occur among
pieces, so their classes are local in one another.  The downward walk alone gives the left
adjoint.

## Main definitions

* `CobordismProgram.Chains.fallClass`: no component or one straight walk downwards.
* `CobordismProgram.Chains.baseClass`: one straight walk or cap, or a cap cut at the top.

## Main results

* `CobordismProgram.Chains.isLocal_baseClass`: the base is local in the straight walks and caps.
-/

open CategoryTheory HigherCat
open CobordismLow
open CobordismLow.DimensionOne.Lists

namespace CobordismProgram.Chains

variable {k k' : ℕ}

/-- A part of a pair. -/
theorem infix_pair_cases {α : Type*} {A : List α} {x y : α} (h : A <:+: [x, y]) :
    A = [] ∨ A = [x] ∨ A = [y] ∨ A = [x, y] := by
  simp only [List.infix_cons_iff, List.prefix_cons_iff, List.prefix_nil, List.infix_nil] at h
  rcases h with (rfl | ⟨t, rfl, rfl | ⟨t', rfl, rfl⟩⟩) | (rfl | ⟨t, rfl, rfl⟩) | rfl <;> simp

/-- **The pieces of a cap**: a cap, nothing, or the two straight walks. -/
theorem pieces_cap (θ : Fin (k' + 1) →o Fin (k + 1)) {x : ℕ} (hx : x ≤ k + 1) :
    pieces θ (word k true [x]) = [] ∨
      (∃ y, 1 ≤ y ∧ y ≤ k' ∧ pieces θ (word k true [x]) = [word k' true [y]]) ∨
      pieces θ (word k true [x]) = [word k' true [], word k' false []] := by
  have hle := slabMap_le θ x
  rcases Nat.eq_zero_or_pos (slabMap θ x) with h₀ | h₀
  · refine Or.inl ?_
    rw [pieces_word θ (by simpa using hx)]
    simp [h₀, word, path, expand, finish, startSlab, split, cutAfter]
  rcases Nat.lt_or_ge k' (slabMap θ x) with h₁ | h₁
  swap
  · exact Or.inr (Or.inl ⟨_, h₀, h₁, pieces_word_single θ hx h₀ h₁⟩)
  refine Or.inr (Or.inr ?_)
  have hup : IsList (word k' true [] : List (Crossing k' Unit)) := (word_spec (t := []) trivial).1
  have hdown : IsList (word k' false [] : List (Crossing k' Unit)) :=
    (word_spec (t := []) trivial).1
  have hw : Walk 0 (word k' true [] : List (Crossing k' Unit)) (k' + 1) := by
    simpa [word, path, expand, finish, startSlab] using
      walk_straight (k := k') () (Nat.zero_le (k' + 1)) le_rfl
  rw [pieces_word θ (by simpa using hx), List.map_singleton,
    show slabMap θ x = k' + 1 by omega,
    show word k' true [k' + 1] = word k' true [] ++ word k' false [] by
      simp [word, path, expand, finish, startSlab],
    split_append hw (Or.inr rfl), hup.2, hdown.2]
  rfl

/-- A component of straight walks and caps has such a word. -/
theorem exists_word_of_capStages {l : List (Crossing k Unit)} (hl : IsList l)
    (h : stage l ∈ capStages) :
    l = word k true [] ∨ l = word k false [] ∨ ∃ x, 1 ≤ x ∧ x ≤ k ∧ l = word k true [x] := by
  obtain ⟨hz, hw⟩ := shape_eq_word hl
  rw [shape_unit] at hw
  rcases stage_le_cap (LowerSet.mem_Iic_iff.1 h) with ht | ⟨hu, x, ht⟩
  · rw [ht] at hw
    cases hu : startsUp l <;> rw [hu] at hw
    exacts [Or.inr (Or.inl hw), Or.inl hw]
  · rw [hu, ht] at hw hz
    exact Or.inr (Or.inr ⟨x, hz.1, hz.2.1, hw⟩)

/-- Straight walks and caps have their stages. -/
theorem stage_word_mem_capStages {up : Bool} {t : List ℕ}
    (h : t = [] ∨ up = true ∧ ∃ x, 1 ≤ x ∧ x ≤ k ∧ t = [x]) : stage (word k up t) ∈ capStages := by
  have hz : Zigzag k up (startSlab k up) t := by
    rcases h with rfl | ⟨rfl, x, h₁, h₂, rfl⟩
    · trivial
    · exact ⟨h₁, h₂, by simp [startSlab]; omega, trivial⟩
  obtain ⟨-, hu, ht⟩ := word_spec hz
  refine LowerSet.mem_Iic_iff.2 ?_
  rw [stage, hu, ht]
  rcases h with rfl | ⟨rfl, x, -, -, rfl⟩
  · simp only [wordStage]
    exact le_of_lt (mkStage_lt_iff.2 (Or.inl Nat.one_pos))
  · simp [wordStage, rank, Finset.filter_singleton]

/-- No component, or one straight walk downwards. -/
def fallClass : AtomClass where
  Mem {k} A := A = [] ∨ A = [word k false []]
  mem_infix {k A B} h hB := by
    rcases hB with rfl | rfl
    · exact Or.inl (List.infix_nil.1 h)
    · have := h.length_le
      rcases A with _ | ⟨a, _ | _⟩
      · exact Or.inl rfl
      · exact Or.inr (congrArg (fun x ↦ [x]) (List.mem_singleton.1 (h.subset (by simp))))
      · simp at this
  mem_pieces θ A _ h := by
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [List.flatMap_singleton, pieces_word_nil])

/-- One straight walk or cap, none, or the two straight walks of a cap cut at the top. -/
def baseClass : AtomClass where
  Mem {k} A := (stageClass capStages).Mem A ∧
    (A.length ≤ 1 ∨ A = [word k true [], word k false []])
  mem_infix {k A B} h hB := by
    refine ⟨(stageClass capStages).mem_infix h hB.1, ?_⟩
    rcases hB.2 with hl | rfl
    · exact Or.inl (h.length_le.trans hl)
    · rcases infix_pair_cases h with rfl | rfl | rfl | rfl <;> simp
  mem_pieces {k k'} θ A hA h := by
    refine ⟨(stageClass capStages).mem_pieces θ hA h.1, ?_⟩
    rcases h.2 with hlen | rfl
    · rcases A with _ | ⟨l, _ | _⟩
      · exact Or.inl (by simp)
      · rw [List.flatMap_singleton]
        rcases exists_word_of_capStages (hA l (by simp)) (h.1 l (by simp)) with
          rfl | rfl | ⟨x, -, hx, rfl⟩
        · exact Or.inl (by rw [pieces_word_nil]; simp)
        · exact Or.inl (by rw [pieces_word_nil]; simp)
        · rcases pieces_cap θ (hx.trans (Nat.le_succ k)) with e | ⟨y, -, -, e⟩ | e <;> rw [e] <;>
            simp
      · simp at hlen
    · exact Or.inr (by simp [pieces_word_nil])

/-- Membership in the class of the left adjoint. -/
theorem mem_fallClass {A : List (List (Crossing k Unit))} :
    fallClass.Mem A ↔ A = [] ∨ A = [word k false []] :=
  Iff.rfl

/-- The left adjoint is in the base. -/
theorem fallClass_le_baseClass : fallClass ≤ baseClass := by
  rintro k A (rfl | rfl)
  · exact ⟨fun l hl ↦ by simp at hl, Or.inl (by simp)⟩
  · exact ⟨fun l hl ↦ by
      obtain rfl := List.mem_singleton.1 hl
      exact stage_word_mem_capStages (Or.inl rfl), Or.inl (by simp)⟩

/-- The base lies among straight walks and caps. -/
theorem baseClass_le : baseClass ≤ stageClass capStages :=
  fun _ _ h ↦ h.1

/-- **The base is local in the straight walks and caps.** -/
theorem isLocal_baseClass :
    Local.IsLocal (Local.Sub.homOfLE (AtomClass.sub_mono baseClass_le)) :=
  isLocal_closure baseClass_le (fun _ ↦ ⟨fun l hl ↦ by simp at hl, Or.inl (by simp)⟩)
    fun _ h ↦ ⟨h, Or.inl le_rfl⟩

end CobordismProgram.Chains
