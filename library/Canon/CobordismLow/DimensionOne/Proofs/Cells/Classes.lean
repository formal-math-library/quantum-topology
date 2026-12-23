import Canon.CobordismLow.DimensionOne.Proofs.Cells.Attach
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Levels

/-!
# Classes of families by the stages of their components

Pieces never have a higher stage, so the families whose components have stage in a downward
closed set form a class.  A component has a single piece when a piece keeps its number of turns.

## Main definitions

* `CobordismLow.DimensionOne.Cells.stageClass`: the families with stages in a lower set.
* `CobordismLow.DimensionOne.Cells.stageUpTo`, `stageBelow`: those up to, or below, a stage.

## Main results

* `CobordismLow.DimensionOne.Lists.pieces_eq_singleton`: pieces keeping the turns are alone.
-/

open CategoryTheory

namespace CobordismLow.DimensionOne

namespace Lists

variable {α : Type*} {k k' : ℕ}

/-- A piece with as many turns as its component is the only piece. -/
theorem pieces_eq_singleton (θ : Fin (k' + 1) →o Fin (k + 1)) {l : List (Crossing k α)}
    (hl : IsList l) {c : List (Crossing k' α)} (hc : c ∈ pieces θ l)
    (hn : (turns c).length = (turns l).length) :
    pieces θ l = [c] ∧ startsUp c = startsUp l ∧ turns c = (turns l).map (slabMap θ) := by
  rcases pieces_cases hl θ with ⟨-, c₀, hp, hs, ht⟩ |
      ⟨-, x, r, htl, -, -, c₁, c₂, hp, -, ht₁, -, ht₂⟩ | h
  · rw [hp, List.mem_singleton] at hc
    subst hc
    exact ⟨hp, hs, ht⟩
  · rw [hp, List.mem_cons, List.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp [htl, ht₁, ht₂] at hn
  · exact absurd hn (h c hc).1.ne

/-- A component without turns has the lowest stage. -/
theorem stage_eq_of_turns_eq_nil {l : List (Crossing k α)} (h : turns l = []) :
    stage l = mkStage 0 0 0 := by
  rw [stage, h, wordStage]

/-- The lowest stage is below all others. -/
theorem mkStage_zero_le (σ : Stage) : mkStage 0 0 0 ≤ σ := by
  obtain ⟨⟨a, t⟩, rfl⟩ := toLex.surjective σ
  obtain ⟨⟨b, c⟩, rfl⟩ := toLex.surjective t
  change mkStage 0 0 0 ≤ mkStage a b c
  rw [← not_lt, mkStage_lt_iff]
  omega

end Lists

namespace Cells

open Lists

variable {m k : ℕ}

/-- The families all whose components have stage in a downward closed set. -/
def stageClass (D : LowerSet Stage) : FamilyClass where
  Mem F := ∀ i, ∀ l ∈ F.lists i, stage l ∈ D
  of_hom f h i c hc := by
    obtain ⟨l, hl, rfl⟩ := Family.Hom.exists_map_eq f hc
    rw [stage_eq_of_shape (Family.Hom.shape_map f l)]
    exact h i l hl
  mem_pull φ θ F h i c hc := by
    obtain ⟨β, -, l, hl, hc⟩ := Family.mem_lists_pull.1 hc
    exact D.lower (stage_pieces_le θ (F.isList β l hl) hc) (h β l hl)

/-- Larger sets of stages give larger classes. -/
theorem stageClass_mono {D E : LowerSet Stage} (h : D ≤ E) : stageClass D ≤ stageClass E :=
  fun _ _ _ hF i l hl ↦ h (hF i l hl)

/-- Families with the same shapes of components are alike for the classes of stages. -/
theorem mem_stageClass_of_shapes {D : LowerSet Stage} {m' : ℕ} {F : Family m k}
    {G : Family m' k} (h : ∀ j, ∀ c ∈ G.lists j, ∃ i, ∃ l ∈ F.lists i, shape l = shape c)
    (hF : (stageClass D).Mem F) : (stageClass D).Mem G := fun j c hc ↦ by
  obtain ⟨i, l, hl, e⟩ := h j c hc
  exact stage_eq_of_shape e ▸ hF i l hl

/-- The families whose components have stage at most a given one. -/
abbrev stageUpTo (σ : Stage) : FamilyClass :=
  stageClass (LowerSet.Iic σ)

/-- The families whose components have stage below a given one. -/
abbrev stageBelow (σ : Stage) : FamilyClass :=
  stageClass (LowerSet.Iio σ)

/-- The class below a stage lies in the class up to it. -/
theorem stageBelow_le_stageUpTo (σ : Stage) : stageBelow σ ≤ stageUpTo σ :=
  stageClass_mono fun _ h ↦ LowerSet.mem_Iic_iff.2 (LowerSet.mem_Iio_iff.1 h).le

end Cells

end CobordismLow.DimensionOne
