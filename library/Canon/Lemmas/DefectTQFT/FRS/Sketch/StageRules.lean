/-
Sufficient conditions for two pairs of points to stay apart in the three stages.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Stagewise

/-!
# Rules for staying apart in the three stages

Two points and their targets stay apart in the stages of `StageApart` if their heights keep their
order, if their places keep it, if their depths keep it while the heights or the places decide
nothing, or if one coordinate separates them at either end.

## Main results

* `DefectTQFT.FRS.StageApart.of_level`, `DefectTQFT.FRS.StageApart.of_side`,
  `DefectTQFT.FRS.StageApart.of_front`, `DefectTQFT.FRS.StageApart.of_off`,
  `DefectTQFT.FRS.StageApart.of_lift`: the five rules.
-/

open Set

noncomputable section

namespace DefectTQFT.FRS

theorem SameOrder.left_ne {a b a' b' : ℝ} (h : SameOrder a b a' b') : a ≠ b := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  exacts [h.ne, h.ne']

theorem SameOrder.right_ne {a b a' b' : ℝ} (h : SameOrder a b a' b') : a' ≠ b' := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  exacts [h.ne, h.ne']

namespace StageApart

variable {p p' q q' : ℝ × ℝ × ℝ}

/-- The heights keep their order. -/
theorem of_level (h : SameOrder p.2.2 q.2.2 p'.2.2 q'.2.2) : StageApart p p' q q' :=
  ⟨.inr (.inr h.left_ne), .inr (.inr h.left_ne), .inr (.inr h)⟩

/-- The places keep their order. -/
theorem of_side (h : SameOrder p.2.1 q.2.1 p'.2.1 q'.2.1) : StageApart p p' q q' :=
  ⟨.inl h, .inl h.right_ne, .inl h.right_ne⟩

/-- The depths keep their order. -/
theorem of_front (h : SameOrder p.1 q.1 p'.1 q'.1) : StageApart p p' q q' :=
  ⟨.inr (.inl h.left_ne), .inr (.inl h), .inr (.inl h.right_ne)⟩

/-- The targets differ in place, the points in depth or height. -/
theorem of_off (h' : p'.2.1 ≠ q'.2.1) (h : p.1 ≠ q.1 ∨ p.2.2 ≠ q.2.2) : StageApart p p' q q' :=
  ⟨.inr h, .inl h', .inl h'⟩

/-- The targets differ in depth, the points in height. -/
theorem of_lift (h' : p'.1 ≠ q'.1) (h : p.2.2 ≠ q.2.2) : StageApart p p' q q' :=
  ⟨.inr (.inr h), .inr (.inr h), .inr (.inl h')⟩

end StageApart

end DefectTQFT.FRS

end
