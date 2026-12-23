import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.SnakeShapes

/-!
# The faces of the reversed snake as curves with several tags

The long face of the reversed snake is the reversed curve over an arrow, which is the reversed
curve through the point along the degeneracy. The two short faces are pushes of curves with two
tags, a cup beside a reversed strand and a reversed strand beside a cap; at the middle vertex both
are pushes of three strands, down, up and down.

## Main definitions

* `Canon.Planar.Curve.reversedArrow`, `Canon.Planar.Curve.cupReversed`,
  `Canon.Planar.Curve.reversedCap`, `Canon.Planar.Curve.tripleReversed`
* `Canon.Planar.Curve.Restricts.snakeReversedLong`,
  `Canon.Planar.Curve.Restricts.snakeReversedFirst`,
  `Canon.Planar.Curve.Restricts.snakeReversedSecond`: the faces of the reversed snake.
-/

open CategoryTheory Simplicial

namespace Canon.Planar.Curve

variable {p p' p'' : SegalGamma}

/-- The reversed curve over an arrow. -/
def reversedArrow (φ : p ⟶ p') : Curve p p' ⦋1⦌ := ⟨2, ![⟨1, false, φ⟩, ⟨0, false, φ⟩]⟩

/-- A cup tagged `φ`, then a reversed strand tagged `φ'`. -/
def cupReversed (φ φ' : p ⟶ p') : Curve p p' ⦋1⦌ :=
  ⟨4, ![⟨1, false, φ⟩, ⟨1, true, φ⟩, ⟨1, false, φ'⟩, ⟨0, false, φ'⟩]⟩

/-- A reversed strand tagged `φ`, then a cap tagged `φ'`. -/
def reversedCap (φ φ' : p ⟶ p') : Curve p p' ⦋1⦌ :=
  ⟨4, ![⟨1, false, φ⟩, ⟨0, false, φ⟩, ⟨0, true, φ'⟩, ⟨0, false, φ'⟩]⟩

/-- Three strands over the point, down, up and down. -/
def tripleReversed (φ₀ φ₁ φ₂ : p ⟶ p') : Curve p p' ⦋0⦌ :=
  ⟨3, ![⟨0, false, φ₀⟩, ⟨0, true, φ₁⟩, ⟨0, false, φ₂⟩]⟩

theorem isValid_reversedArrow (φ : p ⟶ p') : (reversedArrow φ).IsValid := by
  refine ⟨fun t ht ↦ Or.inr ?_, fun s t h ↦ ?_⟩
  · obtain rfl : t = (0 : Fin 2) := Fin.ext ht
    rfl
  · dsimp only [reversedArrow] at s t h ⊢
    fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap, IsEndGap] at h ⊢

theorem isValid_cupReversed (φ φ' : p ⟶ p') : (cupReversed φ φ').IsValid := by
  refine ⟨fun t ht ↦ Or.inr ?_, fun s t h ↦ ?_⟩
  · obtain rfl : t = (0 : Fin 4) := Fin.ext ht
    rfl
  · dsimp only [cupReversed] at s t h ⊢
    fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap, IsEndGap] at h ⊢

theorem isValid_reversedCap (φ φ' : p ⟶ p') : (reversedCap φ φ').IsValid := by
  refine ⟨fun t ht ↦ Or.inr ?_, fun s t h ↦ ?_⟩
  · obtain rfl : t = (0 : Fin 4) := Fin.ext ht
    rfl
  · dsimp only [reversedCap] at s t h ⊢
    fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap, IsEndGap] at h ⊢

theorem isValid_tripleReversed (φ₀ φ₁ φ₂ : p ⟶ p') : (tripleReversed φ₀ φ₁ φ₂).IsValid := by
  refine ⟨fun t ht ↦ Or.inr ?_, fun s t h ↦ ?_⟩
  · obtain rfl : t = (0 : Fin 3) := Fin.ext ht
    rfl
  · dsimp only [tripleReversed] at s t h ⊢
    fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap, IsEndGap] at h ⊢

/-- The reversed curve over an arrow is the reversed curve through the point along the
degeneracy. -/
def Restricts.reversedArrow (φ : p ⟶ p') :
    Restricts (reversedArrow φ) (reversed φ) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 p) (𝟙 p') where
  under _ := (0 : Fin 1)
  vertex_eq _ := Subsingleton.elim (α := Fin 1) _ _
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order s t h := Or.inr ⟨rfl, by
    fin_cases s <;> fin_cases t <;> first
      | exact Nat.zero_lt_one
      | exact absurd (Fin.lt_def.1 h) (lt_irrefl _)
      | exact absurd (Fin.lt_def.1 h) (Nat.not_lt_zero _)⟩
  cover s u _ := ⟨u.rev, Subsingleton.elim (α := Fin 1) _ _, by fin_cases u <;> rfl⟩

/-- The long face of the reversed snake is the reversed curve over the arrow. -/
def Restricts.snakeReversedLong (φ : p ⟶ p') :
    Restricts (Curve.reversedArrow φ) (snakeReversed φ) (SimplexCategory.δ 1) (𝟙 p) (𝟙 p') where
  under := (![0, 4] : Fin 2 → Fin 5)
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![0, 4] : Fin 2 → Fin 5)) h)
  cover s u h := by
    fin_cases s <;> fin_cases u <;> first
      | exact ⟨(0 : Fin 2), rfl, rfl⟩
      | exact ⟨(1 : Fin 2), rfl, rfl⟩
      | exact absurd (congrArg Fin.val h) (Nat.ne_of_beq_eq_false rfl)

/-- The first short face of the reversed snake is a cup and a reversed strand with one tag. -/
def Restricts.snakeReversedFirst (φ : p ⟶ p') :
    Restricts (cupReversed φ φ) (snakeReversed φ) (SimplexCategory.δ 2) (𝟙 p) (𝟙 p') where
  under := (![1, 2, 3, 4] : Fin 4 → Fin 5)
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![1, 2, 3, 4] : Fin 4 → Fin 5)) h)
  cover s u h := by
    fin_cases s <;> fin_cases u <;> first
      | exact ⟨(0 : Fin 4), rfl, rfl⟩
      | exact ⟨(1 : Fin 4), rfl, rfl⟩
      | exact ⟨(2 : Fin 4), rfl, rfl⟩
      | exact ⟨(3 : Fin 4), rfl, rfl⟩
      | exact absurd (congrArg Fin.val h) (Nat.ne_of_beq_eq_false rfl)

/-- The second short face of the reversed snake is a reversed strand and a cap with one tag. -/
def Restricts.snakeReversedSecond (φ : p ⟶ p') :
    Restricts (reversedCap φ φ) (snakeReversed φ) (SimplexCategory.δ 0) (𝟙 p) (𝟙 p') where
  under := (![0, 1, 2, 3] : Fin 4 → Fin 5)
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![0, 1, 2, 3] : Fin 4 → Fin 5)) h)
  cover s u h := by
    fin_cases s <;> fin_cases u <;> first
      | exact ⟨(0 : Fin 4), rfl, rfl⟩
      | exact ⟨(1 : Fin 4), rfl, rfl⟩
      | exact ⟨(2 : Fin 4), rfl, rfl⟩
      | exact ⟨(3 : Fin 4), rfl, rfl⟩
      | exact absurd (congrArg Fin.val h) (Nat.ne_of_beq_eq_false rfl)

/-- At the target a cup and a reversed strand are three strands, the first two with one tag. -/
def Restricts.cupReversedTarget (φ φ' : p ⟶ p') :
    Restricts (tripleReversed φ φ φ') (cupReversed φ φ') (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 p)
      (𝟙 p') where
  under := (![0, 1, 2] : Fin 3 → Fin 4)
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![0, 1, 2] : Fin 3 → Fin 4)) h)
  cover s u h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 3), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact ⟨(1 : Fin 3), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact ⟨(2 : Fin 3), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (1 : ℕ) ≠ 0 by omega)

/-- At the source a reversed strand and a cap are three strands, the last two with one tag. -/
def Restricts.reversedCapSource (φ φ' : p ⟶ p') :
    Restricts (tripleReversed φ φ' φ') (reversedCap φ φ') (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 p)
      (𝟙 p') where
  under := (![1, 2, 3] : Fin 3 → Fin 4)
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![1, 2, 3] : Fin 3 → Fin 4)) h)
  cover s u h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 3), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact ⟨(1 : Fin 3), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact ⟨(2 : Fin 3), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (0 : ℕ) ≠ 1 by omega)

section Push

variable (ψ : p' ⟶ p'')

end Push

namespace Deletes

variable {φ φ' φ'' : p ⟶ p'}

/-- Without the reversed strand, a cup and a reversed strand are the cup. -/
def cupReversedLeft (h : ∀ c, φ'.toFun c = none) :
    Deletes (cup φ) (cupReversed φ φ') where
  keep := (![0, 1] : Fin 2 → Fin 4)
  strictMono := (by decide : StrictMono (![0, 1] : Fin 2 → Fin 4))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the cup, a cup and a reversed strand are the reversed curve. -/
def cupReversedRight (h : ∀ c, φ.toFun c = none) :
    Deletes (Curve.reversedArrow φ') (cupReversed φ φ') where
  keep := (![2, 3] : Fin 2 → Fin 4)
  strictMono := (by decide : StrictMono (![2, 3] : Fin 2 → Fin 4))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the cap, a reversed strand and a cap are the reversed curve. -/
def reversedCapLeft (h : ∀ c, φ'.toFun c = none) :
    Deletes (Curve.reversedArrow φ) (reversedCap φ φ') where
  keep := (![0, 1] : Fin 2 → Fin 4)
  strictMono := (by decide : StrictMono (![0, 1] : Fin 2 → Fin 4))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the reversed strand, a reversed strand and a cap are the cap. -/
def reversedCapRight (h : ∀ c, φ.toFun c = none) :
    Deletes (cap φ') (reversedCap φ φ') where
  keep := (![2, 3] : Fin 2 → Fin 4)
  strictMono := (by decide : StrictMono (![2, 3] : Fin 2 → Fin 4))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the last strand, three strands are two. -/
def tripleReversedInit (h : ∀ c, φ''.toFun c = none) :
    Deletes (pair false φ φ') (tripleReversed φ φ' φ'') where
  keep := (![0, 1] : Fin 2 → Fin 3)
  strictMono := (by decide : StrictMono (![0, 1] : Fin 2 → Fin 3))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the first strand, three strands are two. -/
def tripleReversedTail (h : ∀ c, φ.toFun c = none) :
    Deletes (pair true φ' φ'') (tripleReversed φ φ' φ'') where
  keep := (![1, 2] : Fin 2 → Fin 3)
  strictMono := (by decide : StrictMono (![1, 2] : Fin 2 → Fin 3))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the last two strands, three strands are the reversed one. -/
def tripleReversedFirst (h' : ∀ c, φ'.toFun c = none) (h'' : ∀ c, φ''.toFun c = none) :
    Deletes (reversed φ) (tripleReversed φ φ' φ'') where
  keep := (![0] : Fin 1 → Fin 3)
  strictMono := (by decide : StrictMono (![0] : Fin 1 → Fin 3))
  visit_eq t := by fin_cases t; rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 1))
      | exact h'
      | exact h''

/-- Without the first two strands, three strands are the reversed one. -/
def tripleReversedLast (h : ∀ c, φ.toFun c = none) (h' : ∀ c, φ'.toFun c = none) :
    Deletes (reversed φ'') (tripleReversed φ φ' φ'') where
  keep := (![2] : Fin 1 → Fin 3)
  strictMono := (by decide : StrictMono (![2] : Fin 1 → Fin 3))
  visit_eq t := by fin_cases t; rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 1))
      | exact h
      | exact h'

end Deletes

end Canon.Planar.Curve
