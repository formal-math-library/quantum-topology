import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Deletion
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Shapes

/-!
# The faces of the snake as curves with several tags

The long face of the snake is the straight curve over an arrow, which is the straight curve through
the point along the degeneracy. The two short faces are pushes of curves with two tags, a straight
strand beside a cup and a cap beside a straight strand; at the middle vertex both are pushes of
three strands with three tags. Where one of the tags goes to the base point, deleting its visits
leaves the straight curve, the cap or the cup.

## Main definitions

* `Canon.Planar.Curve.straightArrow`, `Canon.Planar.Curve.straightCup`,
  `Canon.Planar.Curve.capStraight`, `Canon.Planar.Curve.triple`
* `Canon.Planar.Curve.Restricts.snakeLong`, `Canon.Planar.Curve.Restricts.snakeFirst`,
  `Canon.Planar.Curve.Restricts.snakeSecond`: the faces of the snake.
* `Canon.Planar.Curve.Restricts.straightCupTarget`,
  `Canon.Planar.Curve.Restricts.capStraightSource`: the middle vertex.
-/

open CategoryTheory Simplicial

namespace Canon.Planar.Curve

variable {p p' p'' : SegalGamma}

/-- The straight curve over an arrow. -/
def straightArrow (φ : p ⟶ p') : Curve p p' ⦋1⦌ := ⟨2, ![⟨0, true, φ⟩, ⟨1, true, φ⟩]⟩

/-- A straight strand tagged `φ`, then a cup tagged `φ'`. -/
def straightCup (φ φ' : p ⟶ p') : Curve p p' ⦋1⦌ :=
  ⟨4, ![⟨0, true, φ⟩, ⟨1, true, φ⟩, ⟨1, false, φ'⟩, ⟨1, true, φ'⟩]⟩

/-- A cap tagged `φ`, then a straight strand tagged `φ'`. -/
def capStraight (φ φ' : p ⟶ p') : Curve p p' ⦋1⦌ :=
  ⟨4, ![⟨0, true, φ⟩, ⟨0, false, φ⟩, ⟨0, true, φ'⟩, ⟨1, true, φ'⟩]⟩

/-- Three strands over the point, up, down and up. -/
def triple (φ₀ φ₁ φ₂ : p ⟶ p') : Curve p p' ⦋0⦌ :=
  ⟨3, ![⟨0, true, φ₀⟩, ⟨0, false, φ₁⟩, ⟨0, true, φ₂⟩]⟩

/-- A curve is valid when it starts at an end and continues with one tag or restarts at ends,
checked visit by visit. -/
theorem isValid_of_steps {A : SimplexCategory} (C : Curve p p' A)
    (h₀ : ∀ t : Fin C.length, (t : ℕ) = 0 → (C.visit t).inGap = 0)
    (h : ∀ s t : Fin C.length, (t : ℕ) = s + 1 →
      ((C.visit s).outGap = (C.visit t).inGap ∧ (C.visit s).tag = (C.visit t).tag) ∨
        ((C.visit s).outGap = 0 ∨ (C.visit s).outGap = A.len + 1) ∧
          ((C.visit t).inGap = 0 ∨ (C.visit t).inGap = A.len + 1)) : C.IsValid :=
  ⟨fun t ht ↦ Or.inl (h₀ t ht), h⟩

theorem isValid_straightArrow (φ : p ⟶ p') : (straightArrow φ).IsValid := by
  refine isValid_of_steps _ (fun t ht ↦ ?_) fun s t h ↦ ?_
  · obtain rfl : t = (0 : Fin 2) := Fin.ext ht
    rfl
  · dsimp only [straightArrow] at s t h ⊢
    fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap] at h ⊢

theorem isValid_straightCup (φ φ' : p ⟶ p') : (straightCup φ φ').IsValid := by
  refine isValid_of_steps _ (fun t ht ↦ ?_) fun s t h ↦ ?_
  · obtain rfl : t = (0 : Fin 4) := Fin.ext ht
    rfl
  · dsimp only [straightCup] at s t h ⊢
    fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap] at h ⊢

theorem isValid_capStraight (φ φ' : p ⟶ p') : (capStraight φ φ').IsValid := by
  refine isValid_of_steps _ (fun t ht ↦ ?_) fun s t h ↦ ?_
  · obtain rfl : t = (0 : Fin 4) := Fin.ext ht
    rfl
  · dsimp only [capStraight] at s t h ⊢
    fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap] at h ⊢

theorem isValid_triple (φ₀ φ₁ φ₂ : p ⟶ p') : (triple φ₀ φ₁ φ₂).IsValid := by
  refine isValid_of_steps _ (fun t ht ↦ ?_) fun s t h ↦ ?_
  · obtain rfl : t = (0 : Fin 3) := Fin.ext ht
    rfl
  · dsimp only [triple] at s t h ⊢
    fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap] at h ⊢

/-- The straight curve over an arrow is the straight curve through the point along the
degeneracy. -/
def Restricts.straightArrow (φ : p ⟶ p') :
    Restricts (straightArrow φ) (straight φ) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 p) (𝟙 p') where
  under _ := (0 : Fin 1)
  vertex_eq _ := Subsingleton.elim (α := Fin 1) _ _
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order s t h := Or.inr ⟨rfl, by
    fin_cases s <;> fin_cases t <;> first
      | exact Nat.zero_lt_one
      | exact absurd (Fin.lt_def.1 h) (lt_irrefl _)
      | exact absurd (Fin.lt_def.1 h) (Nat.not_lt_zero _)⟩
  cover s u _ := ⟨u, Subsingleton.elim (α := Fin 1) _ _, by fin_cases u <;> rfl⟩

/-- The long face of the snake is the straight curve over the arrow. -/
def Restricts.snakeLong (φ : p ⟶ p') :
    Restricts (Curve.straightArrow φ) (snake φ) (SimplexCategory.δ 1) (𝟙 p) (𝟙 p') where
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

/-- The first short face of the snake is a straight strand and a cup with one tag. -/
def Restricts.snakeFirst (φ : p ⟶ p') :
    Restricts (straightCup φ φ) (snake φ) (SimplexCategory.δ 2) (𝟙 p) (𝟙 p') where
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

/-- The second short face of the snake is a cap and a straight strand with one tag. -/
def Restricts.snakeSecond (φ : p ⟶ p') :
    Restricts (capStraight φ φ) (snake φ) (SimplexCategory.δ 0) (𝟙 p) (𝟙 p') where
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

/-- At the target a straight strand and a cup are three strands, the last two with one tag. -/
def Restricts.straightCupTarget (φ φ' : p ⟶ p') :
    Restricts (triple φ φ' φ') (straightCup φ φ') (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 p)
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
      | exact absurd (congrArg Fin.val h) (show (1 : ℕ) ≠ 0 by omega)

/-- At the source a cap and a straight strand are three strands, the first two with one tag. -/
def Restricts.capStraightSource (φ φ' : p ⟶ p') :
    Restricts (triple φ φ φ') (capStraight φ φ') (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 p)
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
      | exact absurd (congrArg Fin.val h) (show (0 : ℕ) ≠ 1 by omega)

section Push

variable (ψ : p' ⟶ p'')

/-- Pushing the tags of a straight strand and a cup. -/
def Restricts.straightCupPush (φ φ' : p ⟶ p') :
    Restricts (straightCup (φ ≫ ψ) (φ' ≫ ψ)) (straightCup φ φ') (𝟙 _) (𝟙 p) ψ where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s u h := ⟨s, rfl, by fin_cases s <;> exact h.symm⟩

/-- Pushing the tags of a cap and a straight strand. -/
def Restricts.capStraightPush (φ φ' : p ⟶ p') :
    Restricts (capStraight (φ ≫ ψ) (φ' ≫ ψ)) (capStraight φ φ') (𝟙 _) (𝟙 p) ψ where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s u h := ⟨s, rfl, by fin_cases s <;> exact h.symm⟩

end Push

namespace Deletes

variable {φ φ' φ'' : p ⟶ p'}

/-- Without the cup, a straight strand and a cup are the straight curve. -/
def straightCupLeft (h : ∀ c, φ'.toFun c = none) :
    Deletes (Curve.straightArrow φ) (straightCup φ φ') where
  keep := (![0, 1] : Fin 2 → Fin 4)
  strictMono := (by decide : StrictMono (![0, 1] : Fin 2 → Fin 4))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the straight strand, a straight strand and a cup are the cup. -/
def straightCupRight (h : ∀ c, φ.toFun c = none) : Deletes (cup φ') (straightCup φ φ') where
  keep := (![2, 3] : Fin 2 → Fin 4)
  strictMono := (by decide : StrictMono (![2, 3] : Fin 2 → Fin 4))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the straight strand, a cap and a straight strand are the cap. -/
def capStraightLeft (h : ∀ c, φ'.toFun c = none) : Deletes (cap φ) (capStraight φ φ') where
  keep := (![0, 1] : Fin 2 → Fin 4)
  strictMono := (by decide : StrictMono (![0, 1] : Fin 2 → Fin 4))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the cap, a cap and a straight strand are the straight curve. -/
def capStraightRight (h : ∀ c, φ.toFun c = none) :
    Deletes (Curve.straightArrow φ') (capStraight φ φ') where
  keep := (![2, 3] : Fin 2 → Fin 4)
  strictMono := (by decide : StrictMono (![2, 3] : Fin 2 → Fin 4))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the last strand, three strands are two. -/
def tripleInit (h : ∀ c, φ''.toFun c = none) : Deletes (pair true φ φ') (triple φ φ' φ'') where
  keep := (![0, 1] : Fin 2 → Fin 3)
  strictMono := (by decide : StrictMono (![0, 1] : Fin 2 → Fin 3))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the first strand, three strands are two. -/
def tripleTail (h : ∀ c, φ.toFun c = none) : Deletes (pair false φ' φ'') (triple φ φ' φ'') where
  keep := (![1, 2] : Fin 2 → Fin 3)
  strictMono := (by decide : StrictMono (![1, 2] : Fin 2 → Fin 3))
  visit_eq t := by fin_cases t <;> rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 2))
      | exact absurd rfl (hs (1 : Fin 2))
      | exact h

/-- Without the last two strands, three strands are the straight one. -/
def tripleFirst (h' : ∀ c, φ'.toFun c = none) (h'' : ∀ c, φ''.toFun c = none) :
    Deletes (straight φ) (triple φ φ' φ'') where
  keep := (![0] : Fin 1 → Fin 3)
  strictMono := (by decide : StrictMono (![0] : Fin 1 → Fin 3))
  visit_eq t := by fin_cases t; rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 1))
      | exact h'
      | exact h''

/-- Without the first two strands, three strands are the straight one. -/
def tripleLast (h : ∀ c, φ.toFun c = none) (h' : ∀ c, φ'.toFun c = none) :
    Deletes (straight φ'') (triple φ φ' φ'') where
  keep := (![2] : Fin 1 → Fin 3)
  strictMono := (by decide : StrictMono (![2] : Fin 1 → Fin 3))
  visit_eq t := by fin_cases t; rfl
  killed s hs := by
    fin_cases s <;> first
      | exact absurd rfl (hs (0 : Fin 1))
      | exact h
      | exact h'

/-- Two strands without the second. -/
def pairFirst (b : Bool) (h : ∀ c, φ'.toFun c = none) :
    Deletes (bif b then straight φ else reversed φ) (pair b φ φ') := by
  cases b <;> exact
    { keep := (![0] : Fin 1 → Fin 2)
      strictMono := (by decide : StrictMono (![0] : Fin 1 → Fin 2))
      visit_eq := fun t ↦ by fin_cases t; rfl
      killed := fun s hs ↦ by
        fin_cases s <;> first
          | exact absurd rfl (hs (0 : Fin 1))
          | exact h }

/-- Two strands without the first. -/
def pairSecond (b : Bool) (h : ∀ c, φ.toFun c = none) :
    Deletes (bif b then reversed φ' else straight φ') (pair b φ φ') := by
  cases b <;> exact
    { keep := (![1] : Fin 1 → Fin 2)
      strictMono := (by decide : StrictMono (![1] : Fin 1 → Fin 2))
      visit_eq := fun t ↦ by fin_cases t; rfl
      killed := fun s hs ↦ by
        fin_cases s <;> first
          | exact absurd rfl (hs (0 : Fin 1))
          | exact h }

end Deletes

end Canon.Planar.Curve
