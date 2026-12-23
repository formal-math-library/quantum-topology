/-
Two marked points in a word of a braided category.
-/
import Canon.Lemmas.CategoryTheory.BraidSlide

/-!
# Two points in a word

The configurations of two points `S` and `T` in a word are reached from the configuration in
which both stand in front by putting one point in place and then the other one. The two orders
differ by one crossing in front (`BraidSlide.frameOuter_eq`), and this crossing depends only on
the order of the points, and not even on that when one point goes over and the other under. So
moving one point does not see the other unless it passes it in the same sense.

## Main definitions

* `BraidSlide.place`: putting a point in place.
* `BraidSlide.frameOuter`, `BraidSlide.frameInner`: putting two points in place, in either order.
* `BraidSlide.moveFirst_moveSecond`: the square of two moves.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.BraidSlide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The word `l` with `S` inserted after `i` letters, or at its end. -/
@[reducible] def insWord (S : C) : List C → ℕ → C
  | [], _ => S ⊗ 𝟙_ C
  | X :: l, 0 => S ⊗ word (X :: l)
  | X :: l, i + 1 => X ⊗ insWord S l i

/-- A configuration of two points in a word: the first stands here and the second `k` letters
further, or the other way round, or both stand behind the next letter. -/
inductive Slot : Type
  /-- The first point stands here, the second `k` letters further. -/
  | firstHere (k : ℕ)
  /-- The second point stands here, the first `i` letters further. -/
  | secondHere (i : ℕ)
  /-- Both points stand behind the next letter. -/
  | behind (p : Slot)

/-- Whether the second point stands before the first. -/
def Slot.secondBefore : Slot → Bool
  | .firstHere _ => false
  | .secondHere _ => true
  | .behind p => p.secondBefore

/-- The word with both points in place. -/
@[reducible] def pairWord (S T : C) : Slot → List C → C
  | .firstHere k, l => S ⊗ insWord T l k
  | .secondHere i, l => T ⊗ insWord S l i
  | .behind p, [] => pairWord S T p []
  | .behind p, X :: l => X ⊗ pairWord S T p l

variable [BraidedCategory C]

/-- Putting the point `S` in place, over (`o = true`) or under. -/
def place (o : Bool) (S : C) : ∀ (l : List C) (i : ℕ), S ⊗ word l ≅ insWord S l i
  | [], _ => Iso.refl _
  | _ :: _, 0 => Iso.refl _
  | X :: l, i + 1 => pass o S X (word l) ≪≫ whiskerLeftIso X (place o S l i)

/-- Putting both points in place, the second one first, so that the first is outer. -/
def frameOuter (o o' : Bool) (S T : C) :
    ∀ (p : Slot) (l : List C), S ⊗ (T ⊗ word l) ≅ pairWord S T p l
  | .firstHere k, l => whiskerLeftIso S (place o' T l k)
  | .secondHere i, l => pass o S T (word l) ≪≫ whiskerLeftIso T (place o S l i)
  | .behind p, [] => frameOuter o o' S T p []
  | .behind p, X :: l => whiskerLeftIso S (pass o' T X (word l)) ≪≫
      pass o S X (T ⊗ word l) ≪≫ whiskerLeftIso X (frameOuter o o' S T p l)

/-- Putting both points in place, the first one first, so that the second is outer. -/
def frameInner (o o' : Bool) (S T : C) :
    ∀ (p : Slot) (l : List C), T ⊗ (S ⊗ word l) ≅ pairWord S T p l
  | .firstHere k, l => pass o' T S (word l) ≪≫ whiskerLeftIso S (place o' T l k)
  | .secondHere i, l => whiskerLeftIso T (place o S l i)
  | .behind p, [] => frameInner o o' S T p []
  | .behind p, X :: l => whiskerLeftIso T (pass o S X (word l)) ≪≫
      pass o' T X (S ⊗ word l) ≪≫ whiskerLeftIso X (frameInner o o' S T p l)

/-- The crossing in front that exchanges the two orders: its sense is that of the point which
has to pass the other. -/
def frontCrossing (o o' : Bool) (S T W : C) : Bool → (S ⊗ (T ⊗ W) ≅ T ⊗ (S ⊗ W))
  | true => pass o S T W
  | false => (pass o' T S W).symm

/-- The two orders of putting two points in place differ by the crossing in front. -/
theorem frameOuter_eq (o o' : Bool) (S T : C) : ∀ (p : Slot) (l : List C),
    (frameOuter o o' S T p l).hom =
      (frontCrossing o o' S T (word l) p.secondBefore).hom ≫ (frameInner o o' S T p l).hom
  | .firstHere k, l => by
    simp [frameOuter, frameInner, frontCrossing, Slot.secondBefore]
  | .secondHere i, l => by
    simp [frameOuter, frameInner, frontCrossing, Slot.secondBefore]
  | .behind p, [] => frameOuter_eq o o' S T p []
  | .behind p, X :: l => by
    simp only [frameOuter, frameInner, Slot.secondBefore, Iso.trans_hom, whiskerLeftIso_hom]
    rw [frameOuter_eq o o' S T p l]
    cases p.secondBefore
    · simp only [frontCrossing, Iso.symm_hom, whiskerLeft_comp]
      rw [← cancel_epi (pass o' T S (X ⊗ word l)).hom, Iso.hom_inv_id_assoc, pass_pass_assoc]
      simp
    · simp only [frontCrossing, whiskerLeft_comp]
      rw [← pass_pass_assoc o o' S T X (word l)]

/-- In opposite senses the crossing in front does not depend on the order. -/
theorem frontCrossing_eq {o o' : Bool} (h : o ≠ o') (S T W : C) (c c' : Bool) :
    frontCrossing o o' S T W c = frontCrossing o o' S T W c' := by
  have key : pass o S T W = (pass o' T S W).symm :=
    Iso.ext (((Iso.eq_inv_comp _).2 (pass_cancel (Ne.symm h) T S W)).trans (Category.comp_id _))
  cases c <;> cases c' <;> simp [frontCrossing, key]

/-- The move of the first point, the second standing still, between two configurations. -/
def moveFirst (o o' : Bool) (S T : C) (l : List C) (p q : Slot) :
    pairWord S T p l ≅ pairWord S T q l :=
  (frameOuter o o' S T p l).symm ≪≫ frameOuter o o' S T q l

/-- The move of the second point, the first standing still, between two configurations. -/
def moveSecond (o o' : Bool) (S T : C) (l : List C) (p q : Slot) :
    pairWord S T p l ≅ pairWord S T q l :=
  (frameInner o o' S T p l).symm ≪≫ frameInner o o' S T q l

/-- A move that does not pass the other point, or passes it in the other sense, is the same
seen from either order. -/
theorem moveFirst_eq_moveSecond {o o' : Bool} (S T : C) (l : List C) {p q : Slot}
    (h : o ≠ o' ∨ p.secondBefore = q.secondBefore) :
    moveFirst o o' S T l p q = moveSecond o o' S T l p q := by
  have hc : frontCrossing o o' S T (word l) p.secondBefore =
      frontCrossing o o' S T (word l) q.secondBefore :=
    h.elim (fun h => frontCrossing_eq h S T _ _ _) (fun h => by rw [h])
  ext
  simp only [moveFirst, moveSecond, Iso.trans_hom, Iso.symm_hom]
  rw [Iso.inv_comp_eq, frameOuter_eq, frameOuter_eq, hc, Category.assoc, Iso.hom_inv_id_assoc]

/-- Moves of one point compose. -/
theorem moveFirst_trans (o o' : Bool) (S T : C) (l : List C) (p q r : Slot) :
    moveFirst o o' S T l p q ≪≫ moveFirst o o' S T l q r = moveFirst o o' S T l p r := by
  ext
  simp [moveFirst]

/-- Moves of the other point compose. -/
theorem moveSecond_trans (o o' : Bool) (S T : C) (l : List C) (p q r : Slot) :
    moveSecond o o' S T l p q ≪≫ moveSecond o o' S T l q r = moveSecond o o' S T l p r := by
  ext
  simp [moveSecond]

/-- **The square.** Two points move, from `p` through `q` or through `q'` to `r`. The two orders
agree when they go in opposite senses, or when the one interval contains neither end of the
other. -/
theorem moveFirst_moveSecond {o o' : Bool} (S T : C) (l : List C) {p q q' r : Slot}
    (h : o ≠ o' ∨ (p.secondBefore = q'.secondBefore ∧ q.secondBefore = r.secondBefore) ∨
      (p.secondBefore = q.secondBefore ∧ q'.secondBefore = r.secondBefore)) :
    moveFirst o o' S T l p q ≪≫ moveSecond o o' S T l q r =
      moveSecond o o' S T l p q' ≪≫ moveFirst o o' S T l q' r := by
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [moveFirst_eq_moveSecond S T l (Or.inl h), moveSecond_trans]
  · rw [← moveFirst_eq_moveSecond S T l (Or.inr h₂), ← moveFirst_eq_moveSecond S T l (Or.inr h₁),
      moveFirst_trans, moveFirst_trans]
  · rw [moveFirst_eq_moveSecond S T l (Or.inr h₁), moveFirst_eq_moveSecond S T l (Or.inr h₂),
      moveSecond_trans, moveSecond_trans]

end CategoryTheory.BraidSlide
