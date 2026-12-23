/-
The colours and the elementary graphs of the closure of a braid with one colour.
-/
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.LinkCode
import Canon.RibbonDiagram.BraidClosure

/-!
# The closure of a braid is a link of one colour

The diagram of the closure of a braid word with all strands coloured by one object has no coupon,
so that it draws a link diagram, and it has no other colour than that object.
-/

universe v u

open CategoryTheory MonoidalCategory Set

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The row of strands coloured `V` has no other colour than `V`. -/
theorem endColours_strands_subset (V : C) : ∀ k : ℕ, endColours (strands V k) ⊆ ({V} : Set C)
  | 0 => by simp only [strands, endColours_unit, empty_subset]
  | k + 1 => by
    rw [strands, endColours_tensor, endColours_of]
    exact union_subset (endColours_strands_subset V k) subset_rfl

/-- A letter of a braid word coloured `V` has no coupon and no other colour than `V`. -/
theorem noCoupon_and_strandColours_braidLetter (V : C) (s : Bool) : ∀ k i : ℕ,
    LinkPicture.NoCoupon (braidLetter V s k i) ∧
      strandColours (braidLetter V s k i) ⊆ ({V} : Set C)
  | 0, i => by
    simp only [braidLetter, strandColours, LinkPicture.NoCoupon, true_and]
    exact endColours_strands_subset V 0
  | 1, i => by
    simp only [braidLetter, strandColours, LinkPicture.NoCoupon, true_and]
    exact endColours_strands_subset V 1
  | k + 2, i => by
    have h := noCoupon_and_strandColours_braidLetter V s (k + 1) i
    have hs := endColours_strands_subset V k
    by_cases hik : i = k
    · have e : braidLetter V s (k + 2) i =
          (RibbonDiagramB.struct (α_ (strands V k) (FreeMonoidalCategory.of (V, true))
              (FreeMonoidalCategory.of (V, true))).hom).comp
            (((RibbonDiagramB.id (strands V k)).tensor
                (bif s then RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
                    (FreeMonoidalCategory.of (V, true))
                  else RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
                    (FreeMonoidalCategory.of (V, true)))).comp
              (RibbonDiagramB.struct (α_ (strands V k) (FreeMonoidalCategory.of (V, true))
                (FreeMonoidalCategory.of (V, true))).inv)) := by
        show (if i = k then _ else _) = _
        exact if_pos hik
      rw [e]
      have hP : endColours ((strands V k).tensor ((FreeMonoidalCategory.of (V, true)).tensor
          (FreeMonoidalCategory.of (V, true)))) ⊆ ({V} : Set C) := by
        rw [endColours_tensor, endColours_tensor, endColours_of]
        exact union_subset hs (union_subset subset_rfl subset_rfl)
      have hQ : endColours (((strands V k).tensor (FreeMonoidalCategory.of (V, true))).tensor
          (FreeMonoidalCategory.of (V, true))) ⊆ ({V} : Set C) := by
        rw [endColours_tensor, endColours_tensor, endColours_of]
        exact union_subset (union_subset hs subset_rfl) subset_rfl
      have hV := (endColours_of ((V, true) : C × Bool)).subset
      cases s <;>
        exact ⟨⟨trivial, ⟨trivial, trivial⟩, trivial⟩,
          union_subset hQ (union_subset (union_subset hs (union_subset hV hV)) hP)⟩
    · have e : braidLetter V s (k + 2) i = (braidLetter V s (k + 1) i).tensor
          (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))) := by
        show (if i = k then _ else _) = _
        exact if_neg hik
      rw [e]
      exact ⟨⟨h.1, trivial⟩, union_subset h.2 (endColours_of ((V, true) : C × Bool)).subset⟩

/-- The diagram of a braid word coloured `V` has no coupon and no other colour than `V`. -/
theorem noCoupon_and_strandColours_braidWord (V : C) (k : ℕ) : ∀ w : List (ℕ × Bool),
    LinkPicture.NoCoupon (braidWord V k w) ∧ strandColours (braidWord V k w) ⊆ ({V} : Set C)
  | [] => by
    simp only [braidWord, strandColours, LinkPicture.NoCoupon, true_and]
    exact endColours_strands_subset V k
  | x :: w => by
    simp only [braidWord, strandColours, LinkPicture.NoCoupon, union_subset_iff]
    exact ⟨⟨(noCoupon_and_strandColours_braidWord V k w).1,
      (noCoupon_and_strandColours_braidLetter V x.2 k x.1).1⟩,
      (noCoupon_and_strandColours_braidWord V k w).2,
      (noCoupon_and_strandColours_braidLetter V x.2 k x.1).2⟩

/-- Closing strands coloured `V` keeps a diagram without coupons and without other colours. -/
theorem noCoupon_and_strandColours_closeStrands (V : C) : ∀ (k : ℕ)
    (f : RibbonDiagramB C (strands V (k + 1)) (strands V (k + 1))),
    LinkPicture.NoCoupon f → strandColours f ⊆ ({V} : Set C) →
      LinkPicture.NoCoupon (closeStrands V k f) ∧
        strandColours (closeStrands V k f) ⊆ ({V} : Set C)
  | 0, f, h, hc => ⟨h, hc⟩
  | k + 1, f, h, hc => by
    have hs := endColours_strands_subset V k
    refine noCoupon_and_strandColours_closeStrands V k (closeLast V f) ?_ ?_
    · exact ⟨trivial, ⟨trivial, trivial⟩, trivial, ⟨h, trivial⟩, trivial,
        ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩
    · simp only [empty_subset, subset_rfl, and_self, and_true, true_and, strands, closeLast, strandColours, endColours_tensor, endColours_of, endColours_unit,
        union_subset_iff, hs]
      exact hc

/-- The closure of a braid word coloured `V` has no coupon and draws a link diagram. -/
theorem linkCode_braidClosure_isSome (V : C) {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    (linkCode (braidClosure V w)).isSome = true := by
  have h := noCoupon_and_strandColours_braidWord V (m + 1) (w.map fun x => (x.1.val, x.2))
  exact LinkPicture.linkCode_isSome_of_noCoupon _ ⟨trivial, ⟨⟨⟨trivial,
    (noCoupon_and_strandColours_closeStrands V m _ h.1 h.2).1, trivial⟩, trivial⟩, trivial⟩,
    trivial, trivial⟩

/-- The closure of a braid word coloured `V` has no other colour than `V`. -/
theorem strandColours_braidClosure_subset (V : C) {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) : strandColours (braidClosure V w) ⊆ ({V} : Set C) := by
  have h := noCoupon_and_strandColours_braidWord V (m + 1) (w.map fun x => (x.1.val, x.2))
  have h' := (noCoupon_and_strandColours_closeStrands V m _ h.1 h.2).2
  simp only [empty_subset, subset_rfl, and_self, and_true, true_and, braidClosure, braidTangle, nestedCup,
    nestedCap, dualRow,
    closure, strandColours, endColours_tensor, endColours_of, endColours_unit, strands,
    union_subset_iff]
  exact h'

end RibbonDiagramB
