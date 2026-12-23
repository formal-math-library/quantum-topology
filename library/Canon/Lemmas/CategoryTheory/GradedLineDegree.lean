/-
The grading of the category of graded lines: a morphism `ℤ{a} ⟶ ℤ{b}` has degree `b - a`.
-/
import Canon.CategoryTheory.Preadditive.Graded
import Canon.Lemmas.CategoryTheory.GradedLine

/-!
# The category of graded lines is graded preadditive

`Hom(ℤ{a}, ℤ{b}) = ℤ` is concentrated in degree `b - a`.
-/

open CategoryTheory

namespace CategoryTheory.GradedLine

open GradedPreadditive

/-- The grading of the hom groups of graded lines: `Hom(ℤ{a}, ℤ{b})` is concentrated in degree
`b - a`. -/
instance : GradedPreadditive GradedLine where
  homDeg a b s := if s = b.n - a.n then ⊤ else ⊥
  isInternal a b := isInternal_ite_top_bot _ _
  id_mem a := by simp
  comp_mem {a b c s t f g} hf hg := by
    by_cases hs : s = b.n - a.n
    · by_cases ht : t = c.n - b.n
      · rw [if_pos (by rw [hs, ht]; ring)]
        exact AddSubgroup.mem_top _
      · rw [if_neg ht, AddSubgroup.mem_bot] at hg
        rw [hg, Limits.comp_zero]
        exact zero_mem _
    · rw [if_neg hs, AddSubgroup.mem_bot] at hf
      rw [hf, Limits.zero_comp]
      exact zero_mem _

/-- A morphism `f : ℤ{a} ⟶ ℤ{b}` has degree `s` exactly when `s = b - a` or `f = 0`. -/
theorem mem_homDeg_iff {a b : GradedLine} (f : a ⟶ b) (s : ℤ) :
    f ∈ homDeg a b s ↔ s = b.n - a.n ∨ f = 0 := by
  show f ∈ (if s = b.n - a.n then ⊤ else ⊥ : AddSubgroup (a ⟶ b)) ↔ _
  by_cases h : s = b.n - a.n
  · simp [h]
  · simp [h]

end CategoryTheory.GradedLine
