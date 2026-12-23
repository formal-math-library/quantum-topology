import Canon.CategoryTheory.Bicategory.Adjunctible

/-!
# A chain of adjoints gives all adjoints

* `CategoryTheory.Bicategory.HasAllAdjoints.of_chain`: every member of a family of 1-cells
  indexed by the integers in which each is left adjoint to the next has all adjoints.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The members of a chain `⋯ ⊣ f n ⊣ g n ⊣ f (n + 1) ⊣ ⋯` indexed by the integers have all
adjoints. -/
theorem HasAllAdjoints.of_chain {a b : B} (f : ℤ → (a ⟶ b)) (g : ℤ → (b ⟶ a))
    (adj : ∀ n, f n ⊣ g n) (adj' : ∀ n, g n ⊣ f (n + 1)) (n : ℤ) : HasAllAdjoints (f n) := by
  refine ⟨fun x y h => (x = a ∧ y = b ∧ ∃ m, h ≍ f m) ∨ (x = b ∧ y = a ∧ ∃ m, h ≍ g m), ?_,
    Or.inl ⟨rfl, rfl, n, HEq.rfl⟩⟩
  rintro x y h (⟨rfl, rfl, m, hm⟩ | ⟨rfl, rfl, m, hm⟩) <;> cases eq_of_heq hm
  · refine ⟨⟨g (m - 1), Or.inr ⟨rfl, rfl, m - 1, HEq.rfl⟩, ?_⟩,
      ⟨g m, Or.inr ⟨rfl, rfl, m, HEq.rfl⟩, ⟨adj m⟩⟩⟩
    have h := adj' (m - 1)
    rw [Int.sub_add_cancel] at h
    exact ⟨h⟩
  · exact ⟨⟨f m, Or.inl ⟨rfl, rfl, m, HEq.rfl⟩, ⟨adj m⟩⟩,
      ⟨f (m + 1), Or.inl ⟨rfl, rfl, m + 1, HEq.rfl⟩, ⟨adj' m⟩⟩⟩

end CategoryTheory.Bicategory
