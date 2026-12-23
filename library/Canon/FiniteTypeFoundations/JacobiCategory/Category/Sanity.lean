import Canon.FiniteTypeFoundations.JacobiCategory.Category
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PairingValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PartsValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree

/-!
# Tests for the category of top-substantial diagrams

The tensor product is the juxtaposition of series with the second factor to the right.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi CategoryTheory MonoidalCategory DiagramSpace

namespace JacobiCategoryCategorySanity

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The tensor product adds the numbers and juxtaposes the series; its unit is `0`. -/
theorem monoidal_operations {a a' b b' : TsACat k} (x : a ⟶ b) (y : a' ⟶ b') :
    x ⊗ₘ y = TsA.tensor x y ∧
      TsAObj.genus (k := k) (a ⊗ a' : TsACat k) =
        TsAObj.genus (k := k) a + TsAObj.genus (k := k) a' ∧
      TsAObj.genus (k := k) (𝟙_ (TsACat k) : TsACat k) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The category is strict: tensoring is associative and unital on objects, and the associator and
the unitors are the identifications along these equalities. -/
theorem strict (a b c : TsACat k) :
    ∃ (h : (a ⊗ b) ⊗ c = a ⊗ (b ⊗ c)) (hl : 𝟙_ (TsACat k) ⊗ a = a)
      (hr : a ⊗ 𝟙_ (TsACat k) = a),
      (α_ a b c).hom = eqToHom h ∧ (λ_ a).hom = eqToHom hl ∧ (ρ_ a).hom = eqToHom hr :=
  ⟨TsAObj.ext (k := k) (Nat.add_assoc _ _ _), TsAObj.ext (k := k) (Nat.zero_add _),
    TsAObj.ext (k := k) (Nat.add_zero _),
    rfl, rfl, rfl⟩

/-- The strut from the top colour to the bottom colour, as an endomorphism of `1`. -/
def strutEnd : (TsAObj.of 1 : TsAObj ℚ) ⟶ TsAObj.of 1 :=
  ⟨GradedCompletion.ofHomogeneous (degreePart ℚ (Fin 1 ⊕ Fin 1)) 1
      ⟨strut ℚ (Sum.inl 0) (Sum.inr 0), strut_mem_degreePart _ _⟩, by
    refine JacobiSeries.mem_substantial.mpr fun d => ?_
    rw [GradedCompletion.component_ofHomogeneous]
    split_ifs
    · exact of_mem_substantialPart (V := Empty) (L := Fin 2) (by simp [isSubstantial_strut_iff])
    · exact Submodule.zero_mem _⟩

/-- Tensoring two of them gives the two struts side by side. -/
theorem component_two_strutEnd_tensor :
    GradedCompletion.component _ 2
      ((TsACat.monoidalCategory (k := ℚ)).tensorHom strutEnd strutEnd).1 =
      strut ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inr 0) * strut ℚ (Sum.inl 1) (Sum.inr 1) := by
  show GradedCompletion.component _ 2
    (TsA.tensor (g := 1) (f := 1) (g' := 1) (f' := 1) strutEnd strutEnd).1 = _
  simp only [TsA.tensor, strutEnd, GradedCompletion.component_mul, JacobiSeries.recolour,
    GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous]
  rw [Finset.sum_eq_single (1, 1)]
  · simp only [if_true, recolour_strut]
    rfl
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    rcases p with ⟨a, b⟩
    rcases (show a ≠ 1 ∨ b ≠ 1 by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hne (Prod.ext hc.1 hc.2)) with ha | hb
    · simp [ha]
    · simp [hb]
  · simp

/-- The structure is the one that the instance gives, and it is strict in the shifted colours. -/
theorem monoidalCategory_tensorHom :
    GradedCompletion.component _ 2
        ((TsACat.monoidalCategory (k := ℚ)).tensorHom strutEnd strutEnd).1 =
      strut ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inr 0) * strut ℚ (Sum.inl 1) (Sum.inr 1) :=
  component_two_strutEnd_tensor

/-- The first factor keeps its colours: an empty diagram before a strut moves the strut to the
second colours. -/
theorem monoidalCategory_tensorHom_shift
    (h : strut ℚ (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) ∈ degreePart ℚ (Fin 1 ⊕ Fin 1) 1)
    (hx : GradedCompletion.ofHomogeneous _ 1 ⟨_, h⟩ ∈ topSubstantial ℚ 1 1)
    (h1 : (1 : JacobiSeries ℚ (Fin 1 ⊕ Fin 1)) ∈ topSubstantial ℚ 1 1) :
    GradedCompletion.component _ 1
        ((TsACat.monoidalCategory (k := ℚ)).tensorHom (X₁ := TsAObj.of (k := ℚ) 1) (Y₁ := TsAObj.of (k := ℚ) 1) (X₂ := TsAObj.of (k := ℚ) 1)
          (Y₂ := TsAObj.of (k := ℚ) 1) (⟨_, h1⟩ : TsA ℚ 1 1) (⟨_, hx⟩ : TsA ℚ 1 1)).1 =
      strut ℚ (Sum.inl 1 : Fin 2 ⊕ Fin 2) (Sum.inr 1) := by
  show GradedCompletion.component _ 1
    (TsA.tensor (⟨_, h1⟩ : TsA ℚ 1 1) (⟨_, hx⟩ : TsA ℚ 1 1)).1 = _
  simp only [TsA.tensor, map_one, one_mul, JacobiSeries.recolour, GradedCompletion.component_map,
    GradedCompletion.component_ofHomogeneous_self, recolour_strut]
  rfl

/-- The monoidal structure is strict, with unit `0`. -/
theorem monoidalCategory_unit :
    TsAObj.genus (k := ℚ) (TsACat.monoidalCategory (k := ℚ)).tensorUnit = 0 ∧
      TsAObj.genus (k := ℚ) ((TsACat.monoidalCategory (k := ℚ)).tensorObj (TsAObj.of (k := ℚ) 2) (TsAObj.of (k := ℚ) 3)) = 5 :=
  ⟨rfl, rfl⟩

end JacobiCategoryCategorySanity

end FiniteTypeFoundations

end
