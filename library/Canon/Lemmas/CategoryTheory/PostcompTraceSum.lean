import Canon.Lemmas.CategoryTheory.PostcompTrace

/-!
# Traces of post-composition over a decomposition of the identity

In a category that is linear over a field `k`, let the identity of an object `W` be a finite
sum of morphisms `p j ≫ i j` through objects `V j`.  Then the trace of post-composition with an
endomorphism `b` of `W` on a space of morphisms `s ⟶ W` is the sum over `j` of the traces of
post-composition with `i j ≫ b ≫ p j` on `s ⟶ V j`
(`CategoryTheory.Linear.trace_rightComp_eq_sum`), and when `i j ≫ p j` is the identity of
`V j`, the dimension of `s ⟶ W` is the sum of the dimensions of the `s ⟶ V j`
(`CategoryTheory.Linear.finrank_hom_eq_sum`).  No orthogonality of the summands is needed.
-/

universe w v u

open CategoryTheory

namespace CategoryTheory.Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If the identity of `W` is the sum of the morphisms `p j ≫ i j` through objects `V j`, the
trace of post-composition with `b : W ⟶ W` on `s ⟶ W` is the sum of the traces of
post-composition with `i j ≫ b ≫ p j` on `s ⟶ V j`. -/
theorem trace_rightComp_eq_sum {J : Type*} [Fintype J] {W : C} {V : J → C} (p : ∀ j, W ⟶ V j)
    (i : ∀ j, V j ⟶ W) (hsum : ∑ j, p j ≫ i j = 𝟙 W) (s : C) [Module.Finite k (s ⟶ W)]
    [∀ j, Module.Finite k (s ⟶ V j)] (b : W ⟶ W) :
    LinearMap.trace k (s ⟶ W) (rightComp k s b) =
      ∑ j, LinearMap.trace k (s ⟶ V j) (rightComp k s (i j ≫ b ≫ p j)) := by
  have h1 : rightComp k s b = ∑ j, rightComp k s (i j ≫ b) ∘ₗ rightComp k s (p j) := by
    ext x
    rw [rightComp_apply, LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, rightComp_apply]
    calc x ≫ b = x ≫ (∑ j, p j ≫ i j) ≫ b := by rw [hsum, Category.id_comp]
      _ = ∑ j, (x ≫ p j) ≫ i j ≫ b := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.trace_comp_comm']
  congr 1
  ext x
  simp only [LinearMap.comp_apply, rightComp_apply, Category.assoc]

/-- If the identity of `W` is the sum of the morphisms `p j ≫ i j` through objects `V j`, each
`i j` being a section of `p j`, the dimension of `s ⟶ W` is the sum of the dimensions of the
spaces `s ⟶ V j`. -/
theorem finrank_hom_eq_sum [CharZero k] {J : Type*} [Fintype J] {W : C} {V : J → C}
    (p : ∀ j, W ⟶ V j) (i : ∀ j, V j ⟶ W) (hsum : ∑ j, p j ≫ i j = 𝟙 W)
    (hid : ∀ j, i j ≫ p j = 𝟙 (V j)) (s : C) [Module.Finite k (s ⟶ W)]
    [∀ j, Module.Finite k (s ⟶ V j)] :
    Module.finrank k (s ⟶ W) = ∑ j, Module.finrank k (s ⟶ V j) := by
  apply Nat.cast_injective (R := k)
  rw [← trace_rightComp_id, trace_rightComp_eq_sum p i hsum s (𝟙 W), Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.id_comp, hid, trace_rightComp_id]

end CategoryTheory.Linear
