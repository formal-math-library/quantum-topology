import Canon.CategoryTheory.Monoidal.Rigid.Dagger
import Mathlib.Data.Fin.Tuple.NatAntidiagonal


namespace CategoryTheory

open MonoidalCategory

universe v u

structure BraidedDeformation (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [SymmetricCategory C] where
  assoc : ℕ → ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)
  assocInv : ℕ → ∀ X Y Z : C, X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z
  assoc_zero : ∀ X Y Z : C, assoc 0 X Y Z = (α_ X Y Z).hom
  assocInv_zero : ∀ X Y Z : C, assocInv 0 X Y Z = (α_ X Y Z).inv
  assoc_naturality_left : ∀ (n : ℕ) {X X' : C} (f : X ⟶ X') (Y Z : C),
    (f ▷ Y) ▷ Z ≫ assoc n X' Y Z = assoc n X Y Z ≫ f ▷ (Y ⊗ Z)
  assoc_naturality_middle : ∀ (n : ℕ) (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C),
    (X ◁ f) ▷ Z ≫ assoc n X Y' Z = assoc n X Y Z ≫ X ◁ (f ▷ Z)
  assoc_naturality_right : ∀ (n : ℕ) (X Y : C) {Z Z' : C} (f : Z ⟶ Z'),
    (X ⊗ Y) ◁ f ≫ assoc n X Y Z' = assoc n X Y Z ≫ X ◁ (Y ◁ f)
  assocInv_naturality_left : ∀ (n : ℕ) {X X' : C} (f : X ⟶ X') (Y Z : C),
    f ▷ (Y ⊗ Z) ≫ assocInv n X' Y Z = assocInv n X Y Z ≫ (f ▷ Y) ▷ Z
  assocInv_naturality_middle : ∀ (n : ℕ) (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C),
    X ◁ (f ▷ Z) ≫ assocInv n X Y' Z = assocInv n X Y Z ≫ (X ◁ f) ▷ Z
  assocInv_naturality_right : ∀ (n : ℕ) (X Y : C) {Z Z' : C} (f : Z ⟶ Z'),
    X ◁ (Y ◁ f) ≫ assocInv n X Y Z' = assocInv n X Y Z ≫ (X ⊗ Y) ◁ f
  assoc_assocInv : ∀ (n : ℕ) (X Y Z : C),
    ∑ p ∈ Finset.antidiagonal n, assoc p.1 X Y Z ≫ assocInv p.2 X Y Z =
      if n = 0 then 𝟙 _ else 0
  assocInv_assoc : ∀ (n : ℕ) (X Y Z : C),
    ∑ p ∈ Finset.antidiagonal n, assocInv p.1 X Y Z ≫ assoc p.2 X Y Z =
      if n = 0 then 𝟙 _ else 0
  pentagon : ∀ (n : ℕ) (W X Y Z : C),
    ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n,
        assoc (t 0) W X Y ▷ Z ≫ assoc (t 1) W (X ⊗ Y) Z ≫ W ◁ assoc (t 2) X Y Z =
      ∑ p ∈ Finset.antidiagonal n, assoc p.1 (W ⊗ X) Y Z ≫ assoc p.2 W X (Y ⊗ Z)
  triangle : ∀ (n : ℕ) (X Y : C),
    assoc n X (𝟙_ C) Y ≫ X ◁ (λ_ Y).hom = if n = 0 then (ρ_ X).hom ▷ Y else 0
  braid : ℕ → ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X
  braid_zero : ∀ X Y : C, braid 0 X Y = (β_ X Y).hom
  braid_naturality_right : ∀ (n : ℕ) (X : C) {Y Z : C} (f : Y ⟶ Z),
    X ◁ f ≫ braid n X Z = braid n X Y ≫ f ▷ X
  braid_naturality_left : ∀ (n : ℕ) {X Y : C} (f : X ⟶ Y) (Z : C),
    f ▷ Z ≫ braid n Y Z = braid n X Z ≫ Z ◁ f
  hexagon_forward : ∀ (n : ℕ) (X Y Z : C),
    ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n,
        assoc (t 0) X Y Z ≫ braid (t 1) X (Y ⊗ Z) ≫ assoc (t 2) Y Z X =
      ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n,
        braid (t 0) X Y ▷ Z ≫ assoc (t 1) Y X Z ≫ Y ◁ braid (t 2) X Z
  hexagon_reverse : ∀ (n : ℕ) (X Y Z : C),
    ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n,
        assocInv (t 0) X Y Z ≫ braid (t 1) (X ⊗ Y) Z ≫ assocInv (t 2) Z X Y =
      ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n,
        X ◁ braid (t 0) Y Z ≫ assocInv (t 1) X Z Y ≫ braid (t 2) X Z ▷ Y

def BraidingDeformation.toBraidedDeformation {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C]
    (D : BraidingDeformation C) : BraidedDeformation C :=
  have vec : ∀ t : Fin 3 → ℕ, ![t 0, t 1, t 2] = t := fun t => by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨k + 3, h⟩ => exact (by omega : False).elim
  have triple : ∀ {M : Type v} [AddCommMonoid M] (n : ℕ) (g : (Fin 3 → ℕ) → M),
      ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n, g t =
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, g ![p.1, q.1, q.2] := by
    intro M _ n g
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun t _ => ⟨(t 0, t 1 + t 2), (t 1, t 2)⟩)
      (fun x _ => ![x.1.1, x.2.1, x.2.2]) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at ht
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]
      omega
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      omega
    · intro t _
      exact vec t
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      obtain rfl : b = c + d := hx.2.symm
      rfl
    · intro t _
      exact congrArg g (vec t).symm
  { assoc := fun n X Y Z => if n = 0 then (α_ X Y Z).hom else 0
    assocInv := fun n X Y Z => if n = 0 then (α_ X Y Z).inv else 0
    assoc_zero := fun X Y Z => if_pos rfl
    assocInv_zero := fun X Y Z => if_pos rfl
    assoc_naturality_left := by rintro (_ | n) X X' f Y Z <;> simp
    assoc_naturality_middle := by rintro (_ | n) X Y Y' f Z <;> simp
    assoc_naturality_right := by rintro (_ | n) X Y Z Z' f <;> simp
    assocInv_naturality_left := by rintro (_ | n) X X' f Y Z <;> simp
    assocInv_naturality_middle := by rintro (_ | n) X Y Y' f Z <;> simp
    assocInv_naturality_right := by rintro (_ | n) X Y Z Z' f <;> simp
    assoc_assocInv := by
      rintro (_ | n) X Y Z
      · simp
      · rw [Finset.sum_eq_zero]
        · simp
        · rintro ⟨i, j⟩ hij
          rw [Finset.mem_antidiagonal] at hij
          rcases i with _ | i
          · have hj : j ≠ 0 := by omega
            simp [hj]
          · simp
    assocInv_assoc := by
      rintro (_ | n) X Y Z
      · simp
      · rw [Finset.sum_eq_zero]
        · simp
        · rintro ⟨i, j⟩ hij
          rw [Finset.mem_antidiagonal] at hij
          rcases i with _ | i
          · have hj : j ≠ 0 := by omega
            simp [hj]
          · simp
    pentagon := by
      rintro (_ | n) W X Y Z
      · rw [Finset.Nat.antidiagonalTuple_zero_right]
        simp [MonoidalCategory.pentagon]
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · rintro ⟨i, j⟩ hij
          rw [Finset.mem_antidiagonal] at hij
          rcases i with _ | i
          · have hj : j ≠ 0 := by omega
            simp [hj]
          · simp
        · intro t ht
          rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at ht
          by_cases h0 : t 0 = 0
          · by_cases h1 : t 1 = 0
            · have h2 : t 2 ≠ 0 := by omega
              simp [h2]
            · simp [h1]
          · simp [h0]
    triangle := by
      rintro (_ | n) X Y
      · simp
      · simp
    braid := D.coeff
    braid_zero := D.coeff_zero
    braid_naturality_right := D.naturality_right
    braid_naturality_left := D.naturality_left
    hexagon_forward := by
      intro n X Y Z
      rw [triple, triple]
      rw [Finset.sum_eq_single (0, n), Finset.sum_eq_single (n, 0)]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, ↓reduceIte]
        rw [D.hexagon_forward n X Y Z]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (0, p.2)]
          · simp
          · rintro ⟨i, j⟩ _ hne
            have hi : i ≠ 0 := fun h => hne (by
              simp_all [Finset.mem_antidiagonal])
            simp [hi]
          · intro h
            exact absurd (by simp) h
      · rintro ⟨i, j⟩ _ hne
        have hj : j ≠ 0 := fun h => hne (by
          simp_all [Finset.mem_antidiagonal])
        simp [hj]
      · intro h
        exact absurd (by simp) h
      · rintro ⟨i, j⟩ _ hne
        have hi : i ≠ 0 := fun h => hne (by
          simp_all [Finset.mem_antidiagonal])
        rw [Finset.sum_eq_zero]
        intro q _
        simp [hi]
      · intro h
        exact absurd (by simp) h
    hexagon_reverse := by
      intro n X Y Z
      rw [triple, triple]
      rw [Finset.sum_eq_single (0, n), Finset.sum_eq_single (n, 0)]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, ↓reduceIte]
        rw [D.hexagon_reverse n X Y Z]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (0, p.2)]
          · simp
          · rintro ⟨i, j⟩ _ hne
            have hi : i ≠ 0 := fun h => hne (by
              simp_all [Finset.mem_antidiagonal])
            simp [hi]
          · intro h
            exact absurd (by simp) h
      · rintro ⟨i, j⟩ _ hne
        have hj : j ≠ 0 := fun h => hne (by
          simp_all [Finset.mem_antidiagonal])
        simp [hj]
      · intro h
        exact absurd (by simp) h
      · rintro ⟨i, j⟩ _ hne
        have hi : i ≠ 0 := fun h => hne (by
          simp_all [Finset.mem_antidiagonal])
        rw [Finset.sum_eq_zero]
        intro q _
        simp [hi]
      · intro h
        exact absurd (by simp) h }

end CategoryTheory
