/-
Matrices between an object with copies of a second object.
-/
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Bordered matrices in an additive envelope

A morphism in the additive envelope `CategoryTheory.Mat_ C` from an object with `a` copies of an
object `U` to an object with `b` copies of `U` has one entry between the two objects, a column, a
row, and entries between copies of `U`. This file treats the matrices whose entries between copies
of `U` vanish; if `a = 0` or `b = 0` these are all matrices.

## Main definitions

* `CategoryTheory.Mat_.bordered`: the matrix with a given corner, column and row.

## Main results

* `CategoryTheory.Mat_.bordered_comp_eq_id_iff`: when two such matrices compose to the identity.
* `CategoryTheory.Mat_.isIso_eqToHom_iff`: invertibility does not change along equalities of the
  objects.
-/

open CategoryTheory

namespace CategoryTheory.Mat_

variable {C : Type*} [Category* C] [Preadditive C]

/-- A matrix between an object `P` with `a` copies of `U` and an object `Q` with `b` copies of `U`
whose entries between copies of `U` vanish. -/
def bordered {P Q U : C} {a b : ℕ} (s : P ⟶ Q) (c : Fin a → (U ⟶ Q)) (e : Fin b → (P ⟶ U)) :
    Mat_.mk (Option (Fin a)) (fun i => i.elim P fun _ => U) ⟶
      Mat_.mk (Option (Fin b)) (fun i => i.elim Q fun _ => U)
  | none, none => s
  | none, some n => e n
  | some n, none => c n
  | some _, some _ => 0

theorem bordered_comp_eq_id_iff {P Q U : C} {a b : ℕ} (s : P ⟶ Q) (c : Fin a → (U ⟶ Q))
    (e : Fin b → (P ⟶ U)) (s' : Q ⟶ P) (f : Fin b → (U ⟶ P)) (g : Fin a → (Q ⟶ U)) :
    bordered s c e ≫ bordered s' f g = 𝟙 _ ↔ s ≫ s' + ∑ n, e n ≫ f n = 𝟙 P ∧
      (∀ n, s ≫ g n = 0) ∧ (∀ n, c n ≫ s' = 0) ∧ ∀ m n, c m ≫ g n = if m = n then 𝟙 U else 0 := by
  have h₁ : (bordered s c e ≫ bordered s' f g) none none = s ≫ s' + ∑ n, e n ≫ f n :=
    Fintype.sum_option fun j => bordered s c e none j ≫ bordered s' f g j none
  have h₂ (n) : (bordered s c e ≫ bordered s' f g) none (some n) = s ≫ g n :=
    (Fintype.sum_option fun j => bordered s c e none j ≫ bordered s' f g j (some n)).trans
      (add_eq_left.2 (Finset.sum_eq_zero fun _ _ => Limits.comp_zero))
  have h₃ (n) : (bordered s c e ≫ bordered s' f g) (some n) none = c n ≫ s' :=
    (Fintype.sum_option fun j => bordered s c e (some n) j ≫ bordered s' f g j none).trans
      (add_eq_left.2 (Finset.sum_eq_zero fun _ _ => Limits.zero_comp))
  have h₄ (m n) : (bordered s c e ≫ bordered s' f g) (some m) (some n) = c m ≫ g n :=
    (Fintype.sum_option fun j => bordered s c e (some m) j ≫ bordered s' f g j (some n)).trans
      (add_eq_left.2 (Finset.sum_eq_zero fun _ _ => Limits.zero_comp))
  let M : Mat_ C := .mk (Option (Fin a)) fun i => i.elim P fun _ => U
  have e₁ : (𝟙 M : M ⟶ M) none none = 𝟙 P := Mat_.id_apply_self M none
  have e₂ (n) : (𝟙 M : M ⟶ M) none (some n) = 0 := Mat_.id_apply_of_ne M none (some n) nofun
  have e₃ (n) : (𝟙 M : M ⟶ M) (some n) none = 0 := Mat_.id_apply_of_ne M (some n) none nofun
  have e₄ (m n) : (𝟙 M : M ⟶ M) (some m) (some n) = if m = n then 𝟙 U else 0 := by
    split_ifs with h
    · subst h
      exact Mat_.id_apply_self M (some m)
    · exact Mat_.id_apply_of_ne M _ _ fun hmn => h (Option.some_injective _ hmn)
  constructor
  · intro h
    rw [h] at h₁ h₂ h₃ h₄
    exact ⟨h₁.symm.trans e₁, fun n => (h₂ n).symm.trans (e₂ n), fun n => (h₃ n).symm.trans (e₃ n),
      fun m n => (h₄ m n).symm.trans (e₄ m n)⟩
  · rintro ⟨H₁, H₂, H₃, H₄⟩
    refine Mat_.hom_ext _ _ fun i j => ?_
    rcases i with _ | i <;> rcases j with _ | j
    · exact h₁.trans (H₁.trans e₁.symm)
    · exact (h₂ j).trans ((H₂ j).trans (e₂ j).symm)
    · exact (h₃ i).trans ((H₃ i).trans (e₃ i).symm)
    · exact (h₄ i j).trans ((H₄ i j).trans (e₄ i j).symm)

/-- If there are no copies of `U` on one of the two sides, every matrix is of this form. -/
theorem eq_bordered {P Q U : C} {a b : ℕ} (h : a = 0 ∨ b = 0)
    (N : Mat_.mk (Option (Fin a)) (fun i => i.elim P fun _ => U) ⟶
      Mat_.mk (Option (Fin b)) (fun i => i.elim Q fun _ => U)) :
    N = bordered (N none none) (fun n => N (some n) none) fun n => N none (some n) := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · rfl
  · rfl
  · have := i.2
    have := j.2
    omega

/-- Invertibility of a matrix does not change along equalities of the objects. -/
theorem isIso_eqToHom_iff {ι κ : Type} [Fintype ι] [Fintype κ] {P P' : ι → C} {Q Q' : κ → C}
    (hP : ∀ i, P' i = P i) (hQ : ∀ j, Q j = Q' j) (M : Mat_.mk ι P ⟶ Mat_.mk κ Q) :
    @IsIso _ _ (Mat_.mk ι P') (Mat_.mk κ Q') (fun i j => eqToHom (hP i) ≫ M i j ≫ eqToHom (hQ j)) ↔
      IsIso M := by
  obtain rfl : P' = P := funext hP
  obtain rfl : Q = Q' := funext hQ
  simp

end CategoryTheory.Mat_
