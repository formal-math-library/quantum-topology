/-
Functors of several variables that are linear in each of them.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.EqToHom

/-!
# Functors that are linear in each variable

A functor on a product of linear categories is multilinear when its value on a family of morphisms
is linear in each member of the family, the others being kept.

## Main definitions

* `CategoryTheory.Functor.IsSlotwiseLinear`: the condition.

## Main statements

* `CategoryTheory.Pi.exists_split`: a factorisation in one slot factors a family of morphisms.
-/

open Function

universe w

noncomputable section

namespace CategoryTheory

variable {ι : Type*} {D : ι → Type*} [∀ i, Category (D i)]

/-- A factorisation of one member of a family of morphisms factors the family, the other members
being composed with identities. -/
theorem Pi.exists_split [DecidableEq ι] {P Q : ∀ i, D i} (f : P ⟶ Q) (j : ι) {A : D j}
    (g : P j ⟶ A) (h : A ⟶ Q j) (e : f j = g ≫ h) :
    ∃ (R : ∀ i, D i) (hR : R j = A) (hR' : ∀ i, i ≠ j → R i = Q i) (f₁ : P ⟶ R) (f₂ : R ⟶ Q),
      f₁ ≫ f₂ = f ∧ f₁ j = g ≫ eqToHom hR.symm ∧ f₂ j = eqToHom hR ≫ h ∧
        ∀ i (hi : i ≠ j), f₁ i = f i ≫ eqToHom (hR' i hi).symm ∧ f₂ i = eqToHom (hR' i hi) := by
  have hR : update Q j A j = A := update_self ..
  have hR' : ∀ i, i ≠ j → update Q j A i = Q i := fun i hi => update_of_ne hi ..
  refine ⟨update Q j A, hR, hR',
    fun i => if hi : i = j then
        (hi.symm ▸ (g ≫ eqToHom hR.symm) : P i ⟶ update Q j A i)
      else f i ≫ eqToHom (hR' i hi).symm,
    fun i => if hi : i = j then (hi.symm ▸ (eqToHom hR ≫ h) : update Q j A i ⟶ Q i)
      else eqToHom (hR' i hi),
    ?_, by simp, by simp, fun i hi => ⟨dif_neg hi, dif_neg hi⟩⟩
  funext i
  by_cases hi : i = j
  · subst hi
    simp [e]
  · simp [hi]

variable [∀ i, Preadditive (D i)] {E : Type*} [Category E] [Preadditive E] (k : Type w) [Semiring k]

/-- A functor on a product of linear categories is linear in each variable. -/
structure Functor.IsSlotwiseLinear [DecidableEq ι] [∀ i, CategoryTheory.Linear k (D i)]
    [CategoryTheory.Linear k E]
    (G : (∀ i, D i) ⥤ E) : Prop where
  map_update_add {P Q : ∀ i, D i} (f : P ⟶ Q) (j : ι) (g g' : P j ⟶ Q j) :
    G.map (update f j (g + g')) = G.map (update f j g) + G.map (update f j g')
  map_update_smul {P Q : ∀ i, D i} (f : P ⟶ Q) (j : ι) (a : k) (g : P j ⟶ Q j) :
    G.map (update f j (a • g)) = a • G.map (update f j g)

variable {k} [∀ i, CategoryTheory.Linear k (D i)] [CategoryTheory.Linear k E]

/-- A multilinear functor vanishes on a family with a zero member. -/
theorem Functor.IsSlotwiseLinear.map_update_zero [DecidableEq ι] {G : (∀ i, D i) ⥤ E}
    (hG : G.IsSlotwiseLinear k) {P Q : ∀ i, D i} (f : P ⟶ Q) (j : ι) :
    G.map (update f j 0) = 0 := by
  simpa using hG.map_update_smul f j (0 : k) 0

/-- A multilinear functor respects linear combinations in one variable. -/
theorem Functor.IsSlotwiseLinear.map_update_sum [DecidableEq ι] {G : (∀ i, D i) ⥤ E}
    (hG : G.IsSlotwiseLinear k) {P Q : ∀ i, D i} (f : P ⟶ Q) (j : ι) {α : Type*} (s : Finset α)
    (a : α → k) (g : α → (P j ⟶ Q j)) :
    G.map (update f j (∑ x ∈ s, a x • g x)) = ∑ x ∈ s, a x • G.map (update f j (g x)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hG.map_update_zero f j
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, hG.map_update_add, hG.map_update_smul, ih]

/-- A multilinear functor followed by a linear functor is multilinear. -/
theorem Functor.IsSlotwiseLinear.comp [DecidableEq ι] {G : (∀ i, D i) ⥤ E}
    (hG : G.IsSlotwiseLinear k) {E' : Type*} [Category E'] [Preadditive E']
    [CategoryTheory.Linear k E'] (Φ : E ⥤ E') [Φ.Additive] [Φ.Linear k] :
    (G ⋙ Φ).IsSlotwiseLinear k where
  map_update_add f j g g' := by
    simp only [Functor.comp_map, hG.map_update_add, Functor.map_add]
  map_update_smul f j a g := by
    simp only [Functor.comp_map, hG.map_update_smul, Functor.map_smul]

end CategoryTheory

end
