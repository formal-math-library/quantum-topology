/-
The cube that a functor on a product of categories makes of morphisms.
-/
import Canon.Lemmas.BarNatan.CubeComplex

/-!
# The cube of a functor on a product of categories

Let a functor on a product of categories be given and, in each of the categories, two objects and a
morphism from the first to the second.  The values of the functor at the choices of one of the two
objects in every category form a commutative cube.

## Main results

* `BarNatan.isCommCube_map`: the cube is commutative.
-/

open CategoryTheory

namespace BarNatan

universe v v' u u'

variable {ι : Type} [Fintype ι]

/-- Two consecutive edges of the cube do not change the same coordinate. -/
theorem IsCubeEdge.eq_or_eq {s s' s'' : ι → Bool} (h : IsCubeEdge s s') (h' : IsCubeEdge s' s'')
    (i : ι) : s i = s' i ∨ s' i = s'' i := by
  have h₁ := h.1 i
  have h₂ := h'.1 i
  revert h₁ h₂
  cases s i <;> cases s' i <;> cases s'' i <;> simp

/-- The values of a functor on a product of categories at the choices of one of two objects in every
category form a commutative cube, if the morphism from each of the objects to itself is the
identity. -/
theorem isCommCube_map {A : ι → Type u} [∀ i, Category.{v} (A i)] {E : Type u'}
    [Category.{v'} E] (F : (∀ i, A i) ⥤ E) {X : ∀ i, Bool → A i} (e : ∀ i b b', X i b ⟶ X i b')
    (he : ∀ i b, e i b b = 𝟙 (X i b)) :
    IsCommCube fun s s' : ι → Bool =>
      F.map (X := fun i => X i (s i)) (Y := fun i => X i (s' i)) fun i => e i (s i) (s' i) := by
  have key : ∀ s s' s'' : ι → Bool, IsCubeEdge s s' → IsCubeEdge s' s'' →
      F.map (X := fun i => X i (s i)) (Y := fun i => X i (s' i)) (fun i => e i (s i) (s' i)) ≫
        F.map (X := fun i => X i (s' i)) (Y := fun i => X i (s'' i)) (fun i => e i (s' i) (s'' i)) =
      F.map (X := fun i => X i (s i)) (Y := fun i => X i (s'' i)) fun i => e i (s i) (s'' i) := by
    intro s s' s'' h h'
    rw [← F.map_comp]
    congr 1
    funext i
    change e i (s i) (s' i) ≫ e i (s' i) (s'' i) = _
    rcases h.eq_or_eq h' i with hi | hi
    · rw [← hi, he, Category.id_comp]
    · rw [← hi, he, Category.comp_id]
  exact fun s s₁ s₂ t h₁ h₂ h₃ h₄ => (key s s₁ t h₁ h₂).trans (key s s₂ t h₃ h₄).symm

end BarNatan
