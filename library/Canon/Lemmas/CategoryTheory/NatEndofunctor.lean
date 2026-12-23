/-
Two endofunctors of the ordered set of natural numbers with one-sided inverses.
-/
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Predecessor and successor as endofunctors of the natural numbers

In Mathlib's terms alone. The ordered set `ℕ` is a category, and its endofunctors form a
monoidal category under composition. The functors `n ↦ n - 1` and `n ↦ n + 1` are adjoint,
and the second followed by the first is the identity, but neither is an equivalence. They
separate one-sided from two-sided notions of inverse in a monoidal category:

* `CategoryTheory.natPredFunctor_exists_exactPairing_isIso_evaluation`: `n ↦ n - 1` has a
  right dual whose evaluation is an isomorphism;
* `CategoryTheory.natSuccFunctor_exists_tensorIso`: `n ↦ n + 1` has a right inverse;
* `CategoryTheory.natPredFunctor_not_isEquivalence`,
  `CategoryTheory.natSuccFunctor_not_isEquivalence`.
-/

namespace CategoryTheory

open MonoidalCategory

/-- The endofunctor `n ↦ n - 1` of the category of the ordered set of natural numbers. -/
def natPredFunctor : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n : ℕ => n - 1) fun _ _ h => Nat.sub_le_sub_right h 1

/-- The endofunctor `n ↦ n + 1` of the category of the ordered set of natural numbers. -/
def natSuccFunctor : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n : ℕ => n + 1) fun _ _ h => Nat.add_le_add_right h 1

/-- The functor `n ↦ n - 1` is not an equivalence: it is not full, since it sends both `0`
and `1` to `0`. -/
theorem natPredFunctor_not_isEquivalence : ¬ natPredFunctor.IsEquivalence := by
  intro h
  have f : natPredFunctor.obj 1 ⟶ natPredFunctor.obj 0 := homOfLE (le_refl 0)
  exact absurd (leOfHom (natPredFunctor.preimage f)) (by decide)

/-- The functor `n ↦ n + 1` is not an equivalence: `0` is not isomorphic to a successor. -/
theorem natSuccFunctor_not_isEquivalence : ¬ natSuccFunctor.IsEquivalence := by
  intro h
  have e : natSuccFunctor.obj (natSuccFunctor.objPreimage 0) ≅ 0 :=
    natSuccFunctor.objObjPreimageIso 0
  exact absurd (leOfHom e.hom) (Nat.not_succ_le_zero _)

/-- Adding one and then subtracting one is the identity functor. -/
def natSuccCompPredIso : natSuccFunctor ⋙ natPredFunctor ≅ 𝟭 ℕ :=
  NatIso.ofComponents (fun n => eqToIso (by change n + 1 - 1 = n; omega))
    (fun _ => Subsingleton.elim _ _)

section End

attribute [local instance] endofunctorMonoidalCategory

/-- Among the endofunctors of the ordered set of natural numbers, with composition as tensor
product, `n ↦ n + 1` is right dual to `n ↦ n - 1` (this is the Galois connection
`m - 1 ≤ n ↔ m ≤ n + 1`), and the evaluation of this pairing is an isomorphism. -/
theorem natPredFunctor_exists_exactPairing_isIso_evaluation :
    ∃ (Y : ℕ ⥤ ℕ) (_ : ExactPairing natPredFunctor Y), IsIso (ε_ natPredFunctor Y) := by
  let p : ExactPairing natPredFunctor natSuccFunctor :=
    { coevaluation' :=
        { app := fun n => homOfLE (by change n ≤ n - 1 + 1; omega)
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      evaluation' := natSuccCompPredIso.hom
      coevaluation_evaluation' := by
        ext n
        exact Subsingleton.elim _ _
      evaluation_coevaluation' := by
        ext n
        exact Subsingleton.elim _ _ }
  exact ⟨natSuccFunctor, p, natSuccCompPredIso.isIso_hom⟩

/-- Among the endofunctors of the ordered set of natural numbers, `n ↦ n - 1` is a right
inverse of `n ↦ n + 1` for composition. -/
theorem natSuccFunctor_exists_tensorIso :
    ∃ Y : ℕ ⥤ ℕ, Nonempty (natSuccFunctor ⊗ Y ≅ 𝟙_ (ℕ ⥤ ℕ)) :=
  ⟨natPredFunctor, ⟨natSuccCompPredIso⟩⟩

end End

end CategoryTheory
