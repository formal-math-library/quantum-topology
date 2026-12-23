import Canon.Lemmas.ComplementaryLemmas.PlaneCorrespondence.Space
import Mathlib.RingTheory.FinitePresentation

/-!
# The correspondences between the powers of the plane are closed

The correspondence from `T_x` to `T_x'` is a closed subscheme of `T_x'` of finite presentation, and
so is the composite of two correspondences in the second one.

## Main results

* `ComplementaryLemmas.PlaneCorrespondence.surjective_big`,
  `ComplementaryLemmas.PlaneCorrespondence.surjective_compSnd`: closed embeddings.
* `ComplementaryLemmas.PlaneCorrespondence.finitePresentation_big`,
  `ComplementaryLemmas.PlaneCorrespondence.finitePresentation_compSnd`: finite presentation.
-/

open CategoryTheory MvPolynomial

universe u

namespace ComplementaryLemmas.PlaneCorrespondence

variable {P : Type u} [DecidableEq P] {A B A' B' : Finset P}

/-- Maps that only send coordinates to zero are surjective. -/
theorem surjective_restrict (h : A' ⊆ A) (h' : B' ⊆ B) :
    Function.Surjective (restrict A B A' B').hom := by
  refine Function.RightInverse.surjective (g := fun x => (restrict A' B' A B).hom x) fun x => ?_
  have key := restrict_comp (A := A') (B := B') (A' := A) (B' := B) (A'' := A') (B'' := B')
    (fun _ hp _ => h hp) fun _ hp _ => h' hp
  rw [restrict_self] at key
  exact ConcreteCategory.congr_hom key x

/-- Maps that only send coordinates to zero are of finite presentation. -/
theorem finitePresentation_restrict (h : A' ⊆ A) (h' : B' ⊆ B) :
    (restrict A B A' B').hom.FinitePresentation :=
  RingHom.FinitePresentation.of_finiteType.1
    (RingHom.FiniteType.of_surjective _ (surjective_restrict h h'))

variable {S₀ S₁ S₂ : Finset P}

/-- A correspondence is closed in its end. -/
theorem surjective_big (f : S₀ ⟶ S₁) : Function.Surjective ((planeSpace P).big f).unop.hom :=
  surjective_restrict subset_rfl (leOfHom f)

/-- A composite of correspondences is closed in the second one. -/
theorem surjective_compSnd (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) :
    Function.Surjective ((planeSpace P).compSnd f g).unop.hom :=
  surjective_restrict subset_rfl (leOfHom f)

/-- A correspondence is of finite presentation over its end. -/
theorem finitePresentation_big (f : S₀ ⟶ S₁) :
    ((planeSpace P).big f).unop.hom.FinitePresentation :=
  finitePresentation_restrict subset_rfl (leOfHom f)

/-- A composite of correspondences is of finite presentation over the second one. -/
theorem finitePresentation_compSnd (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) :
    ((planeSpace P).compSnd f g).unop.hom.FinitePresentation :=
  finitePresentation_restrict subset_rfl (leOfHom f)

end ComplementaryLemmas.PlaneCorrespondence
