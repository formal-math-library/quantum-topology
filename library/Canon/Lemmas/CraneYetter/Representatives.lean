/-
Representatives of the simple objects of a braided fusion category for the Crane–Yetter state
sum.
-/
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# Representatives of the simple objects of a braided fusion category

The state sum of Crane, Kauffman and Yetter is formed with a simple object in each class of
simple objects, the unit object in its own class, with the scalars as endomorphisms and
non-zero dimensions, and with bases of the coupling spaces.

* `TensorCat.exists_representatives_of_isFusion`: a braided fusion category over an
  algebraically closed field has such a family, for every automorphism `θ` of the identity
  functor.
-/

open CategoryTheory MonoidalCategory Module

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- A braided fusion category over an algebraically closed field has a family of simple
objects, one in each class of simple objects, that contains the unit object, with the scalars
as endomorphisms and non-zero dimensions with respect to any automorphism `θ` of the identity
functor; the coupling spaces of the family have bases. -/
theorem exists_representatives_of_isFusion :
    ∃ (S : SimpleClass C → C)
      (_ : ∀ a b c : SimpleClass C,
        Basis (Fin (finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c)),
      (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
        (∃ a, S a = 𝟙_ C) ∧
        (∀ a, finrank k (S a ⟶ S a) = 1) ∧
        (∀ a, ribbonScalarDim k θ (S a) ≠ 0) := by
  classical
  have hunit := IsFusion.simple_unit k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsLocallyFinite.hasKernels k C
  let S : SimpleClass C → C := fun a => if a = SimpleClass.mk (𝟙_ C) then 𝟙_ C else a.out
  have hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a := fun a => by
    by_cases h : a = SimpleClass.mk (𝟙_ C)
    · have e : S a = 𝟙_ C := if_pos h
      rw [e]
      exact ⟨hunit, h.symm⟩
    · have e : S a = a.out := if_neg h
      rw [e]
      exact ⟨inferInstance, SimpleClass.mk_out a⟩
  refine ⟨S, fun _ _ _ => Module.finBasis k _, hS, ⟨SimpleClass.mk (𝟙_ C), if_pos rfl⟩,
    fun a => ?_, fun a => ?_⟩
  · obtain ⟨hs, -⟩ := hS a
    exact finrank_endomorphism_simple_eq_one k (S a)
  · obtain ⟨hs, -⟩ := hS a
    exact ribbonScalarDim_ne_zero k θ (S a)

end TensorCat
