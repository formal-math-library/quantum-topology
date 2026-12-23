/-
The data of the Crane–Yetter state sum for finite-dimensional vector spaces.
-/
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.Modular

/-!
# Representatives of the simple objects of finite-dimensional vector spaces

The state sum of Crane, Kauffman and Yetter is computed with a family of representatives of
the simple objects and bases of the coupling spaces.  For finite-dimensional vector spaces
with the trivial twist there is one class of simple objects, represented by the unit object,
of dimension `1`.

* `TensorCat.fgModuleCat_exists_representatives`: the family with value the unit object
  satisfies the requirements of the state sum, and the coupling spaces have bases.
-/

universe u

open CategoryTheory MonoidalCategory Module

namespace TensorCat

variable (k : Type u) [Field k]

/-- For finite-dimensional vector spaces with the trivial twist, the family of simple objects
with value the unit object on the one class of simple objects represents every class, contains
the unit object, has the scalars as endomorphisms and non-zero dimensions, the sum of the
squares of its dimensions is not zero, and its coupling spaces have bases. -/
theorem fgModuleCat_exists_representatives :
    ∃ (S : SimpleClass (FGModuleCat.{u} k) → FGModuleCat.{u} k)
      (_ : ∀ a b c : SimpleClass (FGModuleCat.{u} k),
        Basis (Fin (finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c)),
      (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
        (∃ a, S a = 𝟙_ (FGModuleCat.{u} k)) ∧
        (∀ a, finrank k (S a ⟶ S a) = 1) ∧
        (∀ a, ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) (S a) ≠ 0) ∧
        (∑ᶠ a, ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) (S a) ^ 2) ≠ 0 := by
  let _ := fgModuleCatSimpleClassUnique k
  have hs : Simple (𝟙_ (FGModuleCat.{u} k)) := fgModuleCat_simple_unit k
  have hd : ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) (𝟙_ (FGModuleCat.{u} k)) = 1 :=
    isTwist_refl_of_symmetric.ribbonScalarDim_unit k (fgModuleCat_id_tensorUnit_ne_zero k)
  refine ⟨fun _ => 𝟙_ (FGModuleCat.{u} k), fun _ _ _ => Module.finBasis k _,
    fun a => ⟨hs, Subsingleton.elim _ _⟩, ⟨default, rfl⟩,
    fun _ => finrank_fgModuleCat_unit_end k, fun _ => ?_, ?_⟩
  · rw [hd]
    exact one_ne_zero
  · rw [finsum_unique, hd]
    simp

end TensorCat
