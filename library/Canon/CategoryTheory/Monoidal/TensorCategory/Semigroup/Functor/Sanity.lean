import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup.Functor
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for functors of semigroup categories
-/

namespace ComplementaryLemmas.SemigroupFunctor

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.SemigroupCategory (tensor)
open scoped CategoryTheory.Prod

/-- The functor that sends every vector space to zero respects tensor products, since `0 ⊗ 0 = 0`.
It does not send the unit to the unit, so it is not a monoidal functor. -/
theorem nonempty_const_zero :
    Nonempty (SemigroupFunctor
      ((Functor.const (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ PUnit.{1}))) := by
  have h : IsZero (ModuleCat.of ℚ PUnit.{1}) := ModuleCat.isZero_of_subsingleton _
  have h' : IsZero (ModuleCat.of ℚ PUnit.{1} ⊗ ModuleCat.of ℚ PUnit.{1}) :=
    ModuleCat.isZero_of_iff_subsingleton.2 ⟨fun a b => by
      have hz (c : TensorProduct ℚ PUnit.{1} PUnit.{1}) : c = 0 := by
        induction c with
        | zero => rfl
        | add x y hx hy => rw [hx, hy, add_zero]
        | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
      exact (hz a).trans (hz b).symm⟩
  exact ⟨{ tensorIso := NatIso.ofComponents (fun _ => h'.iso h) fun _ => h.eq_of_tgt _ _
           associativity _ _ _ := h.eq_of_tgt _ _ }⟩

/-- A functor that sends every vector space to the plane does not respect tensor products, since the
tensor product of two planes has dimension four. -/
theorem isEmpty_const_plane :
    IsEmpty (SemigroupFunctor
      ((Functor.const (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ (Fin 2 → ℚ)))) := by
  refine ⟨fun F => ?_⟩
  have e : TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    (F.tensorIso.app (ModuleCat.of ℚ PUnit.{1}, ModuleCat.of ℚ PUnit.{1})).toLinearEquiv
  have h := e.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun] at h
  omega

/-- For the tensor product `X ⊗ Y = X` the identity functor is a semigroup functor in one way only:
the law for three objects makes the isomorphism `X ⊗ Y ≅ X ⊗ Y` the identity. -/
theorem tensorIso_eq_id_of_fst (C : Type) [SmallCategory C]
    (F : @SemigroupFunctor C _ (.fst C) C _ (.fst C) (𝟭 C)) (X Y : C) :
    (@SemigroupFunctor.tensorIso C _ (.fst C) C _ (.fst C) (𝟭 C) F).hom.app (X, Y) = 𝟙 X := by
  let := SemigroupCategory.fst C
  have key (a b : X ⟶ X) (_ : IsIso a) (h : a ≫ b ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X ≫ a) : b = 𝟙 X := by
    rw [Category.id_comp, Category.id_comp, Category.comp_id] at h
    exact (cancel_epi a).1 (h.trans (Category.comp_id a).symm)
  exact key (F.tensorIso.hom.app (X, X)) _ (F.tensorIso.app (X, X)).isIso_hom
    (F.associativity X X Y)

end ComplementaryLemmas.SemigroupFunctor
