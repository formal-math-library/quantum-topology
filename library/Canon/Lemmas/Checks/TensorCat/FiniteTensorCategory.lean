/-
Finite tensor categories in the words of their source.
-/
import Canon.Lemmas.Checks.FiniteAbelian
import Canon.TensorCat.FiniteTensorCategory

/-!
# Finite tensor categories

A finite tensor category is a rigid linear monoidal category whose underlying linear category is
finite, that is, the category of finite-dimensional modules over a finite-dimensional algebra.

## Main results

* `TensorCat.isFiniteTensorCategory_iff_exists_equivalence`: the finite tensor categories are the
  rigid monoidal structures with a linear tensor product on such module categories.
-/

open CategoryTheory Limits MonoidalCategory

namespace TensorCat

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- **A finite tensor category is a rigid linear monoidal category that is finite as a linear
category**: it is linearly equivalent to the finitely generated modules over a finite-dimensional
algebra, the tensor product is linear and right exact in each variable, and every object has a dual
on either side. -/
theorem isFiniteTensorCategory_iff_exists_equivalence :
    IsFiniteTensorCategory k C ↔
      (∃ (A : Type v) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A)
        (e : C ≌ FGModuleCat.{v} A), e.functor.Additive ∧ e.functor.Linear k) ∧
      (∀ X : C, ((tensorLeft X).Additive ∧ (tensorLeft X).Linear k ∧
          PreservesFiniteColimits (tensorLeft X)) ∧
        (tensorRight X).Additive ∧ (tensorRight X).Linear k ∧
          PreservesFiniteColimits (tensorRight X)) ∧
      ∀ X : C, (∃ Y : C, Nonempty (ExactPairing X Y)) ∧ ∃ Y : C, Nonempty (ExactPairing Y X) := by
  rw [← Checks.isFiniteAbelian_iff_exists_equivalence]
  constructor
  · rintro ⟨h, hf⟩
    obtain ⟨_⟩ := h.rigid
    have := h.monoidalPreadditiveB
    have := h.monoidalLinear
    exact ⟨hf, fun X => ⟨⟨inferInstance, inferInstance,
      (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits.{0, 0}.preservesFiniteColimits⟩,
      inferInstance, inferInstance,
      (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits.{0, 0}.preservesFiniteColimits⟩,
      fun X => ⟨⟨Xᘁ, ⟨inferInstance⟩⟩, ᘁX, ⟨inferInstance⟩⟩⟩
  · rintro ⟨hf, hb, hr⟩
    choose R hR using fun X => (hr X).1
    choose L hL using fun X => (hr X).2
    have (X : C) : ExactPairing X (R X) := (hR X).some
    have (X : C) : ExactPairing (L X) X := (hL X).some
    have hadd : MonoidalPreadditive C :=
      { whiskerLeft_zero := fun {X} _ _ => have := (hb X).1.1; (tensorLeft X).map_zero _ _
        zero_whiskerRight := fun {X} _ _ => have := (hb X).2.1; (tensorRight X).map_zero _ _
        whiskerLeft_add := fun {X} _ _ _ _ => have := (hb X).1.1; (tensorLeft X).map_add
        add_whiskerRight := fun {X} _ _ _ _ => have := (hb X).2.1; (tensorRight X).map_add }
    exact ⟨{ hf.toIsLocallyFinite with
      rigid := ⟨{ toRightRigidCategory := { rightDual := fun X => ⟨R X⟩ }
                  toLeftRigidCategory := { leftDual := fun X => ⟨L X⟩ } }⟩
      monoidalPreadditiveB := hadd
      monoidalLinear :=
        { whiskerLeft_smul := fun X _ _ a f =>
            have := (hb X).1.2.1
            (tensorLeft X).map_smul a f
          smul_whiskerRight := fun a _ _ f X =>
            have := (hb X).2.2.1
            (tensorRight X).map_smul a f } }, hf⟩

end TensorCat
