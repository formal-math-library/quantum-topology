import Canon.CategoryTheory.Monoidal.TwistedEndomorphism
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Objects with twisted endomorphism zero

Each object of a symmetric monoidal category is an object with the twisted endomorphism zero. This
is a linear, faithful functor that respects tensor products and the exchange of their factors. For
sheaves of modules on a scheme these are the Higgs sheaves with Higgs field zero.

## Main results

* `ComplementaryLemmas.ZeroField.zeroField`: the functor.
* `ComplementaryLemmas.ZeroField.braided_zeroField`: it respects tensor products and their exchange.
-/

open CategoryTheory MonoidalCategory Limits

universe w v u

noncomputable section

namespace ComplementaryLemmas.ZeroField

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  (W : C)

/-- An object with the twisted endomorphism zero. -/
def zeroField : C ⥤ TwistedEndomorphism W where
  obj E := ⟨E, 0⟩
  map f := ⟨f, by simp⟩

instance additive_zeroField : (zeroField W).Additive where

instance faithful_zeroField : (zeroField W).Faithful where
  map_injective h := congrArg TwistedEndomorphism.Hom.hom h

instance linear_zeroField (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    (zeroField W).Linear k where

/-- Objects with twisted endomorphisms have a zero object. -/
instance hasZeroObject [HasZeroObject C] : HasZeroObject (TwistedEndomorphism W) := by
  obtain ⟨X, hX⟩ := HasZeroObject.zero (C := C)
  exact ⟨(zeroField W).obj X, (IsZero.iff_id_eq_zero _).2
    (TwistedEndomorphism.hom_ext (hX.eq_of_src _ _))⟩

variable [SymmetricCategory C]

/-- The twisted endomorphism of a tensor product of objects with zero is zero. -/
theorem tensorField_zeroField (E F : C) :
    TwistedEndomorphism.tensorField (W := W) ⟨E, 0⟩ ⟨F, 0⟩ = 0 := by
  simp [TwistedEndomorphism.tensorField]

/-- The functor respects tensor products. -/
instance monoidal_zeroField : (zeroField W).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (TwistedEndomorphism W))
      μIso := fun E F => TwistedEndomorphism.mkIso (Iso.refl (E ⊗ F)) (by
        change TwistedEndomorphism.tensorField (W := W) ⟨E, 0⟩ ⟨F, 0⟩ ≫ 𝟙 (E ⊗ F) ▷ W =
          𝟙 (E ⊗ F) ≫ 0
        rw [tensorField_zeroField, zero_comp, comp_zero])
      μIso_hom_natural_left := fun _ _ => TwistedEndomorphism.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun _ _ => TwistedEndomorphism.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun E F G => TwistedEndomorphism.hom_ext (by
        change 𝟙 (E ⊗ F) ▷ G ≫ 𝟙 _ ≫ (α_ E F G).hom = (α_ E F G).hom ≫ E ◁ 𝟙 (F ⊗ G) ≫ 𝟙 _
        simp)
      left_unitality := fun E => TwistedEndomorphism.hom_ext (by
        change (λ_ E).hom = 𝟙 (𝟙_ C) ▷ E ≫ 𝟙 _ ≫ (λ_ E).hom
        simp)
      right_unitality := fun E => TwistedEndomorphism.hom_ext (by
        change (ρ_ E).hom = E ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ E).hom
        simp) }

/-- The functor respects the exchange of factors. -/
instance braided_zeroField : (zeroField W).Braided where
  braided _ _ := TwistedEndomorphism.hom_ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)

end ComplementaryLemmas.ZeroField
