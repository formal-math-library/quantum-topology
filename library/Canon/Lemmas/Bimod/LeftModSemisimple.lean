/-
Left modules over a separable algebra of a multifusion category.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.TensorCat.Equivalence.Linear

/-!
# Left modules over separable algebras of multifusion categories

Left modules over an algebra `R` are the bimodules over `R` and the trivial algebra, so that over
a separable algebra of a multifusion category they form a finite semisimple category; the action
of the category by tensoring on the right is bilinear.

* `Bimod.leftModToBimod R`: left modules as bimodules, an equivalence.
* `Bimod.isFiniteAbelian_leftMod`, `Bimod.isSemisimple_leftMod`: finiteness and semisimplicity.
* `Bimod.isLinearRightAction_leftMod`: the action is bilinear.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace Bimod

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- Left modules as bimodules over the trivial algebra on the right. -/
def leftModToBimod (R : Mon A) : Mod A R.X ⥤ Bimod R (Mon.trivial A) where
  obj X :=
    { X := X.X
      actLeft := ModObj.smul (M := R.X) (X := X.X)
      actRight := (ρ_ X.X).hom
      one_actLeft := ModObj.one_smul_self R.X X.X
      left_assoc := ModObj.mul_smul_self R.X X.X
      actRight_one := by
        change X.X ◁ (𝟙 (𝟙_ A)) ≫ (ρ_ X.X).hom = (ρ_ X.X).hom
        simp
      right_assoc := by
        change X.X ◁ (λ_ (𝟙_ A)).hom ≫ (ρ_ X.X).hom =
          (α_ X.X (𝟙_ A) (𝟙_ A)).inv ≫ (ρ_ X.X).hom ▷ 𝟙_ A ≫ (ρ_ X.X).hom
        monoidal
      middle_assoc := by
        have key (g : R.X ⊗ X.X ⟶ X.X) : g ▷ 𝟙_ A ≫ (ρ_ X.X).hom =
            (α_ R.X X.X (𝟙_ A)).hom ≫ R.X ◁ (ρ_ X.X).hom ≫ g := by monoidal
        exact key _ }
  map f :=
    { hom := f.hom
      left_act_hom := f.isModHom.smul_hom
      right_act_hom := (rightUnitor_naturality _).symm }

/-- Bimodules over an algebra and the trivial algebra are the left modules. -/
theorem leftModToBimod_isEquivalence (R : Mon A) : (leftModToBimod R).IsEquivalence where
  faithful := ⟨fun {X Y a b} h => Mod.hom_ext _ _ (congrArg Bimod.Hom.hom h :)⟩
  full := ⟨fun {X Y} g => ⟨Mod.Hom.mk' g.hom g.left_act_hom, Bimod.hom_ext _ _ rfl⟩⟩
  essSurj :=
    ⟨fun Y =>
      letI : ModObj R.X Y.X :=
        { smul := Y.actLeft, one_smul := Y.one_actLeft, mul_smul := Y.left_assoc }
      ⟨⟨Y.X⟩, ⟨Bimod.isoOfIso (Iso.refl _)
        (by
          change Y.actLeft ≫ 𝟙 _ = R.X ◁ 𝟙 _ ≫ Y.actLeft
          simp)
        (by
          rw [Bimod.Trivial.actRight_eq Y]
          change (ρ_ Y.X).hom ≫ 𝟙 _ = 𝟙 _ ▷ _ ≫ (ρ_ Y.X).hom
          simp)⟩⟩⟩

variable (k : Type w) [Field k] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A]

/-- Tensoring on the right is bilinear on left modules. -/
theorem isLinearRightAction_leftMod (R : Mon A) :
    IsLinearRightAction k A (Mod A R.X) where
  add_actionHomLeft _ _ _ := Mod.hom_ext _ _ (MonoidalPreadditive.add_whiskerRight ..)
  smul_actionHomLeft _ _ _ _ _ := Mod.hom_ext _ _ (MonoidalLinear.smul_whiskerRight ..)
  actionHomRight_add _ _ _ _ _ := Mod.hom_ext _ _ (MonoidalPreadditive.whiskerLeft_add ..)
  actionHomRight_smul _ _ _ _ _ := Mod.hom_ext _ _ (MonoidalLinear.whiskerLeft_smul ..)

variable [TensorCat.IsMultifusion k A]

include k in
/-- Left modules over a separable algebra of a multifusion category form a semisimple
category. -/
theorem isSemisimple_leftMod {R : Mon A} (hR : TensorCat.IsSeparableAlgebra R.X) :
    TensorCat.IsSemisimple (Mod A R.X) := by
  have := TensorCat.Bimod.isSemisimple_of_isSeparableAlgebra k hR
    (TensorCat.isSeparableAlgebra_trivial (C := A))
  have := leftModToBimod_isEquivalence R
  exact TensorCat.IsSemisimple.of_isEquivalence (leftModToBimod R).asEquivalence.inverse

/-- Left modules over a separable algebra of a multifusion category form a finite abelian
category. -/
theorem isFiniteAbelian_leftMod {R : Mon A} (hR : TensorCat.IsSeparableAlgebra R.X) :
    TensorCat.IsFiniteAbelian k (Mod A R.X) := by
  have := TensorCat.Bimod.isFiniteAbelian_of_isSeparableAlgebra k hR
    (TensorCat.isSeparableAlgebra_trivial (C := A))
  have := leftModToBimod_isEquivalence R
  have hadd : (leftModToBimod R).Additive := ⟨fun {_ _ _ _} => Bimod.hom_ext _ _ rfl⟩
  have hlin : (leftModToBimod R).Linear k := ⟨fun {_ _} _ _ => Bimod.hom_ext _ _ rfl⟩
  have h₁ : (leftModToBimod R).asEquivalence.functor.Additive := hadd
  have h₂ : (leftModToBimod R).asEquivalence.functor.Linear k := hlin
  exact (TensorCat.isFiniteAbelian_congr k (leftModToBimod R).asEquivalence).2 ‹_›

end Bimod
