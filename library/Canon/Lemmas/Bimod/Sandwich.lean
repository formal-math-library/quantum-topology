import Canon.Lemmas.Bimod.MonoidalLinear
import Mathlib.CategoryTheory.Retract

/-!
# Sandwiching by a Morita context

Let `P : a' ⟶ a` and `P' : a ⟶ a'` be 1-morphisms of a bicategory with `P ≫ P' ≅ 𝟙` and
`P' ≫ P` a retract of `𝟙`. The functor `M ↦ P ≫ M ≫ P'` from the endomorphisms of `a` to the
endomorphisms of `a'` sends the identity to the identity, a composite of two of its values is a
retract of the value at the composite, and every endomorphism of `a'` is one of its values.

For algebras and bimodules of a monoidal category: if `P` is an `A''`-`A`-bimodule and `P'` an
`A`-`A''`-bimodule with `P ⊗_A P' ≅ A''` and `P' ⊗_{A''} P` a retract of `A`, then
`M ↦ P ⊗_A M ⊗_A P'` is an additive functor from `A`-bimodules to `A''`-bimodules with these
properties.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a a' : B} (P : a' ⟶ a) (P' : a ⟶ a')

/-- The functor `M ↦ P ≫ M ≫ P'` between endomorphism categories of a bicategory. -/
def sandwich : (a ⟶ a) ⥤ (a' ⟶ a') where
  obj M := P ≫ M ≫ P'
  map f := P ◁ f ▷ P'

/-- If `P ≫ P' ≅ 𝟙`, the sandwich of the identity is the identity. -/
def sandwichUnitIso (φ : P ≫ P' ≅ 𝟙 a') : (sandwich P P').obj (𝟙 a) ≅ 𝟙 a' :=
  whiskerLeftIso P (λ_ P') ≪≫ φ

/-- If `P' ≫ P` is a retract of the identity, the composite of two sandwiches is a retract of
the sandwich of the composite. -/
def sandwichCompRetract (ψ : Retract (P' ≫ P) (𝟙 a)) (M N : a ⟶ a) :
    Retract ((sandwich P P').obj M ≫ (sandwich P P').obj N) ((sandwich P P').obj (M ≫ N)) :=
  (Retract.ofIso (α_ P (M ≫ P') (P ≫ N ≫ P') ≪≫
    whiskerLeftIso P (α_ M P' (P ≫ N ≫ P') ≪≫ whiskerLeftIso M (α_ P' P (N ≫ P')).symm))).trans
  ((ψ.map (postcomp a (N ≫ P') ⋙ precomp a' M ⋙ precomp a' P)).trans
    (Retract.ofIso (whiskerLeftIso P (whiskerLeftIso M (λ_ (N ≫ P')) ≪≫ (α_ M N P').symm))))

/-- If `P ≫ P' ≅ 𝟙`, every endomorphism `Z` of `a'` is the sandwich of `P' ≫ Z ≫ P`. -/
def sandwichDenseIso (φ : P ≫ P' ≅ 𝟙 a') (Z : a' ⟶ a') :
    Z ≅ (sandwich P P').obj (P' ≫ Z ≫ P) :=
  (λ_ Z).symm ≪≫ whiskerRightIso φ.symm Z ≪≫
    whiskerLeftIso (P ≫ P') ((ρ_ Z).symm ≪≫ whiskerLeftIso Z φ.symm) ≪≫
    α_ P P' (Z ≫ P ≫ P') ≪≫
    whiskerLeftIso P (whiskerLeftIso P' (α_ Z P P').symm ≪≫ (α_ P' (Z ≫ P) P').symm)

end CategoryTheory.Bicategory

namespace BimodCatB

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A A'' : Mon C}
  (P : Bimod A'' A) (P' : Bimod A A'')

attribute [local instance] Bimod.monBicategory in
/-- The functor `M ↦ P ⊗_A M ⊗_A P'` from `A`-bimodules to `A''`-bimodules, for an
`A''`-`A`-bimodule `P` and an `A`-`A''`-bimodule `P'`. -/
noncomputable def sandwich : BimodCatB A ⥤ BimodCatB A'' :=
  Bicategory.sandwich (B := Mon C) (a := A) (a' := A'') P P'

attribute [local instance] Bimod.monBicategory in
/-- If `P ⊗_A P' ≅ A''`, the sandwich functor sends the unit bimodule to the unit bimodule. -/
theorem nonempty_sandwich_unit_iso (φ : P.tensorBimod P' ≅ Bimod.regular A'') :
    Nonempty ((sandwich P P').obj (𝟙_ (BimodCatB A)) ≅ 𝟙_ (BimodCatB A'')) :=
  ⟨Bicategory.sandwichUnitIso (B := Mon C) (a := A) (a' := A'') P P' φ⟩

attribute [local instance] Bimod.monBicategory in
/-- If `P' ⊗_{A''} P` is a retract of `A`, the tensor product of two values of the sandwich
functor is a retract of its value at the tensor product. -/
theorem nonempty_retract_sandwich_tensor (ψ : Retract (P'.tensorBimod P) (Bimod.regular A))
    (M N : BimodCatB A) :
    Nonempty (Retract ((sandwich P P').obj M ⊗ (sandwich P P').obj N)
      ((sandwich P P').obj (M ⊗ N))) :=
  ⟨Bicategory.sandwichCompRetract (B := Mon C) (a := A) (a' := A'') P P' ψ M N⟩

attribute [local instance] Bimod.monBicategory in
/-- If `P ⊗_A P' ≅ A''`, every `A''`-bimodule is a value of the sandwich functor. -/
theorem exists_sandwich_iso (φ : P.tensorBimod P' ≅ Bimod.regular A'') (Z : BimodCatB A'') :
    ∃ M : BimodCatB A, Nonempty (Z ≅ (sandwich P P').obj M) :=
  ⟨_, ⟨Bicategory.sandwichDenseIso (B := Mon C) (a := A) (a' := A'') P P' φ Z⟩⟩

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive in
/-- The sandwich functor is additive. -/
instance sandwich_additive [Preadditive C] [MonoidalPreadditive C] :
    (sandwich P P').Additive where
  map_add {M N f g} := by
    have h1 : Bimod.whiskerRight (M₁ := M) (M₂ := N) (f + g) P' =
        Bimod.whiskerRight (M₁ := M) (M₂ := N) f P' + Bimod.whiskerRight g P' :=
      Bimod.add_whiskerRight (M₁ := M) (M₂ := N) f g P'
    exact (congrArg (Bimod.whiskerLeft P) h1).trans (Bimod.whiskerLeft_add P _ _)

end BimodCatB
