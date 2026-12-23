import Canon.Lemmas.Bimod.Basic

/-!
# The tensor product of bimodules is bilinear

The tensor product `M ⊗_Y N` of two bimodules is a coequalizer of `(M ⊗ Y) ⊗ N ⇉ M ⊗ N`, and
Mathlib's `Bimod.whiskerLeft`, `Bimod.whiskerRight` are the maps induced on these coequalizers
by `M ◁ f` and `f ▷ N`. Composing with the projection `M ⊗ N ⟶ M ⊗_Y N`, an epimorphism, shows
that they are additive, and linear, in the morphism as soon as the tensor product of the
ambient category is.

* `Bimod.π_whiskerLeft_hom`, `Bimod.π_whiskerRight_hom`: the projection followed by a whiskered
  bimodule map.
* `Bimod.whiskerLeft_add`, `Bimod.add_whiskerRight`, `Bimod.whiskerLeft_smul`,
  `Bimod.smul_whiskerRight` (and the rules for `0`): whiskering is additive and linear.
* `TensorCat.BimodCatB.monoidalPreadditiveB`, `TensorCat.BimodCatB.monoidalLinear`: the monoidal
  category `BimodCatB A` of `A`-`A`-bimodules has a bilinear tensor product.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {X Y Z : Mon C}

/-- The projection `M ⊗ N₁ ⟶ M ⊗_Y N₁` followed by the left whiskering of a bimodule map `f` is
`M ◁ f` followed by the projection `M ⊗ N₂ ⟶ M ⊗_Y N₂`. -/
theorem π_whiskerLeft_hom (M : Bimod X Y) {N₁ N₂ : Bimod Y Z} (f : N₁ ⟶ N₂) :
    coequalizer.π (M.actRight ▷ N₁.X) ((α_ M.X Y.X N₁.X).hom ≫ M.X ◁ N₁.actLeft) ≫
        (whiskerLeft M f).hom =
      M.X ◁ f.hom ≫
        coequalizer.π (M.actRight ▷ N₂.X) ((α_ M.X Y.X N₂.X).hom ≫ M.X ◁ N₂.actLeft) :=
  ι_colimMap _ WalkingParallelPair.one

/-- The projection `M₁ ⊗ N ⟶ M₁ ⊗_Y N` followed by the right whiskering of a bimodule map `f`
is `f ▷ N` followed by the projection `M₂ ⊗ N ⟶ M₂ ⊗_Y N`. -/
theorem π_whiskerRight_hom {M₁ M₂ : Bimod X Y} (f : M₁ ⟶ M₂) (N : Bimod Y Z) :
    coequalizer.π (M₁.actRight ▷ N.X) ((α_ M₁.X Y.X N.X).hom ≫ M₁.X ◁ N.actLeft) ≫
        (whiskerRight f N).hom =
      f.hom ▷ N.X ≫
        coequalizer.π (M₂.actRight ▷ N.X) ((α_ M₂.X Y.X N.X).hom ≫ M₂.X ◁ N.actLeft) :=
  ι_colimMap _ WalkingParallelPair.one

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- Left whiskering of bimodule maps sends `0` to `0`. -/
theorem whiskerLeft_zero (M : Bimod X Y) (N₁ N₂ : Bimod Y Z) :
    whiskerLeft M (0 : N₁ ⟶ N₂) = 0 := by
  apply Bimod.hom_ext
  refine coequalizer.hom_ext ((π_whiskerLeft_hom M 0).trans ?_)
  have h : M.X ◁ (0 : N₁.X ⟶ N₂.X) ≫
      coequalizer.π (M.actRight ▷ N₂.X) ((α_ M.X Y.X N₂.X).hom ≫ M.X ◁ N₂.actLeft) = 0 := by
    rw [MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  exact h.trans comp_zero.symm

/-- Right whiskering of bimodule maps sends `0` to `0`. -/
theorem zero_whiskerRight (M₁ M₂ : Bimod X Y) (N : Bimod Y Z) :
    whiskerRight (0 : M₁ ⟶ M₂) N = 0 := by
  apply Bimod.hom_ext
  refine coequalizer.hom_ext ((π_whiskerRight_hom 0 N).trans ?_)
  have h : (0 : M₁.X ⟶ M₂.X) ▷ N.X ≫
      coequalizer.π (M₂.actRight ▷ N.X) ((α_ M₂.X Y.X N.X).hom ≫ M₂.X ◁ N.actLeft) = 0 := by
    rw [MonoidalPreadditive.zero_whiskerRight, zero_comp]
  exact h.trans comp_zero.symm

/-- Left whiskering of bimodule maps is additive. -/
theorem whiskerLeft_add (M : Bimod X Y) {N₁ N₂ : Bimod Y Z} (f g : N₁ ⟶ N₂) :
    whiskerLeft M (f + g) = whiskerLeft M f + whiskerLeft M g := by
  apply Bimod.hom_ext
  refine coequalizer.hom_ext ((π_whiskerLeft_hom M (f + g)).trans ?_)
  have h : M.X ◁ (f.hom + g.hom) ≫
      coequalizer.π (M.actRight ▷ N₂.X) ((α_ M.X Y.X N₂.X).hom ≫ M.X ◁ N₂.actLeft) =
        M.X ◁ f.hom ≫ coequalizer.π _ _ + M.X ◁ g.hom ≫ coequalizer.π _ _ := by
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  exact h.trans ((congrArg₂ (· + ·) (π_whiskerLeft_hom M f).symm
    (π_whiskerLeft_hom M g).symm).trans (Preadditive.comp_add _ _ _ _ _ _).symm)

/-- Right whiskering of bimodule maps is additive. -/
theorem add_whiskerRight {M₁ M₂ : Bimod X Y} (f g : M₁ ⟶ M₂) (N : Bimod Y Z) :
    whiskerRight (f + g) N = whiskerRight f N + whiskerRight g N := by
  apply Bimod.hom_ext
  refine coequalizer.hom_ext ((π_whiskerRight_hom (f + g) N).trans ?_)
  have h : (f.hom + g.hom) ▷ N.X ≫
      coequalizer.π (M₂.actRight ▷ N.X) ((α_ M₂.X Y.X N.X).hom ≫ M₂.X ◁ N.actLeft) =
        f.hom ▷ N.X ≫ coequalizer.π _ _ + g.hom ▷ N.X ≫ coequalizer.π _ _ := by
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
  exact h.trans ((congrArg₂ (· + ·) (π_whiskerRight_hom f N).symm
    (π_whiskerRight_hom g N).symm).trans (Preadditive.comp_add _ _ _ _ _ _).symm)

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Left whiskering of bimodule maps commutes with scalar multiplication. -/
theorem whiskerLeft_smul (M : Bimod X Y) {N₁ N₂ : Bimod Y Z} (r : k) (f : N₁ ⟶ N₂) :
    whiskerLeft M (r • f) = r • whiskerLeft M f := by
  apply Bimod.hom_ext
  refine coequalizer.hom_ext ((π_whiskerLeft_hom M (r • f)).trans ?_)
  have h : M.X ◁ (r • f.hom) ≫
      coequalizer.π (M.actRight ▷ N₂.X) ((α_ M.X Y.X N₂.X).hom ≫ M.X ◁ N₂.actLeft) =
        r • (M.X ◁ f.hom ≫ coequalizer.π _ _) := by
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  exact h.trans ((congrArg (r • ·) (π_whiskerLeft_hom M f).symm).trans
    (Linear.comp_smul _ _ _ _ _ _).symm)

/-- Right whiskering of bimodule maps commutes with scalar multiplication. -/
theorem smul_whiskerRight {M₁ M₂ : Bimod X Y} (r : k) (f : M₁ ⟶ M₂) (N : Bimod Y Z) :
    whiskerRight (r • f) N = r • whiskerRight f N := by
  apply Bimod.hom_ext
  refine coequalizer.hom_ext ((π_whiskerRight_hom (r • f) N).trans ?_)
  have h : (r • f.hom) ▷ N.X ≫
      coequalizer.π (M₂.actRight ▷ N.X) ((α_ M₂.X Y.X N.X).hom ≫ M₂.X ◁ N.actLeft) =
        r • (f.hom ▷ N.X ≫ coequalizer.π _ _) := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  exact h.trans ((congrArg (r • ·) (π_whiskerRight_hom f N).symm).trans
    (Linear.comp_smul _ _ _ _ _ _).symm)

end Preadditive

end Bimod

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product of bimodules over `A` is additive in each variable. -/
theorem BimodCatB.monoidalPreadditiveB (A : Mon C) : MonoidalPreadditive (BimodCatB A) where
  whiskerLeft_zero := Bimod.whiskerLeft_zero _ _ _
  zero_whiskerRight := Bimod.zero_whiskerRight _ _ _
  whiskerLeft_add f g := Bimod.whiskerLeft_add _ f g
  add_whiskerRight f g := Bimod.add_whiskerRight f g _

/-- The tensor product of bimodules over `A` is `k`-linear in each variable. -/
theorem BimodCatB.monoidalLinear [Linear k C] [MonoidalLinear k C] (A : Mon C) :
    letI := BimodCatB.monoidalPreadditiveB A
    MonoidalLinear k (BimodCatB A) :=
  letI := BimodCatB.monoidalPreadditiveB A
  { whiskerLeft_smul := fun M _ _ r f => Bimod.whiskerLeft_smul k M r f
    smul_whiskerRight := fun r _ _ f N => Bimod.smul_whiskerRight k r f N }

end TensorCat
