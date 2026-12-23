/-
An algebra whose bimodules form a fusion category is separable.
-/
import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.TensorCat.SeparableAlgebra

/-!
# Separability from semisimplicity of the bimodules

Let `A` be an algebra of a monoidal category. The multiplication of `A` is a morphism of
`A`-`A`-bimodules from the free bimodule on the unit object to `A`, and it is a split
epimorphism of the underlying objects. So a morphism of bimodules `g` from `A` to the free
bimodule with `m ≫ g ≫ m = m` for the multiplication `m` is a section of the multiplication by
a morphism of bimodules, and `A` is separable (`TensorCat.isSeparableAlgebra_of_comp_comp_eq`).

When the bimodules form a fusion category every morphism of bimodules has such a `g`, so the
algebra is separable (`TensorCat.isSeparableAlgebra_of_isFusion_bimodCat`); if it is moreover
connected and the ambient category is a fusion category, it is a special Frobenius algebra
(`TensorCat.isSpecialFrobenius_of_isFusion_bimodCat`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A section `s₀ : A ⟶ A ⊗ (𝟙 ⊗ A)` of the multiplication `a ⊗ 1 ⊗ c ↦ a c` that commutes
with the multiplications on the left and on the right makes the algebra `A` separable. -/
theorem isSeparableAlgebra_of_section (A : C) [MonObj A] (s₀ : A ⟶ A ⊗ (𝟙_ C ⊗ A))
    (h1 : s₀ ≫ A ◁ (λ_ A).hom ≫ μ[A] = 𝟙 A)
    (hl : μ[A] ≫ s₀ = A ◁ s₀ ≫ (α_ A A (𝟙_ C ⊗ A)).inv ≫ μ[A] ▷ (𝟙_ C ⊗ A))
    (hr : μ[A] ≫ s₀ = s₀ ▷ A ≫ (α_ A (𝟙_ C ⊗ A) A).hom ≫
      A ◁ ((α_ (𝟙_ C) A A).hom ≫ 𝟙_ C ◁ μ[A])) :
    IsSeparableAlgebra A := by
  refine ⟨s₀ ≫ A ◁ (λ_ A).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, h1]
  · rw [reassoc_of% hl, whiskerLeft_comp, Category.assoc, ← whisker_exchange,
      associator_inv_naturality_right_assoc]
  · rw [reassoc_of% hr, comp_whiskerRight, Category.assoc]
    congr 1
    rw [← whiskerLeft_comp, Category.assoc, leftUnitor_naturality]
    monoidal

/-- The morphism `a ⊗ 1 ⊗ c ↦ a c` is a split epimorphism: `a ↦ a ⊗ 1 ⊗ 1` is a section. -/
theorem section_comp_whiskerLeft_leftUnitor_mul (A : C) [MonObj A] :
    ((ρ_ A).inv ≫ A ◁ ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[A])) ≫ A ◁ (λ_ A).hom ≫ μ[A] = 𝟙 A := by
  have h : ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[A]) ≫ (λ_ A).hom = η[A] := by
    rw [Category.assoc, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  rw [Category.assoc, ← whiskerLeft_comp_assoc, h, MonObj.mul_one, Iso.inv_hom_id]

/-- A morphism `s₀` with `m ≫ s₀ ≫ m = m` for the split epimorphism `m : a ⊗ 1 ⊗ c ↦ a c` is a
section of `m`. -/
theorem eq_id_of_comp_comp_eq (A : C) [MonObj A] (m : A ⊗ (𝟙_ C ⊗ A) ⟶ A)
    (hm : m = A ◁ (λ_ A).hom ≫ μ[A]) (s₀ : A ⟶ A ⊗ (𝟙_ C ⊗ A)) (h : m ≫ s₀ ≫ m = m) :
    s₀ ≫ A ◁ (λ_ A).hom ≫ μ[A] = 𝟙 A := by
  subst hm
  have hs := section_comp_whiskerLeft_leftUnitor_mul A
  calc s₀ ≫ A ◁ (λ_ A).hom ≫ μ[A]
      = (((ρ_ A).inv ≫ A ◁ ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[A])) ≫ A ◁ (λ_ A).hom ≫ μ[A]) ≫
          s₀ ≫ A ◁ (λ_ A).hom ≫ μ[A] := by rw [hs, Category.id_comp]
    _ = ((ρ_ A).inv ≫ A ◁ ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[A])) ≫
          (A ◁ (λ_ A).hom ≫ μ[A]) ≫ s₀ ≫ A ◁ (λ_ A).hom ≫ μ[A] := by
        rw [Category.assoc]
    _ = 𝟙 A := by rw [h, hs]

variable (A : Mon C)

/-- The multiplication of an algebra `A`, as a morphism of bimodules from the free bimodule on
the unit object: `a ⊗ 1 ⊗ c ↦ a c`. -/
def Bimod.freeMul : Bimod.free A A (𝟙_ C) ⟶ Bimod.regular A :=
  Bimod.freeLift (M := Bimod.regular A) η[A.X]

/-- The multiplication from the free bimodule on the unit object is `a ⊗ 1 ⊗ c ↦ a c`. -/
theorem Bimod.freeMul_hom :
    (Bimod.freeMul A).hom = A.X ◁ (λ_ A.X).hom ≫ μ[A.X] := by
  change A.X ◁ (η[A.X] ▷ A.X ≫ μ[A.X]) ≫ μ[A.X] = _
  rw [MonObj.one_mul]

/-- If a morphism of bimodules `g` from `A` to the free bimodule on the unit object satisfies
`m ≫ g ≫ m = m` for the multiplication `m`, then `A` is separable: `g` is a section of the
multiplication by a morphism of bimodules. -/
theorem isSeparableAlgebra_of_comp_comp_eq (g : Bimod.regular A ⟶ Bimod.free A A (𝟙_ C))
    (hg : Bimod.freeMul A ≫ g ≫ Bimod.freeMul A = Bimod.freeMul A) :
    IsSeparableAlgebra A.X :=
  isSeparableAlgebra_of_section A.X g.hom
    (eq_id_of_comp_comp_eq A.X _ (Bimod.freeMul_hom A) g.hom (congrArg Bimod.Hom.hom hg))
    g.left_act_hom g.right_act_hom

end

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An algebra whose bimodules form a fusion category is separable: the multiplication, a
morphism of bimodules from the free bimodule on the unit object that is a split epimorphism of
the underlying objects, has a section by a morphism of bimodules. -/
theorem isSeparableAlgebra_of_isFusion_bimodCat (A : Mon C) (hfus : IsFusion k (BimodCatB A)) :
    IsSeparableAlgebra A.X := by
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple (C := BimodCatB A) k
    (X := Bimod.free A A (𝟙_ C)) (Y := Bimod.regular A) (Bimod.freeMul A)
  exact isSeparableAlgebra_of_comp_comp_eq A g hg

/-- A connected algebra of a fusion category whose bimodules form a fusion category is a
special Frobenius algebra. -/
theorem isSpecialFrobenius_of_isFusion_bimodCat [IsFusion k C] (A : Mon C)
    (hfus : IsFusion k (BimodCatB A)) (hconn : Module.finrank k (𝟙_ C ⟶ A.X) = 1) :
    IsSpecialFrobenius A.X :=
  isSpecialFrobenius_of_isSeparableAlgebra k A (isSeparableAlgebra_of_isFusion_bimodCat k A hfus)
    hconn

end TensorCat
