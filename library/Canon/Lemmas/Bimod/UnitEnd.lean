import Canon.Lemmas.Bimod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Morphisms of bimodules and the endomorphisms of the unit bimodule

Let `C` be a monoidal category, linear over a field `k`, with a bilinear tensor product.

* `TensorCat.Bimod.finite_hom`: morphisms of bimodules form a subspace of the morphisms of the
  underlying objects, so they are finite dimensional when the latter are.
* `TensorCat.Bimod.eq_of_one_comp_eq`: a morphism `f` from an algebra `A` that intertwines the
  multiplication of `A` with an action of `A` on the target is determined by the element
  `η ≫ f` of the target.
* `TensorCat.BimodCatB.bijective_algebraMap_end_unit`: if `A` is connected (the morphisms from
  the unit object to `A` form a line), the endomorphisms of the unit object `A` of the monoidal
  category of `A`-`A`-bimodules are the scalars.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

variable (k : Type w) [Field k]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- Spaces of bimodule maps are finite dimensional when those of the underlying objects
are. -/
theorem Bimod.finite_hom [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] (M N : Bimod A B) [Module.Finite k (M.X ⟶ N.X)] :
    Module.Finite k (M ⟶ N) :=
  Module.Finite.of_injective
    ({ toFun := fun f => f.hom
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (M ⟶ N) →ₗ[k] (M.X ⟶ N.X))
    (_root_.Bimod.hom_injective M N)

/-- A morphism `f` from an algebra `A` to an object with an action `a` of `A`, intertwining the
multiplication of `A` with `a`, is the action on the element `η ≫ f`. -/
theorem Bimod.eq_whiskerLeft_one_comp {A N : C} [MonObj A] (a : A ⊗ N ⟶ N) {f : A ⟶ N}
    (hf : μ[A] ≫ f = A ◁ f ≫ a) : f = (ρ_ A).inv ≫ A ◁ (η[A] ≫ f) ≫ a := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hf, ← Category.assoc (A ◁ η[A]),
    MonObj.mul_one, Iso.inv_hom_id_assoc]

/-- Two morphisms from an algebra `A` that intertwine the multiplication of `A` with an action
of `A` on the target and agree on the unit of `A` are equal. -/
theorem Bimod.eq_of_one_comp_eq {A N : C} [MonObj A] (a : A ⊗ N ⟶ N) {f g : A ⟶ N}
    (hf : μ[A] ≫ f = A ◁ f ≫ a) (hg : μ[A] ≫ g = A ◁ g ≫ a) (h : η[A] ≫ f = η[A] ≫ g) :
    f = g := by
  rw [Bimod.eq_whiskerLeft_one_comp a hf, Bimod.eq_whiskerLeft_one_comp a hg, h]

section

variable [Preadditive C] [MonoidalPreadditive C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The bimodule endomorphisms of a connected algebra are the scalars. -/
theorem BimodCatB.bijective_algebraMap_end_unit [Linear k C] [MonoidalLinear k C] (A : Mon C)
    (hconn : Module.finrank k (𝟙_ C ⟶ A.X) = 1) :
    Function.Bijective (algebraMap k (End (𝟙_ (BimodCatB A)))) := by
  -- the unit of `A` is not zero: otherwise every morphism from the unit object to `A` is zero
  have hη : η[A.X] ≠ 0 := by
    intro h0
    have h1 : 𝟙 A.X = 0 := by
      rw [← (ρ_ A.X).inv_hom_id, ← MonObj.mul_one, h0, MonoidalPreadditive.whiskerLeft_zero,
        zero_comp, comp_zero]
    have : Subsingleton (𝟙_ C ⟶ A.X) :=
      ⟨fun v w => by rw [← Category.comp_id v, ← Category.comp_id w, h1, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at hconn
    exact zero_ne_one hconn
  have hspan := (finrank_eq_one_iff_of_nonzero' η[A.X] hη).1 hconn
  have hval : ∀ c : k, (algebraMap k (End (𝟙_ (BimodCatB A))) c).hom = c • 𝟙 A.X := fun c => rfl
  constructor
  · intro c d hcd
    have h : η[A.X] ≫ (c • 𝟙 A.X) = η[A.X] ≫ (d • 𝟙 A.X) := by rw [← hval, ← hval, hcd]
    rw [Linear.comp_smul, Linear.comp_smul, Category.comp_id, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_right hη)
  · intro f
    obtain ⟨c, hc⟩ := hspan (η[A.X] ≫ f.hom)
    refine ⟨c, _root_.Bimod.hom_ext _ _ ?_⟩
    refine Bimod.eq_of_one_comp_eq μ[A.X] (algebraMap k (End (𝟙_ (BimodCatB A))) c).left_act_hom
      f.left_act_hom ?_
    rw [← hc]
    change η[A.X] ≫ (c • 𝟙 A.X) = c • η[A.X]
    rw [Linear.comp_smul, Category.comp_id]

end

end TensorCat
