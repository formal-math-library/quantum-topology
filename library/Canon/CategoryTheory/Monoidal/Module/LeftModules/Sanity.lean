/-
Tests for the module category of left modules over a separable algebra.
-/
import Canon.CategoryTheory.Monoidal.Module.LeftModules
import Canon.Lemmas.Bimod.TensorPseudofunctorEquivalence
import Canon.Lemmas.Bimod.Trivial
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Tests for left modules over a separable algebra as a module category

The algebra counts: over a zero algebra every module is zero, over the trivial algebra the modules
are the objects of the acting category, and in general a map out of a free module is a map out of
what generates it, so that over an algebra with non-zero unit some module is not zero. The action
tensors the underlying object, the sums and multiples of morphisms are those of the acting
category, and every object of `Mod(A)` is equivalent to left modules over some separable algebra.
-/

namespace CategoryTheory.SemisimpleModuleCat.LeftModulesSanity

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction
open scoped _root_.CategoryTheory.MonObj

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [TensorCat.IsMultifusion k A] {R : Mon A} {hR : TensorCat.IsSeparableAlgebra R.X}

/-- Over a zero algebra every module is zero. -/
theorem isZero_of_isZero_algebra (h : IsZero R.X) (M : SemisimpleModuleCat.{v, max u v} k A)
    (hM : M = leftModules k R hR) (N : M.carrier) : IsZero N := by
  subst hM
  have h₀ : 𝟙 N.X = 0 := by
    rw [← (λ_ N.X).inv_hom_id, ← ModObj.one_smul_self R.X N.X, h.eq_of_tgt η[R.X] 0,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  exact (IsZero.iff_id_eq_zero N).2 (Mod.hom_ext _ _ h₀)

/-- The sum of two morphisms is their sum in `A`. -/
theorem add_hom {N N' : (leftModules k R hR).carrier} (f g : N ⟶ N') :
    (f + g).hom = f.hom + g.hom := rfl

/-- A multiple of a morphism is its multiple in `A`. -/
theorem smul_hom {N N' : (leftModules k R hR).carrier} (c : k) (f : N ⟶ N') :
    (c • f).hom = c • f.hom := rfl

/-- The action tensors the underlying object, and the algebra acts on the factor it acted on. -/
theorem actionObj_smul (N : (leftModules k R hR).carrier) (a : A) :
    ∃ h : (N ⊙ᵣ a).X = N.X ⊗ a,
      γ[R.X, (N ⊙ᵣ a).X] ≫ eqToHom h =
        R.X ◁ eqToHom h ≫ (α_ R.X N.X a).inv ≫ γ[R.X, N.X] ▷ a :=
  ⟨rfl, by simp⟩

/-- On morphisms the action whiskers in `A`. -/
theorem actionHom_hom {N N' : (leftModules k R hR).carrier} (f : N ⟶ N') {a b : A} (g : a ⟶ b) :
    (f ⊵ᵣ a).hom = f.hom ▷ a ∧ (N ⊴ᵣ g).hom = N.X ◁ g :=
  ⟨rfl, rfl⟩

/-- Acting by a tensor product is acting twice, by the associator of `A`, and acting by the unit
is the identity, by the right unitor of `A`. -/
theorem actionIso_hom (N : (leftModules k R hR).carrier) (a b : A) :
    (αᵣ N a b).hom.hom = (α_ N.X a b).inv ∧ (actionUnitIso (C := A) N).hom.hom = (ρ_ N.X).hom :=
  ⟨rfl, rfl⟩

/-- A map out of the free module on `a` is a map out of `a`. -/
theorem exists_free_module (a : A) :
    ∃ F : (leftModules k R hR).carrier, Nonempty (F.X ≅ R.X ⊗ a) ∧
      ∀ N : (leftModules k R hR).carrier, Nonempty ((F ⟶ N) ≃ (a ⟶ N.X)) := by
  let := ModObj.regular R.X
  let F : (leftModules k R hR).carrier := (⟨R.X⟩ : Mod A R.X) ⊙ᵣ a
  refine ⟨F, ⟨Iso.refl _⟩, fun N => ⟨?_⟩⟩
  refine
    { toFun := fun f => (λ_ a).inv ≫ η[R.X] ▷ a ≫ f.hom
      invFun := fun g => Mod.Hom.mk' (R.X ◁ g ≫ γ[R.X, N.X]) ?_
      left_inv := fun f => Mod.hom_ext _ _ ?_
      right_inv := fun g => ?_ }
  · change ((α_ R.X R.X a).inv ≫ μ[R.X] ▷ a) ≫ R.X ◁ g ≫ γ[R.X, N.X] =
      R.X ◁ (R.X ◁ g ≫ γ[R.X, N.X]) ≫ γ[R.X, N.X]
    rw [whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc, ModObj.mul_smul_self,
      associator_naturality_right_assoc, Iso.inv_hom_id_assoc, Category.assoc]
  · change R.X ◁ ((λ_ a).inv ≫ η[R.X] ▷ a ≫ f.hom) ≫ γ[R.X, N.X] = f.hom
    have hf : ((α_ R.X R.X a).inv ≫ μ[R.X] ▷ a) ≫ f.hom = R.X ◁ f.hom ≫ γ[R.X, N.X] :=
      f.isModHom.smul_hom
    rw [whiskerLeft_comp, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← hf]
    simp only [Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, MonObj.mul_one]
    monoidal
  · change (λ_ a).inv ≫ η[R.X] ▷ a ≫ R.X ◁ g ≫ γ[R.X, N.X] = g
    rw [← whisker_exchange_assoc, ModObj.one_smul_self, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]

/-- Modules over the trivial algebra are the objects of `A`, the action being the tensor
product. -/
theorem exists_equivalence_of_trivial
    (h : TensorCat.IsSeparableAlgebra (Mon.trivial A).X)
    (M : SemisimpleModuleCat.{v, max u v} k A) (hM : M = leftModules k (Mon.trivial A) h) :
    ∃ e : M.carrier ≌ A, ∀ N (a : A), Nonempty (e.functor.obj (N ⊙ᵣ a) ≅ e.functor.obj N ⊗ a) := by
  subst hM
  let U : Mod A (Mon.trivial A).X ⥤ A :=
    { obj := fun N => N.X, map := fun f => f.hom }
  have hN (N : Mod A (Mon.trivial A).X) : γ[(Mon.trivial A).X, N.X] = (λ_ N.X).hom := by
    have := ModObj.one_smul_self (Mon.trivial A).X N.X
    have h₁ : 𝟙 (𝟙_ A) ▷ N.X = 𝟙 (𝟙_ A ⊗ N.X) := id_whiskerRight _ _
    exact ((Category.id_comp _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans this) :)
  have : U.Faithful := ⟨fun h => Mod.hom_ext _ _ h⟩
  have : U.Full := ⟨fun {X Y} g => ⟨Mod.Hom.mk' g (by
    rw [hN X, hN Y]
    exact (leftUnitor_naturality g).symm), rfl⟩⟩
  have : U.EssSurj := ⟨fun X =>
    ⟨@Mod.mk _ _ _ _ _ _ _ _ X (inferInstanceAs (ModObj (𝟙_ A) X)), ⟨Iso.refl _⟩⟩⟩
  have : U.IsEquivalence := {}
  exact ⟨U.asEquivalence, fun N a => ⟨Iso.refl _⟩⟩

/-- Over a field, finite-dimensional vector spaces give an example: the modules over the trivial
algebra have a non-zero object. -/
theorem exists_not_isZero_fgModuleCat (F : Type) [Field F] :
    have := TensorCat.fgModuleCat_isMultifusion (k := F)
    ∃ N : (leftModules F (Mon.trivial (FGModuleCat.{0} F))
      TensorCat.isSeparableAlgebra_trivial).carrier, ¬ IsZero N := by
  have := TensorCat.fgModuleCat_isMultifusion (k := F)
  obtain ⟨e, -⟩ := exists_equivalence_of_trivial (k := F)
    (TensorCat.isSeparableAlgebra_trivial (C := FGModuleCat.{0} F)) _ rfl
  refine ⟨e.inverse.obj (𝟙_ _), fun h => ?_⟩
  have h₁ := (IsZero.iff_id_eq_zero (𝟙_ (FGModuleCat F))).1
    (IsZero.of_iso (e.functor.map_isZero h) (e.counitIso.app _).symm)
  exact one_ne_zero (α := F) (congrArg (fun f => f.hom.hom (1 : F)) h₁)

/-- Every object of `Mod(A)` is equivalent in it to the left modules over a separable algebra. -/
theorem exists_equivalence_leftModules [IsAlgClosed k] [CharZero k]
    (M : SemisimpleModuleCat.{v, max u v} k A) :
    ∃ (S : Mon A) (hS : TensorCat.IsSeparableAlgebra S.X),
      Nonempty (Bicategory.Equivalence (leftModules k S hS) M) := by
  obtain ⟨P, he⟩ := Bicategory.SeparableMonad.exists_leftModObj_equivalence k M
  exact ⟨P.algebra, P.isSeparableAlgebra_algebra, he⟩

end CategoryTheory.SemisimpleModuleCat.LeftModulesSanity
