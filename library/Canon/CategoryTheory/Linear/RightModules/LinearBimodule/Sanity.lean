/-
Tests for linear bimodules between linear categories.
-/
import Canon.CategoryTheory.Linear.RightModules.LinearBimodule
import Canon.CategoryTheory.Linear.Bimodule
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# Tests for linear bimodules

The functor to right modules that a linear functor represents, and so that of the morphisms of a
category, is a bimodule.  Over the category with one object and endomorphisms `ℂ`, twisting the
scalars by conjugation gives an additive functor that is no bimodule, and a constant functor is not
even additive.
-/

noncomputable section

universe v

open CategoryTheory Opposite

namespace CategoryTheory.Linear.RightModule.LinearBimoduleSanity

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

variable (k) in
/-- The representable bimodule of a functor. -/
def ofFunctor (F : C ⥤ D) : PreBimodule k C D :=
  F.op ⋙ (IsLinearCopresheaf k D).lift (linearCoyoneda k D) fun A X Y r f g =>
    ModuleCat.hom_ext <| LinearMap.ext fun (h : A.unop ⟶ X) => by
      change h ≫ (r • f + g) = r • (h ≫ f) + h ≫ g
      rw [Preadditive.comp_add, Linear.comp_smul]

/-- The bimodule of a linear functor is linear. -/
theorem isLinearBimodule_ofFunctor (F : C ⥤ D) [F.Additive] [F.Linear k] :
    IsLinearBimodule (ofFunctor k F) :=
  ⟨fun A' A r f g => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun (h : F.obj A ⟶ B) => by
      change F.map (r • f + g) ≫ h = r • (F.map f ≫ h) + F.map g ≫ h
      rw [F.map_add, F.map_smul, Preadditive.add_comp, Linear.smul_comp]⟩

/-- A linear functor between two categories gives a bimodule between them. -/
theorem exists_bimodule_ofFunctor (F : C ⥤ D) [F.Additive] [F.Linear k] :
    ∃ K : Bimodule k C D, K.obj = ofFunctor k F :=
  ⟨⟨_, isLinearBimodule_ofFunctor F⟩, rfl⟩

/-- Linearity is additivity together with commutation with scalars. -/
theorem isLinearBimodule_iff (K : PreBimodule k C D) :
    IsLinearBimodule K ↔
      (∀ ⦃A' A : C⦄ (f g : A' ⟶ A), K.map (f + g).op = K.map f.op + K.map g.op) ∧
        ∀ ⦃A' A : C⦄ (r : k) (f : A' ⟶ A), K.map (r • f).op = r • K.map f.op := by
  refine ⟨fun h => ?_, fun h => ⟨fun A' A r f g => by rw [h.1, h.2]⟩⟩
  have hadd : ∀ ⦃A' A : C⦄ (f g : A' ⟶ A), K.map (f + g).op = K.map f.op + K.map g.op :=
    fun A' A f g => by simpa only [one_smul] using h.map_linear (1 : k) f g
  refine ⟨hadd, fun A' A r f => ?_⟩
  have h0 : K.map (0 : A' ⟶ A).op = 0 := by simpa using hadd (0 : A' ⟶ A) 0
  simpa only [add_zero, h0] using h.map_linear r f 0

/-- For one category, linearity is the bimodule condition on the curried functor. -/
theorem isLinearBimodule_iff_isBimodule (K : PreBimodule k C C) :
    IsLinearBimodule K ↔ IsBimodule k (K ⋙ ObjectProperty.ι _).flip := by
  constructor
  · intro h
    obtain ⟨hadd, hsmul⟩ := (isLinearBimodule_iff K).1 h
    refine ⟨fun {X Y Y'} f g => ?_, fun {X Y Y'} r f => ?_, fun {X X' Y} f g => ?_,
      fun {X X' Y} r f => ?_⟩
    · exact (congrArg _ (congrArg (· + g) (one_smul k f).symm)).trans
        (((K.obj (op X)).property (1 : k) f g).trans (by rw [one_smul]; rfl))
    · have h0 : (K.obj (op X)).obj.map (0 : Y ⟶ Y') = 0 := by
        simpa using (K.obj (op X)).property (1 : k) (0 : Y ⟶ Y') 0
      exact (congrArg _ (add_zero _).symm).trans
        (((K.obj (op X)).property r f 0).trans (by rw [h0, add_zero]; rfl))
    · exact congrArg (fun φ => φ.hom.app Y) (hadd f g)
    · exact congrArg (fun φ => φ.hom.app Y) (hsmul r f)
  · intro h
    exact ⟨fun A' A r f g => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
      (h.map_op_add (r • f) g).trans (congrArg (· + _) (h.map_op_smul r f))⟩

/-- The bimodule of the morphisms of a category. -/
def homBimodule (k : Type v) [CommRing k] (C : Type v) [SmallCategory C] [Preadditive C]
    [Linear k C] : Bimodule k C C :=
  ⟨ofFunctor k (𝟭 C), isLinearBimodule_ofFunctor _⟩

/-- A bimodule sends zero to zero in the variable of `C`. -/
theorem bimodule_map_zero (K : Bimodule k C D) (A' A : C) : K.obj.map (0 : A' ⟶ A).op = 0 := by
  simpa using ((isLinearBimodule_iff _).1 K.property).1 (0 : A' ⟶ A) 0

section Conjugation

/-- The category with one object and endomorphisms `ℂ` is linear. -/
@[instance_reducible]
def linearSingleObj : Linear ℂ (SingleObj ℂ) where
  homModule _ _ := inferInstanceAs (Module ℂ ℂ)
  smul_comp _ _ _ r f g := by
    change (show ℂ from g) * (r * (show ℂ from f)) = r * ((show ℂ from g) * (show ℂ from f))
    ring
  comp_smul _ _ _ f r g := by
    change r * (show ℂ from g) * (show ℂ from f) = r * ((show ℂ from g) * (show ℂ from f))
    ring

attribute [local instance] linearSingleObj

/-- The free module on the object. -/
def free : RightModule ℂ (SingleObj ℂ) :=
  (ofFunctor ℂ (𝟭 (SingleObj ℂ))).obj (op (SingleObj.star ℂ))

/-- The morphisms of the category with one object form a linear bimodule. -/
theorem isLinearBimodule_singleObj_hom :
    IsLinearBimodule (ofFunctor ℂ (𝟭 (SingleObj ℂ))) :=
  isLinearBimodule_ofFunctor _

theorem id_free_ne_zero : 𝟙 free ≠ 0 := fun h =>
  one_ne_zero (α := ℂ)
    (LinearMap.congr_fun
      (congrArg (fun φ => (φ.hom.app (SingleObj.star ℂ)).hom) h) (1 : ℂ))

/-- The free module, with the scalars acting on it through conjugation. -/
def conjugateTwist : PreBimodule ℂ (SingleObj ℂ) (SingleObj ℂ) where
  obj _ := free
  map f := (starRingEnd ℂ (show ℂ from f.unop)) • 𝟙 free
  map_id _ := by
    show starRingEnd ℂ (1 : ℂ) • 𝟙 free = _
    rw [map_one, one_smul]
  map_comp f g := by
    show starRingEnd ℂ ((show ℂ from f.unop) * (show ℂ from g.unop)) • 𝟙 free = _
    rw [map_mul, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]

/-- The twist by conjugation is additive. -/
theorem conjugateTwist_map_add {A' A : SingleObj ℂ} (f g : A' ⟶ A) :
    conjugateTwist.map (f + g).op = conjugateTwist.map f.op + conjugateTwist.map g.op := by
  show starRingEnd ℂ ((show ℂ from f) + (show ℂ from g)) • 𝟙 free = _
  rw [map_add, add_smul]
  rfl

/-- The twist by conjugation is not linear. -/
theorem not_isLinearBimodule_conjugateTwist : ¬ IsLinearBimodule conjugateTwist := fun h => by
  have hI := ((isLinearBimodule_iff _).1 h).2 (A' := SingleObj.star ℂ) (A := SingleObj.star ℂ)
    Complex.I (1 : ℂ)
  change starRingEnd ℂ (Complex.I * 1) • 𝟙 free = Complex.I • starRingEnd ℂ (1 : ℂ) • 𝟙 free at hI
  rw [mul_one, map_one, one_smul, Complex.conj_I, neg_smul, neg_eq_iff_add_eq_zero, ← two_smul ℂ,
    smul_smul] at hI
  exact id_free_ne_zero
    ((smul_eq_zero.1 hI).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))

/-- A constant bimodule at the free module is not linear. -/
theorem not_isLinearBimodule_const :
    ¬ IsLinearBimodule (C := SingleObj ℂ) ((Functor.const (SingleObj ℂ)ᵒᵖ).obj free) := fun h => by
  have h1 := ((isLinearBimodule_iff _).1 h).1 (A' := SingleObj.star ℂ) (A := SingleObj.star ℂ)
    (0 : ℂ) (0 : ℂ)
  exact id_free_ne_zero (by simpa using h1)

/-- The functor that sends every morphism to the identity of the free module underlies no
bimodule. -/
theorem bimodule_ne_const (K : Bimodule ℂ (SingleObj ℂ) (SingleObj ℂ)) :
    K.obj ≠ (Functor.const (SingleObj ℂ)ᵒᵖ).obj free := fun h =>
  not_isLinearBimodule_const (h ▸ K.property)

end Conjugation

end CategoryTheory.Linear.RightModule.LinearBimoduleSanity

end
