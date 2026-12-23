import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory.ModuleTwoCategory
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.FiniteSemisimple
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.MarkedModels
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.TwoComponents
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Condensed
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.EssSurj
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Linear
import Canon.Lemmas.HigherFusion.Suspension.ZeroModule
import Canon.Lemmas.HigherFusion.Suspension.Inclusion
import Canon.Lemmas.TensorCat.Suspension.ModDirectSums
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for linear equivalences with 2-categories of module categories

The identity of `Mod(A)` is a linear equivalence, and so is the pseudofunctor `Hom(X, -)` out of
two copies of the 2-category of finite semisimple categories for a suitable object `X`. Over the
zero monoidal category `Mod(A)` is a point up to equivalence. None of the three conditions can be
left out: with the scalars acting through complex conjugation the identity is no linear
equivalence, a point does not give all module categories of the category of vector spaces, and a
constant pseudofunctor out of too large a 2-category is no equivalence on 1-morphisms.
-/

namespace FurtherTheory.ModuleTwoCategorySanity

open CategoryTheory Bicategory Limits MonoidalCategory
open scoped MonoidalRightAction

universe w w' v' u' v u v₁ u₁

section Operations

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The linear operations of `Mod(A)` are the componentwise ones, and compositions are bilinear
for them: `Mod(A)` is a linear 2-category. -/
theorem componentwise_operations :
    (∀ {M N : SemisimpleModuleCat.{v, u} k A} {F G : M ⟶ N} (r : k) (s t : F ⟶ G) (m : M.carrier),
        (r • s + t).1.app m = r • s.1.app m + t.1.app m) ∧
      Bicategory.LocallyLinear k (SemisimpleModuleCat.{v, u} k A) :=
  ⟨fun _ _ _ _ => rfl, SemisimpleModuleCat.locallyLinear⟩

variable {B : Type u'} [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]

/-- A linear equivalence maps 2-morphisms bijectively, and linearly in each component. -/
theorem map₂_bijective_componentwise {F : B ⥤ᵖ SemisimpleModuleCat.{v, u} k A}
    (h : IsLinearEquivalenceToModuleTwoCategory F) {a b : B} (f g : a ⟶ b) :
    Function.Bijective (fun η : f ⟶ g => F.map₂ η) ∧
      ∀ (r : k) (η θ : f ⟶ g) (m : (F.obj a).carrier),
        (F.map₂ (r • η + θ)).1.app m = r • (F.map₂ η).1.app m + (F.map₂ θ).1.app m := by
  have := h.isEquivalence_mapFunctor a b
  refine ⟨⟨(F.mapFunctor a b).map_injective, (F.mapFunctor a b).map_surjective⟩,
    fun r η θ m => ?_⟩
  have := h.isLinear.additive a b
  have := h.isLinear.linear a b
  have e : (F.mapFunctor a b).map (r • η + θ) =
      r • (F.mapFunctor a b).map η + (F.mapFunctor a b).map θ := by
    rw [Functor.map_add, Functor.map_smul]
  exact congrArg (fun t => t.1.app m) e

/-- Linear equivalences with `Mod(A)` are the equivalences of linear 2-categories into `Mod(A)`:
linear pseudofunctors with a quasi-inverse. -/
theorem isLinearEquivalence_iff_isLinearBiequivalence
    (F : B ⥤ᵖ SemisimpleModuleCat.{v, u} k A) :
    IsLinearEquivalenceToModuleTwoCategory F ↔ HigherFusion.IsLinearBiequivalence k F :=
  ⟨fun h => ⟨h.isLinear, Pseudofunctor.IsBiequivalence.isEquivalence F
      ⟨h.exists_equivalence, h.isEquivalence_mapFunctor⟩⟩,
    fun h => ⟨h.isLinear, h.isEquivalence.isBiequivalence.1, h.isEquivalence.isBiequivalence.2⟩⟩

/-- The identity of `Mod(A)` is a linear equivalence. -/
theorem isLinearEquivalence_id :
    IsLinearEquivalenceToModuleTwoCategory
      (Pseudofunctor.id (SemisimpleModuleCat.{v, u} k A)) where
  isLinear := ⟨fun _ _ => ⟨rfl⟩, fun _ _ => ⟨fun _ _ => rfl⟩⟩
  exists_equivalence M := ⟨M, ⟨Bicategory.Equivalence.id M⟩⟩
  isEquivalence_mapFunctor _ _ :=
    { faithful := ⟨fun {_ _ _ _} h => h⟩
      full := ⟨fun {_ _} g => ⟨g, rfl⟩⟩
      essSurj := ⟨fun F => ⟨F, ⟨Iso.refl _⟩⟩⟩ }

end Operations

section Graded

open FinSemisimpleLinCat FinSemisimpleLinCat.Marked

/-- Two copies of the 2-category of finite semisimple categories form a finite semisimple
2-category. -/
theorem isFiniteSemisimpleTwoCategory_boolGraded_example (k : Type) [Field k] [IsAlgClosed k] :
    IsFiniteSemisimpleTwoCategory (BoolGraded k) k where
  isFiniteSemisimple := linearIsFiniteSemisimple_hom
  hasAdjoints f := hasAdjoints (fun a => a.prop) f
  hasFiniteDirectSums := hasFiniteDirectSums_boolGraded k
  separableMonadsSplit a p _ hp := exists_monadSplitting_boolGraded k a p hp
  finite_equivalenceClasses := finite_equivalenceClasses_of_finite k Bool _

/-- Two copies of the 2-category of finite semisimple categories are linearly equivalent to the
module categories of a multifusion category, the endomorphisms of an object that every object is
a retract of. -/
theorem exists_isLinearEquivalence_boolGraded (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (a : BoolGraded k),
      haveI := EndCat.monoidalPreadditive (a := a) k
      haveI := EndCat.monoidalLinear (a := a) k
      TensorCat.IsMultifusion k (EndCat a) ∧
        IsLinearEquivalenceToModuleTwoCategory (homModulePseudofunctor k
          ((isFiniteSemisimpleTwoCategory_boolGraded_example k).isFiniteSemisimple a)) := by
  have hB := isFiniteSemisimpleTwoCategory_boolGraded_example k
  obtain ⟨a, ha⟩ := hB.exists_forall_retract
  have := EndCat.monoidalPreadditive (a := a) k
  have := EndCat.monoidalLinear (a := a) k
  have := EndCat.isMultifusion (a := a) hB
  refine ⟨a, inferInstance, homModulePseudofunctor_isLinear k _,
    hB.exists_homModule_equivalence a, fun b c => ?_⟩
  obtain ⟨l, r, η, ε, h⟩ := ha b
  exact homModulePseudofunctor_mapFunctor_isEquivalence k _ η ε h
    (hB.isFiniteSemisimple b c).1.toIsIdempotentComplete

end Graded

/-- The constant pseudofunctor at an object. -/
def constant (B : Type u') [Bicategory.{w', v'} B] {C : Type u} [Bicategory.{v, v₁} C] (Z : C) :
    B ⥤ᵖ C where
  obj _ := Z
  map _ := 𝟙 Z
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (Bicategory.leftUnitor (𝟙 Z)).symm
  map₂_whisker_left := by intros; simp
  map₂_whisker_right := by intros; simp
  map₂_associator := by intros; simp [Bicategory.unitors_inv_equal]
  map₂_left_unitor := by intros; simp
  map₂_right_unitor := by intros; simp

section Constant

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  (B : Type u') [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]

/-- A pseudofunctor constant at the zero module category is linear. -/
theorem isLinear_constant :
    (constant B (SemisimpleModuleCat.zeroObj.{v, u} k A)).IsLinear k := by
  have hz (F : SemisimpleModuleCat.zeroObj.{v, u} k A ⟶ SemisimpleModuleCat.zeroObj.{v, u} k A) :
      IsZero F :=
    SemisimpleModuleCat.isZero_of_forall_isZero F fun X => TensorCat.ZeroCat.isZero _
  exact ⟨fun _ _ => ⟨(hz _).eq_of_src _ _⟩, fun _ _ => ⟨fun _ _ => (hz _).eq_of_src _ _⟩⟩

end Constant

section Zero

attribute [local instance] LocallyDiscrete.unique2Hom LocallyDiscrete.preadditiveHomBool
  LocallyDiscrete.linearHomBool LocallyDiscrete.preadditiveHomPUnit LocallyDiscrete.linearHomPUnit

/-- The zero category as a monoidal category. -/
@[reducible]
def zeroMonoidal : MonoidalCategory TensorCat.ZeroCat.{0, 0} :=
  letI : MonoidalCategoryStruct TensorCat.ZeroCat.{0, 0} :=
    { tensorObj := fun _ _ => default
      whiskerLeft := fun _ _ _ _ => 0
      whiskerRight := fun _ _ => 0
      tensorHom := fun _ _ => 0
      tensorUnit := default
      associator := fun _ _ _ => eqToIso (Subsingleton.elim _ _)
      leftUnitor := fun _ => eqToIso (Subsingleton.elim _ _)
      rightUnitor := fun _ => eqToIso (Subsingleton.elim _ _) }
  { tensorHom_def := fun _ _ => Subsingleton.elim _ _
    id_tensorHom_id := fun _ _ => Subsingleton.elim _ _
    tensorHom_comp_tensorHom := fun _ _ _ _ => Subsingleton.elim _ _
    whiskerLeft_id := fun _ _ => Subsingleton.elim _ _
    id_whiskerRight := fun _ _ => Subsingleton.elim _ _
    associator_naturality := fun _ _ _ => Subsingleton.elim _ _
    leftUnitor_naturality := fun _ => Subsingleton.elim _ _
    rightUnitor_naturality := fun _ => Subsingleton.elim _ _
    pentagon := fun _ _ _ _ => Subsingleton.elim _ _
    triangle := fun _ _ => Subsingleton.elim _ _ }

attribute [local instance] zeroMonoidal

/-- The tensor product of the zero category is additive. -/
theorem zeroMonoidalPreadditive : MonoidalPreadditive TensorCat.ZeroCat.{0, 0} where
  whiskerLeft_zero := by intros; exact Subsingleton.elim _ _
  zero_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerLeft_add := by intros; exact Subsingleton.elim _ _
  add_whiskerRight := by intros; exact Subsingleton.elim _ _

attribute [local instance] zeroMonoidalPreadditive

/-- The tensor product of the zero category is linear. -/
theorem zeroMonoidalLinear (k : Type) [Field k] : MonoidalLinear k TensorCat.ZeroCat.{0, 0} where
  whiskerLeft_smul := by intros; exact Subsingleton.elim _ _
  smul_whiskerRight := by intros; exact Subsingleton.elim _ _

attribute [local instance] zeroMonoidalLinear

/-- Over the zero monoidal category every module category is equivalent to the zero one. -/
theorem nonempty_equivalence_zero (M : SemisimpleModuleCat.{0, 0} ℚ TensorCat.ZeroCat.{0, 0}) :
    Nonempty (Bicategory.Equivalence
      (SemisimpleModuleCat.zeroObj.{0, 0} ℚ TensorCat.ZeroCat.{0, 0}) M) := by
  have hobj (N : SemisimpleModuleCat.{0, 0} ℚ TensorCat.ZeroCat.{0, 0}) (X : N.carrier) :
      IsZero X := by
    refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_)
      (ρᵣ X : X ⊙ᵣ 𝟙_ TensorCat.ZeroCat.{0, 0} ≅ X).symm
    rw [← MonoidalRightAction.actionHomRight_id (𝟙_ TensorCat.ZeroCat.{0, 0}) X,
      Subsingleton.elim (𝟙 (𝟙_ TensorCat.ZeroCat.{0, 0})) 0]
    simpa using IsLinearRightAction.actionHomRight_smul (k := ℚ) (0 : ℚ) X
      (0 : 𝟙_ TensorCat.ZeroCat.{0, 0} ⟶ 𝟙_ TensorCat.ZeroCat.{0, 0})
  have hz {L N : SemisimpleModuleCat.{0, 0} ℚ TensorCat.ZeroCat.{0, 0}} (F : L ⟶ N) : IsZero F :=
    SemisimpleModuleCat.isZero_of_forall_isZero F fun X => hobj N _
  let Z := SemisimpleModuleCat.zeroObj.{0, 0} ℚ TensorCat.ZeroCat.{0, 0}
  let f : Z ⟶ M := SemisimpleModuleCat.inl Z M ≫ SemisimpleModuleCat.snd Z M
  let g : M ⟶ Z := SemisimpleModuleCat.inl M Z ≫ SemisimpleModuleCat.snd M Z
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := f) (g := g)
    ((hz (𝟙 Z)).iso (hz (f ≫ g))) ((hz (g ≫ f)).iso (hz (𝟙 M)))⟩

/-- Over the zero monoidal category the point is linearly equivalent to the module categories. -/
theorem isLinearEquivalence_point :
    IsLinearEquivalenceToModuleTwoCategory (k := ℚ)
      (constant (LocallyDiscrete (Discrete PUnit.{1}))
        (SemisimpleModuleCat.zeroObj.{0, 0} ℚ TensorCat.ZeroCat.{0, 0})) where
  isLinear := isLinear_constant _
  exists_equivalence M := ⟨⟨⟨PUnit.unit⟩⟩, nonempty_equivalence_zero M⟩
  isEquivalence_mapFunctor a b := by
    have hz (F : SemisimpleModuleCat.zeroObj.{0, 0} ℚ TensorCat.ZeroCat.{0, 0} ⟶
        SemisimpleModuleCat.zeroObj.{0, 0} ℚ TensorCat.ZeroCat.{0, 0}) : IsZero F :=
      SemisimpleModuleCat.isZero_of_forall_isZero F fun X => TensorCat.ZeroCat.isZero _
    exact
      { faithful := ⟨fun {_ _ _ _} _ => Subsingleton.elim _ _⟩
        full := ⟨fun {_ _} _ => ⟨default, (hz _).eq_of_src _ _⟩⟩
        essSurj := ⟨fun F => ⟨⟨eqToHom (Subsingleton.elim _ _)⟩, ⟨(hz _).iso (hz F)⟩⟩⟩ }

/-- Two points with no 1-morphism between them are not. -/
theorem not_isLinearEquivalence_twoPoints :
    ¬ IsLinearEquivalenceToModuleTwoCategory (k := ℚ)
      (constant (LocallyDiscrete (Discrete Bool))
        (SemisimpleModuleCat.zeroObj.{0, 0} ℚ TensorCat.ZeroCat.{0, 0})) := fun h => by
  have := h.isEquivalence_mapFunctor ⟨⟨false⟩⟩ ⟨⟨true⟩⟩
  exact LocallyDiscrete.isEmpty_hom_bool.false (((constant (LocallyDiscrete (Discrete Bool))
    (SemisimpleModuleCat.zeroObj.{0, 0} ℚ TensorCat.ZeroCat.{0, 0})).mapFunctor
      ⟨⟨false⟩⟩ ⟨⟨true⟩⟩).objPreimage (𝟙 _))

/-- Nor is the constant pseudofunctor out of the module categories of the vector spaces, which
kills the nonzero 2-morphisms. -/
theorem not_isLinearEquivalence_collapse :
    ¬ IsLinearEquivalenceToModuleTwoCategory (k := ℚ)
      (constant (SemisimpleModuleCat.{0, 1} ℚ (FGModuleCat.{0} ℚ))
        (SemisimpleModuleCat.zeroObj.{0, 0} ℚ TensorCat.ZeroCat.{0, 0})) := fun h => by
  have := TensorCat.fgModuleCat_isMultifusion (k := ℚ)
  let M := TensorCat.Suspension.regular ℚ (FGModuleCat.{0} ℚ)
  have h' := (map₂_bijective_componentwise h (𝟙 M) (𝟙 M)).1.1 (a₁ := 𝟙 (𝟙 M)) (a₂ := 0) rfl
  have h1 := congrArg (fun t : 𝟙 M ⟶ 𝟙 M => t.1.app (𝟙_ (FGModuleCat.{0} ℚ))) h'
  have h2 : (1 : ℚ) = 0 := congrArg (fun f => f.hom.hom (1 : ℚ)) h1
  exact one_ne_zero h2

/-- A point is not linearly equivalent to the module categories of the vector spaces. -/
theorem not_isLinearEquivalence_point_vectorSpaces :
    ¬ IsLinearEquivalenceToModuleTwoCategory (k := ℚ)
      (constant (LocallyDiscrete (Discrete PUnit.{1}))
        (SemisimpleModuleCat.zeroObj.{0, 1} ℚ (FGModuleCat.{0} ℚ))) := fun h => by
  have := TensorCat.fgModuleCat_isMultifusion (k := ℚ)
  have := SemisimpleModuleCat.locallyLinear.{0, 1} (k := ℚ) (A := FGModuleCat.{0} ℚ)
  let M := TensorCat.Suspension.regular ℚ (FGModuleCat.{0} ℚ)
  obtain ⟨_, ⟨e⟩⟩ := h.exists_equivalence M
  let Z := SemisimpleModuleCat.zeroObj.{0, 1} ℚ (FGModuleCat.{0} ℚ)
  have hZ : IsZero (𝟙 Z) :=
    SemisimpleModuleCat.isZero_of_forall_isZero _ fun X => TensorCat.ZeroCat.isZero _
  have hM : IsZero (𝟙 M) := HigherFusion.Suspension.isZero_id_of_equivalence ℚ (b := Z)
    e.inv e.hom e.counit.symm hZ
  have h1 := (IsZero.iff_id_eq_zero _).1
    (HigherFusion.Suspension.isZero_carrier_of_isZero_id hM (𝟙_ (FGModuleCat.{0} ℚ)))
  have h2 : (1 : ℚ) = 0 := congrArg (fun f => f.hom.hom (1 : ℚ)) h1
  exact one_ne_zero h2

/-- The spaces of 2-morphisms of `Mod(A)` with the scalars acting through complex
conjugation. -/
noncomputable abbrev conjugateLinear (M N : SemisimpleModuleCat.{0, 1} ℂ (FGModuleCat.{0} ℂ)) :
    Linear ℂ (M ⟶ N) where
  homModule F G := Module.compHom (F ⟶ G) (starRingEnd ℂ)
  smul_comp _ _ _ r f g :=
    (SemisimpleModuleCat.homLinear M N).smul_comp _ _ _ (starRingEnd ℂ r) f g
  comp_smul _ _ _ f r g :=
    (SemisimpleModuleCat.homLinear M N).comp_smul _ _ _ f (starRingEnd ℂ r) g

/-- With the scalars of the source acting through complex conjugation the identity is not a
linear equivalence. -/
theorem not_isLinearEquivalence_conjugate :
    ¬ @IsLinearEquivalenceToModuleTwoCategory ℂ _ (SemisimpleModuleCat.{0, 1} ℂ (FGModuleCat.{0} ℂ))
      _ _ conjugateLinear _ _ _ _ _ _ _ (Pseudofunctor.id _) := by
  intro h
  have := TensorCat.fgModuleCat_isMultifusion (k := ℂ)
  let M := TensorCat.Suspension.regular ℂ (FGModuleCat.{0} ℂ)
  obtain ⟨⟨-, hlin⟩, -, -⟩ := h
  obtain ⟨hs⟩ := hlin M M
  have hl := @hs (𝟙 M) (𝟙 M) (𝟙 (𝟙 M)) Complex.I
  have h1 := congrArg (fun t : 𝟙 M ⟶ 𝟙 M =>
    (t.1.app (𝟙_ (FGModuleCat.{0} ℂ))).hom.hom (1 : ℂ)) hl
  have h2 : starRingEnd ℂ Complex.I * 1 = Complex.I * 1 := h1
  have h3 := congrArg Complex.im h2
  simp at h3
  norm_num at h3

end Zero

end FurtherTheory.ModuleTwoCategorySanity
