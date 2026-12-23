import Canon.CategoryTheory.Monoidal.Module.Category
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.RingTheory.Finiteness.Cardinality


namespace CategoryTheory.ExactModuleCatWidening

open Limits MonoidalCategory

theorem not_finiteDimensional_hom_rat_finsupp :
    ¬ FiniteDimensional ℚ (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℕ →₀ ℚ)) := by
  intro h
  have e : (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℕ →₀ ℚ)) ≃ₗ[ℚ] (ℕ →₀ ℚ) :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℚ ℚ (ℕ →₀ ℚ))
  have : FiniteDimensional ℚ (ℕ →₀ ℚ) := Module.Finite.equiv e
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

abbrev ZeroCat : Type 1 := ModuleCat.{0} PUnit.{1}

theorem ZeroCat.isZero (X : ZeroCat) : IsZero X :=
  have : Subsingleton X := Module.subsingleton PUnit.{1} X
  ModuleCat.isZero_of_subsingleton X

theorem ZeroCat.hom_eq {X Y : ZeroCat} (f g : X ⟶ Y) : f = g :=
  (ZeroCat.isZero X).eq_of_src f g

noncomputable def ZeroCat.isLimit {J : Type*} [Category J] {F : J ⥤ ZeroCat} (c : Cone F) :
    IsLimit c where
  lift s := (ZeroCat.isZero c.pt).from_ s.pt
  fac _ _ := ZeroCat.hom_eq _ _
  uniq _ _ _ := ZeroCat.hom_eq _ _

noncomputable def ZeroCat.isColimit {J : Type*} [Category J] {F : J ⥤ ZeroCat}
    (c : Cocone F) : IsColimit c where
  desc s := (ZeroCat.isZero c.pt).to_ s.pt
  fac _ _ := ZeroCat.hom_eq _ _
  uniq _ _ _ := ZeroCat.hom_eq _ _

@[reducible]
def zeroCatAction : MonoidalLeftAction (ModuleCat.{0} ℚ) ZeroCat where
  actionObj _ m := m
  actionHomLeft _ m := 𝟙 m
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ m := Iso.refl m
  actionUnitIso m := Iso.refl m
  actionHom_def := by intros; exact ZeroCat.hom_eq _ _
  actionHomRight_id := by intros; exact ZeroCat.hom_eq _ _
  id_actionHomLeft := by intros; exact ZeroCat.hom_eq _ _
  actionHom_comp := by intros; exact ZeroCat.hom_eq _ _
  actionAssocIso_hom_naturality := by intros; exact ZeroCat.hom_eq _ _
  actionUnitIso_hom_naturality := by intros; exact ZeroCat.hom_eq _ _
  whiskerLeft_actionHomLeft := by intros; exact ZeroCat.hom_eq _ _
  whiskerRight_actionHomLeft := by intros; exact ZeroCat.hom_eq _ _
  associator_actionHom := by intros; exact ZeroCat.hom_eq _ _
  leftUnitor_actionHom := by intros; exact ZeroCat.hom_eq _ _
  rightUnitor_actionHom := by intros; exact ZeroCat.hom_eq _ _

noncomputable def exactModuleCatZeroRat : ExactModuleCat (ModuleCat.{0} ℚ) ℚ :=
  letI := zeroCatAction
  { carrier := ZeroCat
    finiteDimensional_hom := fun X Y =>
      have : Subsingleton (X ⟶ Y) := ⟨ZeroCat.hom_eq⟩
      inferInstance
    isFiniteLength := fun X => ⟨isArtinianObject_of_isZero (ZeroCat.isZero X),
      isNoetherianObject_of_isZero (ZeroCat.isZero X)⟩
    isLinearLeftAction :=
      ⟨by intros; exact ZeroCat.hom_eq _ _, by intros; exact ZeroCat.hom_eq _ _,
        by intros; exact ZeroCat.hom_eq _ _, by intros; exact ZeroCat.hom_eq _ _⟩
    preservesFiniteLimits_actionRight := fun _ =>
      ⟨fun _ _ _ => ⟨⟨fun _ => ⟨ZeroCat.isLimit _⟩⟩⟩⟩
    preservesFiniteColimits_actionRight := fun _ =>
      ⟨fun _ _ _ => ⟨⟨fun _ => ⟨ZeroCat.isColimit _⟩⟩⟩⟩
    projective_actionObj := fun _ _ m => (ZeroCat.isZero m).projective }

theorem exactModuleCat_widening :
    ¬ FiniteDimensional ℚ (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℕ →₀ ℚ)) ∧
      Nonempty (exactModuleCatZeroRat ⟶ exactModuleCatZeroRat) :=
  ⟨not_finiteDimensional_hom_rat_finsupp, ⟨𝟙 exactModuleCatZeroRat⟩⟩

end CategoryTheory.ExactModuleCatWidening
