/-
A module category with a projective separator is the category of right modules over an algebra.
-/
import Canon.Lemmas.Ostrik.RightModule
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.Finite.Injectives
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.TensorCat.RightModule.Iso
import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# Module categories as categories of modules over an algebra

Let a rigid abelian monoidal category `B` act on an abelian category `N`, with internal Homs out of
a projective separator `q`, and let `A = Hom(q, q)`. Then `n ↦ Hom(q, n)` is an equivalence from
`N` to the right `A`-modules in `B`. No semisimplicity is assumed.

* `ComplementaryLemmas.ModuleCategoryModules.presentation`: for an action `X ⊗ A ⟶ X`, its difference with
  the evaluation of `A` on `q`, a morphism `(X ⊗ A) ⊙ₗ q ⟶ X ⊙ₗ q`. The cokernel is the object of
  `N` that corresponds to `X`.
* `ComplementaryLemmas.ModuleCategoryModules.toRightModule_isEquivalence`: the equivalence.
* `ComplementaryLemmas.ModuleCategoryModules.exists_isEquivalence`: every finite module category over a
  finite rigid linear monoidal category is of this form, by a linear functor of module categories.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
  TensorCat.Ostrik

namespace ComplementaryLemmas.ModuleCategoryModules

section Presentation

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Preadditive B] {N : Type u₂}
  [Category.{v₂} N] [Preadditive N] [MonoidalLeftAction B N] {q : N}
  (ih : ∀ n : N, InternalHom B q n) {X : B} (a : X ⊗ (ih q).obj ⟶ X)

/-- The morphism `(X ⊗ A) ⊙ₗ q ⟶ X ⊙ₗ q` whose cokernel corresponds to an object `X` with an action
`a` of the internal endomorphisms `A` of `q`. -/
def presentation : (X ⊗ (ih q).obj) ⊙ₗ q ⟶ X ⊙ₗ q :=
  a ⊵ₗ q - (αₗ X (ih q).obj q).hom ≫ X ⊴ₗ (ih q).ev

/-- The internal Hom functor takes the presentation to the first differential of the bar
resolution. -/
theorem tau_ihomMap_presentation [(ihom ih).Additive] :
    tau ih (X ⊗ (ih q).obj) q ≫ ihomMap ih (presentation ih a) =
      (a ▷ (ih q).obj - (α_ X (ih q).obj (ih q).obj).hom ≫ X ◁ ract ih q) ≫ tau ih X q := by
  have hsub : ihomMap ih (presentation ih a) = ihomMap ih (a ⊵ₗ q) -
      ihomMap ih ((αₗ X (ih q).obj q).hom ≫ X ⊴ₗ (ih q).ev) := (ihom ih).map_sub
  rw [hsub, ihomMap_comp, Preadditive.comp_sub, Preadditive.sub_comp, ← tau_naturality_left,
    ← Category.assoc (tau ih _ q), tau_associativity, Category.assoc, Category.assoc,
    Category.assoc, ← tau_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc,
    tau_ihomMap_ev]

end Presentation

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Abelian B] [RigidCategory B]
  {N : Type u₂} [Category.{v₂} N] [Abelian N] [MonoidalLeftAction B N] {q : N}
  (ih : ∀ n : N, InternalHom B q n)

/-- Every right module over the internal endomorphisms of a projective object `q` is the internal
Hom from `q` to some object. -/
theorem exists_iso [Projective q] [(ihom ih).Additive] {X : B} (a : X ⊗ (ih q).obj ⟶ X)
    (h1 : X ◁ (ih q).unit ≫ a = (ρ_ X).hom)
    (h2 : X ◁ ract ih q ≫ a = (α_ X (ih q).obj (ih q).obj).inv ≫ a ▷ (ih q).obj ≫ a) :
    ∃ (n : N) (e : X ≅ (ih n).obj), a ≫ e.hom = e.hom ▷ (ih q).obj ≫ ract ih n := by
  have hc := preservesFiniteColimits_ihom ih
  have hτ (Y : B) : IsIso (tau ih Y q) := isIso_tau ih Y Yᘁ q
  let A : B := (ih q).obj
  let d : (X ⊗ A) ⊗ A ⟶ X ⊗ A := a ▷ A - (α_ X A A).hom ≫ X ◁ ract ih q
  -- the unit contracts the bar resolution
  let s₀ : X ⟶ X ⊗ A := (ρ_ X).inv ≫ X ◁ (ih q).unit
  let s₁ : X ⊗ A ⟶ (X ⊗ A) ⊗ A := (ρ_ (X ⊗ A)).inv ≫ (X ⊗ A) ◁ (ih q).unit
  have hs₀ : s₀ ≫ a = 𝟙 X := by rw [Category.assoc, h1, Iso.inv_hom_id]
  have hs₁ : s₁ ≫ d = a ≫ s₀ - 𝟙 (X ⊗ A) := by
    have e1 : s₁ ≫ a ▷ A = a ≫ s₀ := by
      change ((ρ_ (X ⊗ A)).inv ≫ (X ⊗ A) ◁ (ih q).unit) ≫ a ▷ A = a ≫ (ρ_ X).inv ≫ X ◁ (ih q).unit
      rw [Category.assoc, whisker_exchange, ← Category.assoc, ← rightUnitor_inv_naturality,
        Category.assoc]
    have e2 : s₁ ≫ (α_ X A A).hom ≫ X ◁ ract ih q = 𝟙 _ := by
      have hu : A ◁ (ih q).unit ≫ ract ih q = (ρ_ A).hom := InternalHom.comp_unit (ih q) (ih q)
      change ((ρ_ (X ⊗ A)).inv ≫ (X ⊗ A) ◁ (ih q).unit) ≫ (α_ X A A).hom ≫ X ◁ ract ih q = 𝟙 _
      rw [Category.assoc, associator_naturality_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp, hu, ← rightUnitor_tensor_hom, Iso.inv_hom_id]
    rw [Preadditive.comp_sub, e1, e2]
  -- the object of the module category, and its internal Hom as a cokernel
  let n : N := cokernel (presentation ih a)
  let p : (ih (X ⊙ₗ q)).obj ⟶ (ih n).obj := ihomMap ih (cokernel.π (presentation ih a))
  have hp0 : ihomMap ih (presentation ih a) ≫ p = 0 := by
    have h := congrArg (Ostrik.ihom ih).map (cokernel.condition (presentation ih a))
    rwa [Functor.map_comp, Functor.map_zero] at h
  have hp : IsColimit (CokernelCofork.ofπ p hp0) :=
    CokernelCofork.mapIsColimit _ (cokernelIsCokernel (presentation ih a)) (Ostrik.ihom ih)
  have hepi : Epi p := epi_of_isColimit_cofork hp
  let g : X ⊗ A ⟶ (ih n).obj := tau ih X q ≫ p
  have hdg : d ≫ g = 0 := by
    rw [← Category.assoc, ← tau_ihomMap_presentation, Category.assoc, hp0, comp_zero]
  have hag : a ≫ s₀ ≫ g = g := by
    have h : (a ≫ s₀ - 𝟙 _) ≫ g = 0 := by rw [← hs₁, Category.assoc, hdg, comp_zero]
    rwa [Preadditive.sub_comp, Category.id_comp, Category.assoc, sub_eq_zero] at h
  have hda : d ≫ a = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, h2, Iso.hom_inv_id_assoc, sub_self]
  obtain ⟨r, hr⟩ := CokernelCofork.IsColimit.desc' hp (inv (tau ih X q) ≫ a) (by
    rw [← cancel_epi (tau ih (X ⊗ A) q), comp_zero, ← Category.assoc, tau_ihomMap_presentation,
      Category.assoc, IsIso.hom_inv_id_assoc, hda])
  change p ≫ r = _ at hr
  have hgr : g ≫ r = a := by rw [Category.assoc, hr, IsIso.hom_inv_id_assoc]
  refine ⟨n, ⟨s₀ ≫ g, r, ?_, ?_⟩, ?_⟩
  · exact (Category.assoc s₀ g r).trans ((congrArg (s₀ ≫ ·) hgr).trans hs₀)
  · rw [← cancel_epi p, ← Category.assoc, hr, Category.assoc, hag, IsIso.inv_hom_id_assoc,
      Category.comp_id]
  · have hae : IsSplitEpi (a ▷ A) := IsSplitEpi.mk' ⟨s₀ ▷ A, by
      rw [← comp_whiskerRight, hs₀, id_whiskerRight]⟩
    change a ≫ s₀ ≫ g = (s₀ ≫ g) ▷ A ≫ ract ih n
    rw [← cancel_epi (a ▷ A), ← comp_whiskerRight_assoc, hag]
    have h3 : a ▷ A ≫ g = (α_ X A A).hom ≫ X ◁ ract ih q ≫ g := by
      rwa [Preadditive.sub_comp, sub_eq_zero, Category.assoc] at hdg
    rw [h3, comp_whiskerRight, Category.assoc, ← ract_ihomMap, ← Category.assoc (tau ih X q ▷ A),
      tau_ract, Category.assoc, Category.assoc]

/-- Every morphism of right modules between internal Homs from a projective separator `q` comes from
a morphism of the module category. -/
theorem exists_ihomMap_eq [Projective q] [(ihom ih).Additive] (hq : IsSeparator q) {n n' : N}
    (f : (ih n).obj ⟶ (ih n').obj) (hf : ract ih n ≫ f = f ▷ (ih q).obj ≫ ract ih n') :
    ∃ g : n ⟶ n', ihomMap ih g = f := by
  obtain ⟨hn⟩ := isColimit_presentation ih hq n
  obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' hn (f ⊵ₗ q ≫ (ih n').ev) (by
    rw [presentationMap, Preadditive.sub_comp, sub_eq_zero, ← comp_actionHomLeft_assoc, hf,
      comp_actionHomLeft, Category.assoc, ract_ev, whiskerRight_actionHomLeft, Category.assoc,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc])
  exact ⟨g, (ih n').hom_ext_ev ((ihomMap_ev ih g).trans hg)⟩

/-- A module category over a rigid abelian monoidal category with a projective separator `q` is
equivalent to the right modules over the internal endomorphisms of `q`, by the internal Hom. -/
theorem toRightModule_isEquivalence [Projective q] [(ihom ih).Additive] (hq : IsSeparator q) :
    (toRightModule ih).IsEquivalence where
  faithful := ⟨fun h => (faithful_ihom ih hq).map_injective (congrArg Subtype.val h)⟩
  full := ⟨fun f => (exists_ihomMap_eq ih hq f.1 f.2).imp fun _ h => RightMod.hom_ext h⟩
  essSurj := ⟨fun R => by
    obtain ⟨n, e, he⟩ := exists_iso ih R.act R.act_one R.act_mul
    exact ⟨n, ⟨(RightMod.isoMk e he).symm⟩⟩⟩

/-- A finite module category over a finite rigid linear monoidal category is equivalent to the right
modules over an algebra, by a linear functor of module categories. -/
theorem exists_isEquivalence {k : Type w} [Field k] {B : Type u} [Category.{v} B]
    [MonoidalCategory B] [Preadditive B] [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B]
    [RigidCategory B] [IsFiniteAbelian k B] {N : Type u} [Category.{v} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction B N] [IsFiniteAbelian k N]
    (hN : IsRightExactBilinear k (curriedAction B N)) :
    ∃ (A : Mon B) (F : N ⥤ RightMod A.X) (_ : F.Additive),
      F.IsEquivalence ∧ F.Linear k ∧ Nonempty (F.LeftLinear B) := by
  obtain ⟨aB, haB⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst haB
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haN
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := N)
  obtain ⟨q, hq, hdet⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := N))
    (IsFiniteAbelian.finite_simples (k := k) (C := N))
  have hsep : IsSeparator q := (Preadditive.isSeparator_iff q).2 fun _ _ f h =>
    FiniteModules.eq_zero_of_forall_comp_eq_zero q hdet f h
  have hih (n : N) : Nonempty (InternalHom B q n) :=
    nonempty_internalHom_of_isFiniteAbelian (IsLocallyFinite.finite_hom (k := k)) hN q n
  let ih (n : N) : InternalHom B q n := (hih n).some
  have : ActionLinear k B N := actionLinear_of_isRightExactBilinear hN
  have : (Ostrik.ihom ih).Additive := ihom_additive (k := k) ih
  have hadd : (toRightModule ih).Additive := toRightModule_additive k ih
  exact ⟨endMon ih, toRightModule ih, hadd, toRightModule_isEquivalence ih hsep,
    toRightModule_linear k ih,
    ⟨toRightModuleLeftLinear ih fun X n => isIso_tau ih X Xᘁ n⟩⟩

end ComplementaryLemmas.ModuleCategoryModules
