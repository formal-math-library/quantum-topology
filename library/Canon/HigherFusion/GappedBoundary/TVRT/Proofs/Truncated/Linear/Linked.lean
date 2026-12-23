/-
Objects that correspond under an equivalence of categories, with their endomorphisms.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Objects that correspond under an equivalence

An equivalence of complex linear categories need not be linear. On the endomorphisms of an object
that has only numbers for endomorphisms it is still given by an automorphism of the complex numbers.

* `FurtherProofs.TVRT.Linked a b R`: an equivalence takes `a` to `b`, and endomorphisms of `a` to
  those endomorphisms of `b` that `R` relates to them.
* `FurtherProofs.TVRT.exists_ringEquiv_of_linked`: the automorphism of the complex numbers.
-/

open CategoryTheory

universe v v' v'' u u' u''

namespace FurtherProofs.TVRT

/-- The objects `a` and `b` of two categories correspond under an equivalence that carries
endomorphisms of `a` to the endomorphisms of `b` that `R` relates to them. -/
def Linked {𝒜 : Type u} {ℬ : Type u'} [Category.{v} 𝒜] [Category.{v'} ℬ] (a : 𝒜) (b : ℬ)
    (R : (a ⟶ a) → (b ⟶ b) → Prop) : Prop :=
  ∃ (T : 𝒜 ⥤ ℬ) (i : T.obj a ≅ b), T.IsEquivalence ∧ ∀ f g, R f g → T.map f ≫ i.hom = i.hom ≫ g

namespace Linked

variable {𝒜 : Type u} {ℬ : Type u'} {𝒞 : Type u''} [Category.{v} 𝒜] [Category.{v'} ℬ]
  [Category.{v''} 𝒞] {a : 𝒜} {b : ℬ} {c : 𝒞} {R : (a ⟶ a) → (b ⟶ b) → Prop}
  {S : (b ⟶ b) → (c ⟶ c) → Prop}

theorem symm (h : Linked a b R) : Linked b a (fun g f => R f g) := by
  obtain ⟨T, i, _, h⟩ := h
  let e := T.asEquivalence
  let i' : e.functor.obj a ≅ b := i
  refine ⟨e.inverse, e.inverse.mapIso i'.symm ≪≫ (e.unitIso.app a).symm, inferInstance,
    fun g f hfg => ?_⟩
  have h₁ : g = i'.inv ≫ e.functor.map f ≫ i'.hom := by
    rw [show e.functor.map f ≫ i'.hom = i'.hom ≫ g from h f g hfg, Iso.inv_hom_id_assoc]
  rw [h₁]
  simp

theorem trans (h : Linked a b R) (h' : Linked b c S) :
    Linked a c (fun f k => ∃ g, R f g ∧ S g k) := by
  obtain ⟨T, i, _, h⟩ := h
  obtain ⟨T', i', _, h'⟩ := h'
  refine ⟨T ⋙ T', T'.mapIso i ≪≫ i', inferInstance, fun f k ⟨g, hg, hk⟩ => ?_⟩
  simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← h' g k hk, ← Category.assoc, ← T'.map_comp, h f g hg, T'.map_comp, Category.assoc]

theorem mono (h : Linked a b R) {R' : (a ⟶ a) → (b ⟶ b) → Prop} (hR : ∀ f g, R' f g → R f g) :
    Linked a b R' := by
  obtain ⟨T, i, hT, h⟩ := h
  exact ⟨T, i, hT, fun f g hfg => h f g (hR f g hfg)⟩

theorem of_functor (F : 𝒜 ⥤ ℬ) [F.IsEquivalence] (i : F.obj a ≅ b) :
    Linked a b (fun f g => F.map f ≫ i.hom = i.hom ≫ g) :=
  ⟨F, i, inferInstance, fun _ _ h => h⟩

end Linked

section Scalars

open Limits

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [Linear ℂ 𝒜] [HasBinaryBiproducts 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Preadditive ℬ] [Linear ℂ ℬ]

/-- An equivalence of complex linear categories, not assumed linear, acts on the numbers among the
endomorphisms of an object by an automorphism of the complex numbers, when its image has only
numbers for endomorphisms. -/
theorem exists_ringEquiv_of_linked {a : 𝒜} {b : ℬ} {R : (a ⟶ a) → (b ⟶ b) → Prop}
    (h : Linked a b R) [Module.Finite ℂ (a ⟶ a)]
    (hb : Function.Bijective (algebraMap ℂ (End b))) :
    ∃ σ : ℂ ≃+* ℂ, ∀ z w : ℂ, R (z • 𝟙 a) (w • 𝟙 b) → w = σ z := by
  obtain ⟨T, i, _, h⟩ := h
  have : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryProducts T
  have : T.Additive := Functor.additive_of_preservesBinaryBiproducts T
  let e : End a ≃+* End b :=
    { toFun f := i.inv ≫ T.map f ≫ i.hom
      invFun g := T.preimage (i.hom ≫ g ≫ i.inv)
      left_inv f := T.map_injective (by simp)
      right_inv g := by simp
      map_mul' f g := by simp [End.mul_def]
      map_add' f g := by
        change i.inv ≫ T.map ((f : a ⟶ a) + g) ≫ i.hom =
          i.inv ≫ T.map f ≫ i.hom + i.inv ≫ T.map g ≫ i.hom
        rw [T.map_add]
        simp }
  let β := RingEquiv.ofBijective _ hb
  have : Module.Finite ℂ (End a) := ‹Module.Finite ℂ (a ⟶ a)›
  have : IsDomain (End a) := (e.trans β.symm).toMulEquiv.isDomain ℂ
  have hα : Function.Bijective (algebraMap ℂ (End a)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(RingEquiv.ofBijective _ hα).trans (e.trans β.symm), fun z w hzw => β.injective ?_⟩
  simp only [RingEquiv.coe_trans, Function.comp_apply, RingEquiv.apply_symm_apply]
  change w • 𝟙 b = i.inv ≫ T.map (z • 𝟙 a) ≫ i.hom
  rw [h _ _ hzw, Iso.inv_hom_id_assoc]

end Scalars

end FurtherProofs.TVRT
