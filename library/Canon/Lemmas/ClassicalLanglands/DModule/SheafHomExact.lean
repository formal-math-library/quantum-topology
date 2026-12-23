/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# Homomorphisms out of a degreewise split sequence

The complex of sheaves of homomorphisms into a fixed complex is additive in the source and takes
degreewise split short exact sequences of complexes to short exact sequences, reversed.

## Main results

* `ClassicalLanglands.SheafHomComplex.shortExact_map_op`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)

instance : (functor hcomm I).Additive where
  map_add {K _ f g} := HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
      fun z : Sections I K.unop n φ U.unop =>
        (congrArg (fun w => w.comp z (zero_add n))
          (HomComplex.Cochain.ofHom_add f.unop g.unop)).trans
            (HomComplex.Cochain.add_comp _ _ _ _)))

section Sections

variable {K L : CochainComplex (SheafOfModules.{u} R) ℤ}

theorem precomp_app_apply (f : K ⟶ L) (n : ℤ) (U : (Opens T)ᵒᵖ)
    (z : Sections I L n φ U.unop) :
    ((precomp hcomm I f n).val.app U z : Sections I K n φ U.unop) =
      (HomComplex.Cochain.ofHom f).comp z (zero_add n) :=
  rfl

variable {J : CochainComplex (SheafOfModules.{u} R) ℤ} {U : Opens T} {n : ℤ}

/-- Cochains on a complex killing the first map of a degreewise split sequence come from the
last, and composition with a degreewise split surjection is injective. -/
theorem exact_cochains (f : K ⟶ L) (g : L ⟶ J) (w : f ≫ g = 0)
    (σ : ∀ p, ((ShortComplex.mk f g w).map (HomologicalComplex.eval _ _ p)).Splitting)
    (z : Sections I L n φ U) (hz : (HomComplex.Cochain.ofHom f).comp z (zero_add n) = 0) :
    ∃ y : Sections I J n φ U, (HomComplex.Cochain.ofHom g).comp y (zero_add n) = z := by
  refine ⟨HomComplex.Cochain.mk fun p q hpq => (σ p).s ≫ z.v p q hpq, ?_⟩
  refine HomComplex.Cochain.ext _ _ fun p q hpq => ?_
  have h₀ : f.f p ≫ z.v p q hpq = 0 := by
    have h := congrArg (fun c => HomComplex.Cochain.v c p q hpq) hz
    simpa using h
  let r : L.X p ⟶ K.X p := (σ p).r
  let s : J.X p ⟶ L.X p := (σ p).s
  have hid : r ≫ f.f p + g.f p ≫ s = 𝟙 (L.X p) := (σ p).id
  rw [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.mk_v]
  calc g.f p ≫ s ≫ z.v p q hpq
      = (r ≫ f.f p + g.f p ≫ s) ≫ z.v p q hpq := by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc, h₀, comp_zero, zero_add]
    _ = z.v p q hpq := by rw [hid, Category.id_comp]

theorem injective_cochains (f : K ⟶ L) (g : L ⟶ J) (w : f ≫ g = 0)
    (σ : ∀ p, ((ShortComplex.mk f g w).map (HomologicalComplex.eval _ _ p)).Splitting)
    (y y' : Sections I J n φ U) (h : (HomComplex.Cochain.ofHom g).comp y (zero_add n) =
      (HomComplex.Cochain.ofHom g).comp y' (zero_add n)) : y = y' := by
  refine HomComplex.Cochain.ext _ _ fun p q hpq => ?_
  have h₀ := congrArg (fun c => HomComplex.Cochain.v c p q hpq) h
  simp only [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v] at h₀
  let s : J.X p ⟶ L.X p := (σ p).s
  have hsg : s ≫ g.f p = 𝟙 (J.X p) := (σ p).s_g
  rw [← Category.id_comp (y.v p q hpq), ← hsg, Category.assoc, h₀, ← Category.assoc, hsg,
    Category.id_comp]

theorem surjective_cochains (f : K ⟶ L) (g : L ⟶ J) (w : f ≫ g = 0)
    (σ : ∀ p, ((ShortComplex.mk f g w).map (HomologicalComplex.eval _ _ p)).Splitting)
    (x : Sections I K n φ U) :
    ∃ z : Sections I L n φ U, (HomComplex.Cochain.ofHom f).comp z (zero_add n) = x := by
  refine ⟨HomComplex.Cochain.mk fun p q hpq => (σ p).r ≫ x.v p q hpq, ?_⟩
  refine HomComplex.Cochain.ext _ _ fun p q hpq => ?_
  let r : L.X p ⟶ K.X p := (σ p).r
  have hfr : f.f p ≫ r = 𝟙 (K.X p) := (σ p).f_r
  rw [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v, HomComplex.Cochain.mk_v]
  exact (Category.assoc _ r _).symm.trans
    ((congrArg (· ≫ x.v p q hpq) hfr).trans (Category.id_comp _))

end Sections

/-- A degreewise split short exact sequence of sources gives a short exact sequence, reversed. -/
theorem shortExact_map_op (S₀ : ShortComplex (CochainComplex (SheafOfModules.{u} R) ℤ))
    (σ : ∀ p, (S₀.map (HomologicalComplex.eval _ _ p)).Splitting) :
    (S₀.op.map (functor hcomm I)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine SheafOfModules.shortExact_of_sections _ (fun U y y' h => ?_) (fun U z hz => ?_)
    (fun U x p hp => ⟨U, le_rfl, hp, ?_⟩)
  · exact injective_cochains I S₀.f S₀.g S₀.zero σ y y' h
  · exact exact_cochains I S₀.f S₀.g S₀.zero σ z hz
  · obtain ⟨z, hz⟩ := surjective_cochains I S₀.f S₀.g S₀.zero σ (x : Sections I S₀.X₁ n φ U)
    refine ⟨z, hz.trans ?_⟩
    exact (ConcreteCategory.congr_hom
      ((cochainSheaf hcomm I S₀.X₁ n).val.presheaf.map_id (op U)) x).symm

end ClassicalLanglands.SheafHomComplex

end
