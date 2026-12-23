import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Maps of short complexes of module-valued functors that are isomorphisms on homology

A map of short complexes of functors to modules is an isomorphism on homology as soon as, at every
object, every cycle of the target is the image of a cycle up to a boundary and a cycle with a
boundary as image is a boundary.

## Main results

* `DerivedGeometry.RanContractible.quasiIso_of_elements`
* `DerivedGeometry.RanContractible.quasiIso_of_pointwise`
-/

universe u v w

open CategoryTheory Limits

noncomputable section

namespace DerivedGeometry.RanContractible

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

variable {k : Type v} [Ring k]

section Modules

variable {S₁ S₂ : ShortComplex (ModuleCat.{u} k)} (φ : S₁ ⟶ S₂)

/-- A map of short complexes of modules, on the kernels. -/
def kernelMap : LinearMap.ker S₁.g.hom →ₗ[k] LinearMap.ker S₂.g.hom :=
  (φ.τ₂.hom.comp (LinearMap.ker S₁.g.hom).subtype).codRestrict _ fun x => by
    have h := congrArg (fun f => f.hom x.1) φ.comm₂₃
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [LinearMap.mem_ker]
    show S₂.g.hom (φ.τ₂.hom x.1) = 0
    rw [h, LinearMap.mem_ker.1 x.2, map_zero]

/-- Isomorphisms on homology, from the conditions on elements. -/
theorem quasiIso_of_elements
    (hsurj : ∀ y : S₂.X₂, S₂.g y = 0 → ∃ x : S₁.X₂, S₁.g x = 0 ∧ ∃ b, φ.τ₂ x - y = S₂.f b)
    (hinj : ∀ x : S₁.X₂, S₁.g x = 0 → ∀ b, φ.τ₂ x = S₂.f b → ∃ a, x = S₁.f a) :
    ShortComplex.QuasiIso φ := by
  have hr : LinearMap.range S₁.moduleCatToCycles ≤
      (LinearMap.range S₂.moduleCatToCycles).comap (kernelMap φ) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨φ.τ₁ a, Subtype.ext (congrArg (fun f => f.hom a) φ.comm₁₂)⟩
  let γ : ShortComplex.LeftHomologyMapData φ S₁.moduleCatLeftHomologyData
      S₂.moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom (kernelMap φ)
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ (kernelMap φ) hr)
      commi := rfl
      commf' := ModuleCat.hom_ext (LinearMap.ext fun a => by
        apply Subtype.ext
        have h := congrArg (fun f => f.hom a) φ.comm₁₂
        exact h.symm)
      commπ := rfl }
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, fun c => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    obtain ⟨a, ha⟩ := hinj x.1 x.2 b (congrArg Subtype.val hb).symm
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, Subtype.ext ha.symm⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨x, hx, b, hb⟩ := hsurj y.1 y.2
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, (Submodule.Quotient.eq _).2 ⟨b, Subtype.ext hb.symm⟩⟩

end Modules

variable {J : Type w} [Category J] {S₁ S₂ : ShortComplex (J ⥤ ModuleCat.{u} k)} (φ : S₁ ⟶ S₂)

/-- Isomorphisms on homology of short complexes of functors, from the conditions on elements at
every object. -/
theorem quasiIso_of_pointwise
    (hsurj : ∀ (j : J) (y : S₂.X₂.obj j), S₂.g.app j y = 0 →
      ∃ x : S₁.X₂.obj j, S₁.g.app j x = 0 ∧ ∃ b, φ.τ₂.app j x - y = S₂.f.app j b)
    (hinj : ∀ (j : J) (x : S₁.X₂.obj j), S₁.g.app j x = 0 →
      ∀ b, φ.τ₂.app j x = S₂.f.app j b → ∃ a, x = S₁.f.app j a) :
    ShortComplex.QuasiIso φ := by
  have h : ∀ j, IsIso ((ShortComplex.homologyMap φ).app j) := fun j => by
    let ev := (evaluation J (ModuleCat.{u} k)).obj j
    have : ShortComplex.QuasiIso (ev.mapShortComplex.map φ) :=
      quasiIso_of_elements (S₁ := ev.mapShortComplex.obj S₁) (S₂ := ev.mapShortComplex.obj S₂)
        (ev.mapShortComplex.map φ) (hsurj j) (hinj j)
    have e := ShortComplex.mapHomologyIso_hom_naturality φ ev
    have : IsIso (@ShortComplex.homologyMap _ _ _ (S₁.map ev) (S₂.map ev)
        (ev.mapShortComplex.map φ) _ _) := this.isIso'
    have : IsIso ((S₁.mapHomologyIso ev).hom ≫ ev.map (ShortComplex.homologyMap φ)) := by
      rw [← e]
      exact IsIso.comp_isIso' this (Iso.isIso_hom _)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (S₁.mapHomologyIso ev).hom
      (ev.map (ShortComplex.homologyMap φ)) (Iso.isIso_hom _) this
  exact ⟨NatIso.isIso_of_isIso_app _⟩

end DerivedGeometry.RanContractible

end
