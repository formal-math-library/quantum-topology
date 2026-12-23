import Canon.DerivedGeometry.ModuleDescent

/-!
# Base change in two steps

For ring maps `f : R → S` and `g : S → T` the base change along `f` and then `g` is the base
change along `g ∘ f`, naturally in `T`.  So the pullbacks of one module form a descent datum.

## Main results

* `DerivedGeometry.baseChangeIso`, `DerivedGeometry.baseChangeIso_natural`.
-/

universe u

open CategoryTheory TensorProduct ChangeOfRings

namespace DerivedGeometry

variable {R S T T' : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing T']

/-- Base change in two steps and in one step. -/
noncomputable def baseChangeIso {f : R →+* S} {g : S →+* T} {c : R →+* T} (h : c = g.comp f)
    (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M) ≅
      (ModuleCat.extendScalars c).obj M := by
  subst h
  exact ((ModuleCat.extendScalarsComp f g).app M).symm

/-- The comparison of two base changes fixes the members `1 ⊗ m`. -/
theorem extendScalarsMap_one_tmul {f : R →+* S} {g : S →+* T} {c : R →+* T} (h : c = g.comp f)
    (M : ModuleCat.{u} R) (m : M) :
    extendScalarsMap h M ((1 : S) ⊗ₜ[R,f] m) = (1 : T) ⊗ₜ[R,c] m := by
  erw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  rw [extendScalarsMap, Equiv.apply_symm_apply]
  rfl

/-- Base change in two steps is natural in the last ring. -/
theorem baseChangeIso_natural {f : R →+* S} {g : S →+* T} {g' : S →+* T'} {c : R →+* T}
    {c' : R →+* T'} {e : T →+* T'} (h : c = g.comp f) (h' : c' = g'.comp f) (hg : g' = e.comp g)
    (hc : c' = e.comp c) (M : ModuleCat.{u} R) :
    (baseChangeIso h M).hom ≫ extendScalarsMap hc M =
      extendScalarsMap hg ((ModuleCat.extendScalars f).obj M) ≫
        (ModuleCat.restrictScalars e).map (baseChangeIso h' M).hom := by
  subst h h' hg
  refine (cancel_epi ((ModuleCat.extendScalarsComp f g).app M).hom).1 ?_
  simp only [baseChangeIso]
  ext m
  simp only [Iso.symm_hom, Iso.app_hom, Iso.app_inv, Iso.hom_inv_id_app_assoc]
  refine (extendScalarsMap_one_tmul hc M m).trans ?_
  have h₁ := ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m
  have h₂ := extendScalarsMap_one_tmul (f := g) (g := e) (rfl : e.comp g = e.comp g)
    ((ModuleCat.extendScalars f).obj M) ((1 : S) ⊗ₜ[R,f] m)
  have h₃ : (ModuleCat.extendScalarsComp f (e.comp g)).inv.app M
      ((1 : T') ⊗ₜ[S,e.comp g] ((1 : S) ⊗ₜ[R,f] m)) = (1 : T') ⊗ₜ[R,(e.comp g).comp f] m :=
    (congrArg _ (ModuleCat.extendScalarsComp_hom_app_one_tmul f (e.comp g) M m).symm).trans
      (ConcreteCategory.congr_hom ((ModuleCat.extendScalarsComp f (e.comp g)).hom_inv_id_app M) _)
  exact h₃.symm.trans (congrArg _ (h₂.symm.trans (congrArg _ h₁.symm)))

end DerivedGeometry
