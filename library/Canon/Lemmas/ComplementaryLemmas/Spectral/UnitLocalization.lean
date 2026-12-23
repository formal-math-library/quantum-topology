import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Localizations of modules that change nothing

## Main results

* `ComplementaryLemmas.UnitLocalization.bijective`: the localization of a module at units is bijective.
* `ComplementaryLemmas.UnitLocalization.isLocalizedModule_of_subsingleton`: modules with one element are
  localizations of each other.
-/

namespace ComplementaryLemmas.UnitLocalization

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {S : Submonoid R}

/-- The localization of a module at units is bijective. -/
theorem bijective {g : M →ₗ[R] M'} (h : IsLocalizedModule S g) (hS : S ≤ IsUnit.submonoid R) :
    Function.Bijective g := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := h.exists_of_eq hxy
    exact (hS c.2).smul_left_cancel.1 hc
  · obtain ⟨⟨x, s⟩, hs⟩ := h.surj y
    obtain ⟨u, hu⟩ := hS s.2
    refine ⟨(↑u⁻¹ : R) • x, ?_⟩
    rw [map_smul, ← hs, Submonoid.smul_def, ← hu, smul_smul, Units.inv_mul, one_smul]

/-- Modules with one element are localizations of each other. -/
theorem isLocalizedModule_of_subsingleton [Subsingleton M] [Subsingleton M'] (g : M →ₗ[R] M') :
    IsLocalizedModule S g where
  map_units _ := isUnit_of_subsingleton _
  surj _ := ⟨(0, 1), Subsingleton.elim _ _⟩
  exists_of_eq _ := ⟨1, Subsingleton.elim _ _⟩

end ComplementaryLemmas.UnitLocalization
