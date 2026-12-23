/-
The boundaries among the cycles and Mathlib's homology.
-/
import Canon.InstantonFloer.Admissible.Complex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The boundaries among the cycles and Mathlib's homology

For an endomorphism whose square is zero, the cycles modulo the boundaries are Mathlib's homology.

* `InstantonFloer.Admissible.boundariesIn_eq_ker`: the boundaries are the cycles whose class in the
  homology is zero.
* `InstantonFloer.Admissible.nonempty_cyclesModBoundaries_iso_homology`: the quotient by them is the
  homology.
-/

open CategoryTheory

namespace InstantonFloer.Admissible

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {D : V →ₗ[ℂ] V} (h : D ∘ₗ D = 0)

/-- For an endomorphism whose square is zero, the boundaries are the cycles whose class in Mathlib's
homology is zero. -/
theorem boundariesIn_eq_ker : boundariesIn D =
    LinearMap.ker ((ShortComplex.moduleCatMk D D h).moduleCatCyclesIso.inv ≫
      (ShortComplex.moduleCatMk D D h).homologyπ).hom := by
  have hinj : Function.Injective (ShortComplex.moduleCatMk D D h).moduleCatHomologyIso.inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hinj)]
  ext c
  exact ⟨fun ⟨e, he⟩ => (Submodule.Quotient.mk_eq_zero _).2 ⟨e, Subtype.ext he⟩, fun hc =>
    have ⟨e, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    ⟨e, congrArg Subtype.val he⟩⟩

/-- For an endomorphism whose square is zero, the cycles modulo the boundaries are Mathlib's
homology. -/
theorem nonempty_cyclesModBoundaries_iso_homology :
    Nonempty (ModuleCat.of ℂ (LinearMap.ker D ⧸ boundariesIn D) ≅
      (ShortComplex.moduleCatMk D D h).homology) := by
  refine ⟨LinearEquiv.toModuleIso (Submodule.quotEquivOfEq _ _ ?_) ≪≫
    (ShortComplex.moduleCatHomologyIso (ShortComplex.moduleCatMk D D h)).symm⟩
  ext c
  exact ⟨fun ⟨e, he⟩ => ⟨e, Subtype.ext he⟩, fun ⟨e, he⟩ => ⟨e, congrArg Subtype.val he⟩⟩

end InstantonFloer.Admissible
