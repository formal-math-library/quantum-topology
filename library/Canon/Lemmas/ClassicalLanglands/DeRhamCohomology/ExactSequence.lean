import Canon.ClassicalLanglands.DeRhamCohomology
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# The long exact sequence of de Rham cohomology

A short exact sequence of sheaves of left D-modules gives a long exact sequence of de Rham
cohomology, starting with the horizontal sections.

## Main results

* `ClassicalLanglands.injective_deRhamCohomology_zero_map`: the start of the sequence.
* `ClassicalLanglands.exists_deRhamCohomology_connecting`: the connecting maps.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] hasExt_differentialOperatorSheaf

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)

include hS

/-- De Rham cohomology in degree zero preserves the injectivity of the first map. -/
theorem injective_deRhamCohomology_zero_map :
    Function.Injective ((deRhamCohomology X 0).map S.f) :=
  have := hS.mono_f
  Ext.postcomp_mk₀_injective_of_mono (structureModule X) S.f

/-- **The long exact sequence of de Rham cohomology.** -/
theorem exists_deRhamCohomology_connecting (m : ℕ) :
    ∃ δ : (deRhamCohomology X m).obj S.X₃ ⟶ (deRhamCohomology X (m + 1)).obj S.X₁,
      Function.Exact ((deRhamCohomology X m).map S.f) ((deRhamCohomology X m).map S.g) ∧
      Function.Exact ((deRhamCohomology X m).map S.g) δ ∧
      Function.Exact δ ((deRhamCohomology X (m + 1)).map S.f) :=
  ⟨ModuleCat.ofHom (hS.extClass.postcompOfLinear k (structureModule X) rfl),
    (ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₂' (structureModule X) hS m),
    (ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₃' (structureModule X) hS m (m + 1) rfl),
    (ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₁' (structureModule X) hS m (m + 1) rfl)⟩

end ClassicalLanglands

end
