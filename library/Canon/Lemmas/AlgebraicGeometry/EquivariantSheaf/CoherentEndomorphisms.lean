/-
Endomorphisms of coherent sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherenceCriterion
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Surjective endomorphisms of coherent sheaves

A coherent sheaf has finite modules of sections, and a surjective endomorphism of a finite module
over a commutative ring is bijective; so an epimorphism of a coherent sheaf to itself is an
isomorphism.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.isIso_of_epi`
* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.isIso_of_section`
-/

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {M : X.Modules}

/-- **An epimorphism of a coherent sheaf to itself is an isomorphism.** -/
theorem IsCoherent.isIso_of_epi (hM : IsCoherent M) (f : M ⟶ M) [Epi f] : IsIso f := by
  have : Mono f := by
    refine Preadditive.mono_of_kernel_zero (IsZero.eq_of_src ?_ _ _)
    refine isZero_of_totFunctor fun U => ?_
    have : Module.Finite (X.ring U) ((totFunctor U).obj M) := hM.finite_tot U
    have := exact_map_totFunctor U (ShortComplex.mk (kernel.ι f) f (kernel.condition f))
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f))
    have hf : Function.Surjective ((totFunctor U).map f).hom :=
      (ModuleCat.epi_iff_surjective ((totFunctor U).map f)).1 inferInstance
    have hi := OrzechProperty.injective_of_surjective_endomorphism _ hf
    have := (ModuleCat.mono_iff_injective ((totFunctor U).map f)).2 hi
    exact (IsZero.iff_id_eq_zero _).2 <| by
      rw [← cancel_mono ((totFunctor U).map (kernel.ι f)),
        ← cancel_mono ((totFunctor U).map f), zero_comp, zero_comp, Category.assoc,
        ← Functor.map_comp, kernel.condition, Functor.map_zero, comp_zero]
  exact isIso_of_mono_of_epi f

/-- An endomorphism of a coherent sheaf with a section is an isomorphism. -/
theorem IsCoherent.isIso_of_section (hM : IsCoherent M) {f g : M ⟶ M} (h : g ≫ f = 𝟙 M) :
    IsIso f :=
  have : Epi f := (SplitEpi.mk g h).epi
  hM.isIso_of_epi f

end AlgebraicGeometry.GradedRingDiagram
