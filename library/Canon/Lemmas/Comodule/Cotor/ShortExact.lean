/-
Exact sequences of comodules and cobar complexes.
-/
import Canon.Lemmas.Comodule.Cotor.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exact sequences of cobar complexes

A short exact sequence of right comodules gives a short exact sequence of cobar complexes, if the
coalgebra and the left comodule are flat.

## Main definition

* `RightComodule.cobarMapLeft`: the map of cobar complexes given by one of the right comodules.

## Main result

* `RightComodule.shortExact_cobarMapLeft`
-/

open CategoryTheory Coalgebra TensorProduct

universe u

noncomputable section

variable {R C M N M' M'' : Type u} [CommRing R] [AddCommGroup C] [Module R C]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- The factors of the cobar complex are flat. -/
private theorem flat_cobarTensor [Module.Flat R C] [Module.Flat R N] :
    ∀ n, Module.Flat R (cobarTensor R C N n)
  | 0 => ‹Module.Flat R N›
  | n + 1 =>
    have := flat_cobarTensor n
    inferInstanceAs (Module.Flat R (C ⊗[R] cobarTensor R C N n))

private theorem cobarTensorMap_id : ∀ n,
    cobarTensorMap (.id : C →ₗ[R] C) (.id : N →ₗ[R] N) n = .id
  | 0 => rfl
  | n + 1 => (congrArg (TensorProduct.map .id) (cobarTensorMap_id n)).trans TensorProduct.map_id

variable [Coalgebra R C]

namespace RightComodule

/-- The map of cobar complexes given by an equivariant map of the first comodule. -/
def cobarMapLeft {P : RightComodule R C M} {P' : RightComodule R C M'} {f : M →ₗ[R] M'}
    (hf : P.IsEquivariant P' f) (Q : LeftComodule R C N) :
    P.cobarComplex Q ⟶ P'.cobarComplex Q :=
  cobarMap hf (g := .id) (by simp)

private theorem cobarMapLeft_f {P : RightComodule R C M} {P' : RightComodule R C M'}
    {f : M →ₗ[R] M'} (hf : P.IsEquivariant P' f) (Q : LeftComodule R C N) (n : ℕ) :
    ((cobarMapLeft hf Q).f n).hom = f.rTensor (cobarTensor R C N n) :=
  congrArg (TensorProduct.map f) (cobarTensorMap_id n)

/-- **Exact sequences of comodules** give exact sequences of cobar complexes. -/
theorem shortExact_cobarMapLeft [Module.Flat R C] [Module.Flat R N] {P' : RightComodule R C M'}
    {P : RightComodule R C M} {P'' : RightComodule R C M''} {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}
    (hf : P'.IsEquivariant P f) (hg : P.IsEquivariant P'' g) (hfi : Function.Injective f)
    (hfg : Function.Exact f g) (hgs : Function.Surjective g) (Q : LeftComodule R C N) :
    ∃ w, (ShortComplex.mk (cobarMapLeft hf Q) (cobarMapLeft hg Q) w).ShortExact := by
  have h (n : ℕ) : Function.Exact ((cobarMapLeft hf Q).f n).hom ((cobarMapLeft hg Q).f n).hom := by
    have := rTensor_exact (cobarTensor R C N n) hfg hgs
    rwa [← cobarMapLeft_f hf Q, ← cobarMapLeft_f hg Q] at this
  refine ⟨HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (h n).linearMap_comp_eq_zero,
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
      .mk' ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (h n))
        ((ModuleCat.mono_iff_injective _).2 ?_) ((ModuleCat.epi_iff_surjective _).2 ?_)⟩
  · have := flat_cobarTensor (R := R) (C := C) (N := N) n
    have := Module.Flat.rTensor_preserves_injective_linearMap (M := cobarTensor R C N n) f hfi
    rwa [← cobarMapLeft_f hf Q] at this
  · have := LinearMap.rTensor_surjective (cobarTensor R C N n) hgs
    rwa [← cobarMapLeft_f hg Q] at this

end RightComodule
