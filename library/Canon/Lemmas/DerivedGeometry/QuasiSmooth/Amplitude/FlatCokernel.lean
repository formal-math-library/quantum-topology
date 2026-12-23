import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# A cokernel with vanishing first torsion is flat

If `C₃ → C₂ → P` stays exact at `C₂` after tensoring with every module and `P` is flat, the
cokernel of `C₂ → P` is flat; when it is finitely presented it is projective.
-/

universe u

open TensorProduct

namespace LinearMap

variable {R : Type u} [CommRing R] {C₃ C₂ P : Type u} [AddCommGroup C₃] [AddCommGroup C₂]
  [AddCommGroup P] [Module R C₃] [Module R C₂] [Module R P] (g : C₃ →ₗ[R] C₂) (f : C₂ →ₗ[R] P)

/-- If the sequence stays exact after every tensor product and the target is flat, the cokernel
is flat. -/
theorem flat_quotient_range_of_lTensor_exact [Module.Flat R P]
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Function.Exact (g.lTensor N) (f.lTensor N)) :
    Module.Flat R (P ⧸ range f) := by
  refine Module.Flat.iff_rTensor_preserves_injective_linearMap.2 fun N N' _ _ _ _ ι hι => ?_
  let q : P →ₗ[R] P ⧸ range f := Submodule.mkQ _
  let π : N' →ₗ[R] N' ⧸ range ι := Submodule.mkQ _
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  obtain ⟨n, rfl⟩ := lTensor_surjective N (g := q) (Submodule.mkQ_surjective _) m
  have hfq : Function.Exact f q := LinearMap.exact_map_mkQ_range f
  obtain ⟨c', hc'⟩ := (lTensor_exact N' hfq (Submodule.mkQ_surjective _) (ι.rTensor P n)).1 (by
    rwa [← comp_apply, lTensor_comp_rTensor, ← rTensor_comp_lTensor, comp_apply])
  have hπι : Function.Exact ι π := LinearMap.exact_map_mkQ_range ι
  obtain ⟨e'', he''⟩ := (h (N' ⧸ range ι) (π.rTensor C₂ c')).1 (by
    rw [← comp_apply, lTensor_comp_rTensor, ← rTensor_comp_lTensor, comp_apply, hc', ← comp_apply,
      ← rTensor_comp, hπι.linearMap_comp_eq_zero, rTensor_zero, zero_apply])
  obtain ⟨e', rfl⟩ := rTensor_surjective C₃ (g := π) (Submodule.mkQ_surjective _) e''
  obtain ⟨c, hc⟩ := (rTensor_exact C₂ hπι (Submodule.mkQ_surjective _)
    (c' - g.lTensor N' e')).1 (by
      rw [map_sub, ← comp_apply (π.rTensor C₂), rTensor_comp_lTensor, ← lTensor_comp_rTensor,
        comp_apply, he'', sub_self])
  have hn : n = f.lTensor N c := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := P) ι hι ?_
    rw [← hc', ← comp_apply (ι.rTensor P), rTensor_comp_lTensor, ← lTensor_comp_rTensor,
      comp_apply, hc, map_sub, (h N').apply_apply_eq_zero, sub_zero]
  rw [hn, ← comp_apply, ← lTensor_comp, hfq.linearMap_comp_eq_zero, lTensor_zero, zero_apply]

/-- Under the same hypotheses a finitely presented cokernel is projective. -/
theorem projective_quotient_range_of_lTensor_exact [Module.Flat R P]
    [Module.FinitePresentation R (P ⧸ range f)]
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Function.Exact (g.lTensor N) (f.lTensor N)) :
    Module.Projective R (P ⧸ range f) :=
  haveI := flat_quotient_range_of_lTensor_exact g f h
  Module.Flat.projective_of_finitePresentation

end LinearMap
