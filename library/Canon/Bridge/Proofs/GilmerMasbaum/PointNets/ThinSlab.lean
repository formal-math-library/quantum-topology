/-
A map of space immersed and injective on a compact set is so near it.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# Thin neighbourhoods of compact sets

A smooth map of a finite-dimensional space which on a compact set is injective with positive
Jacobian is so on an open set around it.

## Main results

* `Canon.exists_isOpen_injOn_det_pos`
-/

open Set Filter
open scoped Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map which is injective with positive Jacobian on a compact set is so near it. -/
theorem exists_isOpen_injOn_det_pos {P : E → E} (hP : ContDiff ℝ ∞ P) {K : Set E}
    (hK : IsCompact K) (hi : InjOn P K)
    (hd : ∀ q ∈ K, 0 < LinearMap.det (fderiv ℝ P q).toLinearMap) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ InjOn P V ∧
      ∀ q ∈ V, 0 < LinearMap.det (fderiv ℝ P q).toLinearMap := by
  have hloc : ∀ q ∈ K, ∃ u ∈ 𝓝 q, InjOn P u := fun q hq => by
    let L := (LinearMap.equivOfDetNeZero _ (hd q hq).ne').toContinuousLinearEquiv
    have hL : HasStrictFDerivAt P (L : E →L[ℝ] E) q :=
      (hP.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv (by ext v; rfl)
    refine ⟨(hL.toOpenPartialHomeomorph P).source,
      (hL.toOpenPartialHomeomorph P).open_source.mem_nhds hL.mem_toOpenPartialHomeomorph_source,
      ?_⟩
    simpa using (hL.toOpenPartialHomeomorph P).injOn
  obtain ⟨V, hV, hKV, hVi⟩ :=
    hi.exists_isOpen_superset hK (fun q _ => hP.continuous.continuousAt) hloc
  have ho : IsOpen {q | 0 < LinearMap.det (fderiv ℝ P q).toLinearMap} :=
    isOpen_lt continuous_const
      (ContinuousLinearMap.continuous_det.comp (hP.continuous_fderiv (by simp)))
  exact ⟨V ∩ {q | 0 < LinearMap.det (fderiv ℝ P q).toLinearMap}, hV.inter ho,
    fun q hq => ⟨hKV hq, hd q hq⟩, hVi.mono inter_subset_left, fun q hq => hq.2⟩

end Canon
