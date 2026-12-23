/-
Derivatives of maps from and to the cotangent bundle of a normed space.
-/
import Canon.Lemmas.MicrolocalSheaf.CotangentModelSpace
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Derivatives on the cotangent bundle of a normed space

The cotangent bundle of a normed space `E` is the product `E × E*`. The derivatives of curves in it
and of functions on it are those of their expressions in the product.
-/

open Set Manifold
open MicrolocalSheaf (ofPair toPair chartAt_cotangentModel_apply chartAt_cotangentModel_symm_apply
  continuous_ofPair continuous_toPair)
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function on an interval with derivative zero is constant. -/
theorem eq_of_hasDerivWithinAt_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    {t : ℝ} (h : ∀ s ∈ uIcc 0 t, HasDerivWithinAt f 0 (uIcc 0 t) s) {s : ℝ} (hs : s ∈ uIcc 0 t) :
    f s = f 0 := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h
    (fun _ _ => by simp) (convex_uIcc 0 t) left_mem_uIcc hs
  rw [zero_mul] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- The coordinates of a covector of `T*E` are smooth functions. -/
theorem contMDiff_toPair : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) ∞
    (toPair : CotangentBundle 𝓘(ℝ, E) E → E × (E →L[ℝ] ℝ)) := by
  refine fun x => contMDiffAt_iff.2 ⟨continuous_toPair.continuousAt, ?_⟩
  simp only [mfld_simps, extChartAt, chartAt_self_eq, chartAt_cotangentModel_symm_apply,
    Function.comp_def]
  exact contDiff_id.contDiffAt.contDiffWithinAt

/-- The derivative of a map to `T*E` is that of its expression in `E × E*`. -/
theorem hasMFDerivWithinAt_cotangentModel_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → CotangentBundle 𝓘(ℝ, E) E} {s : Set V} {x : V} {L : V →L[ℝ] E × (E →L[ℝ] ℝ)} :
    HasMFDerivWithinAt 𝓘(ℝ, V) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) f s x L ↔
      HasFDerivWithinAt (fun y => toPair (f y)) L s x := by
  constructor
  · rintro ⟨-, h⟩
    simp only [mfld_simps, extChartAt, chartAt_self_eq, chartAt_cotangentModel_apply,
      Function.comp_def, writtenInExtChartAt] at h
    exact h
  · intro h
    refine ⟨?_, ?_⟩
    · exact continuous_ofPair.continuousAt.comp_continuousWithinAt h.continuousWithinAt
    · simp only [mfld_simps, extChartAt, chartAt_self_eq, chartAt_cotangentModel_apply,
        Function.comp_def, writtenInExtChartAt]
      exact h

/-- The derivative of a function on `T*E` is that of its expression on `E × E*`. -/
theorem mfderiv_cotangentModel {F : CotangentBundle 𝓘(ℝ, E) E → ℝ} {p : CotangentBundle 𝓘(ℝ, E) E}
    {D : E × (E →L[ℝ] ℝ) →L[ℝ] ℝ} (h : HasFDerivAt (fun z => F (ofPair z)) D (toPair p)) :
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F p = D := by
  refine HasMFDerivAt.mfderiv ⟨?_, ?_⟩
  · exact (h.continuousAt.comp continuous_toPair.continuousAt :)
  · simp only [mfld_simps, extChartAt, chartAt_self_eq, chartAt_cotangentModel_apply,
      chartAt_cotangentModel_symm_apply, Function.comp_def, writtenInExtChartAt]
    exact h.hasFDerivWithinAt

/-- A function that is differentiable on `T*E` is differentiable on `E × E*`. -/
theorem hasFDerivAt_of_mdifferentiableAt_cotangentModel {F : CotangentBundle 𝓘(ℝ, E) E → ℝ}
    {p : CotangentBundle 𝓘(ℝ, E) E}
    (h : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F p) :
    HasFDerivAt (fun z : E × (E →L[ℝ] ℝ) => F (ofPair z))
      (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F p : E × (E →L[ℝ] ℝ) →L[ℝ] ℝ)
      (toPair p) := by
  have h1 := h.hasMFDerivAt.2
  simp only [mfld_simps, extChartAt, chartAt_self_eq, chartAt_cotangentModel_apply,
    chartAt_cotangentModel_symm_apply, Function.comp_def, writtenInExtChartAt] at h1
  rw [range_eq_univ.2 (by exact fun z => ⟨z, rfl⟩ :
    Function.Surjective (Prod.map id id : E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ)))] at h1
  exact hasFDerivWithinAt_univ.1 h1

/-- A function on `T*E` that does not change along the lines of direction `e` has derivative zero
in this direction. -/
theorem mfderiv_cotangentModel_eq_zero {F : CotangentBundle 𝓘(ℝ, E) E → ℝ} {e : E}
    (hF : ∀ (x : E) (ξ : E →L[ℝ] ℝ) (s : ℝ), F (ofPair (x + s • e, ξ)) = F (ofPair (x, ξ)))
    (p : CotangentBundle 𝓘(ℝ, E) E) :
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F p ((e, 0) : E × (E →L[ℝ] ℝ)) = 0 := by
  by_cases hd : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F p
  · refine (HasFDerivAt.hasLineDerivAt (hasFDerivAt_of_mdifferentiableAt_cotangentModel hd)
      ((e, 0) : E × (E →L[ℝ] ℝ))).unique ?_
    refine (hasDerivAt_const (0 : ℝ) (F p)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    have h1 : toPair p + s • ((e, 0) : E × (E →L[ℝ] ℝ)) = (p.proj + s • e, p.2) := by
      refine Prod.ext rfl ?_
      change (toPair p).2 + s • (0 : E →L[ℝ] ℝ) = (toPair p).2
      rw [smul_zero, add_zero]
    change F (ofPair (toPair p + s • ((e, 0) : E × (E →L[ℝ] ℝ)))) = F p
    rw [h1]
    exact hF p.proj p.2 s
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    rfl

end ComplementaryLemmas
