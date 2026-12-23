/-
The index of a framed operator.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.RCLike.Lemmas

/-!
# The index of a framed operator

A framing of an operator adds unknowns and equations that make it invertible, so the index of the
operator is the number of equations less that of unknowns.

## Main results

* `FloerAnalysis.Orientation.index_bordered`: the index of a bordered extension.
* `FloerAnalysis.Orientation.Realisation.index_eq_of_isFraming`: the index from a framing.
-/

open SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The index of a bordered extension: each unknown adds one, each equation takes one away. -/
theorem index_bordered {L : W →L[ℝ] E} (hL : L.IsFredholm) {m n : ℕ} (e : Fin m → E)
    (ℓ : Fin n → W →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    (bordered L e ℓ M).toLinearMap.index = L.toLinearMap.index + m - n := by
  set B := bordered L e ℓ M
  have hB : B.IsFredholm := isFredholm_bordered hL e ℓ M
  have : FiniteDimensional ℝ (LinearMap.ker B.toLinearMap) := hB.finite_ker
  have : FiniteDimensional ℝ ((E × (Fin n → ℝ)) ⧸ LinearMap.range B.toLinearMap) :=
    hB.finite_coker
  set i := LinearMap.inl ℝ W (Fin m → ℝ)
  set π := LinearMap.fst ℝ E (Fin n → ℝ)
  have hi : Function.Injective i := LinearMap.inl_injective
  have hπ : Function.Surjective π := Prod.fst_surjective
  have : FiniteDimensional ℝ (LinearMap.ker i) := by
    rw [LinearMap.ker_eq_bot.2 hi]
    infer_instance
  have ei : ((W × (Fin m → ℝ)) ⧸ LinearMap.range i) ≃ₗ[ℝ] (Fin m → ℝ) :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl ℝ W (Fin m → ℝ))).trans
      ((LinearMap.snd ℝ W (Fin m → ℝ)).quotKerEquivOfSurjective Prod.snd_surjective)
  have := Module.Finite.equiv ei.symm
  have eπ : LinearMap.ker π ≃ₗ[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofEq _ _ (LinearMap.ker_fst ℝ E (Fin n → ℝ))).trans
      (LinearEquiv.ofInjective _ LinearMap.inr_injective).symm
  have := Module.Finite.equiv eπ.symm
  have : FiniteDimensional ℝ (E ⧸ LinearMap.range π) := by
    rw [LinearMap.range_eq_top.2 hπ]
    infer_instance
  have hcomp : L.toLinearMap = π ∘ₗ (B.toLinearMap ∘ₗ i) :=
    LinearMap.ext fun w => by simp [B, i, π, bordered_apply]
  have : FiniteDimensional ℝ (LinearMap.ker (B.toLinearMap ∘ₗ i)) := by
    rw [LinearMap.ker_comp]
    infer_instance
  have : FiniteDimensional ℝ ((E × (Fin n → ℝ)) ⧸ LinearMap.range (B.toLinearMap ∘ₗ i)) := by
    rw [LinearMap.range_comp]
    infer_instance
  rw [hcomp, LinearMap.index_comp, LinearMap.index_comp, LinearMap.index_of_injective hi,
    LinearMap.index_of_surjective hπ, ei.finrank_eq, eπ.finrank_eq]
  simp
  ring

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E)

/-- The index of a realised Fredholm map is the number of equations less that of unknowns of a
framing. -/
theorem Realisation.index_eq_of_isFraming {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L)
    (hL : IsFredholm L) {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) :
    L.toLinearMap.index = (f.n : ℤ) - f.m := by
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hf.2.1
  have hbij := (R.isFraming_iff hR hL f hf.1 hf.2.1 ℓ hℓ).1 hf
  have h := index_bordered hL (fun j => R.tgt ⟨f.ψ j, hf.1 j⟩) ℓ f.M
  rw [show (bordered L (fun j => R.tgt ⟨f.ψ j, hf.1 j⟩) ℓ f.M).toLinearMap.index = 0 from
    LinearEquiv.index_eq_zero (e := LinearEquiv.ofBijective _ hbij)] at h
  linarith

end FloerAnalysis.Orientation
