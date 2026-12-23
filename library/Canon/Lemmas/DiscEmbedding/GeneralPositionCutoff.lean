/-
General position of surfaces under perturbations by finitely many given functions.
-/
import Canon.Lemmas.DiscEmbedding.GeneralPosition
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Perturbations by given functions

A map is perturbed by adding the combination of given vectors whose coefficients are given
functions; the perturbed map is as smooth as the data.  Images of spaces of smaller dimension are
null sets.

## Main definitions

* `DiscEmbedding.featurePerturb`: the perturbed map.
-/

open Set Filter MeasureTheory Function Module
open scoped ContDiff Topology

namespace DiscEmbedding

variable {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup T]
  [NormedSpace ℝ T] [MeasurableSpace T] [BorelSpace T]

/-- The image of an open set under a differentiable map from a space of smaller dimension is
null. -/
theorem measure_image_eq_zero_of_finrank_lt [FiniteDimensional ℝ P] [FiniteDimensional ℝ T]
    (μ : Measure T) [μ.IsAddHaarMeasure] {g : P → T} {S : Set P} (hS : IsOpen S)
    (hg : DifferentiableOn ℝ g S) (h : finrank ℝ P < finrank ℝ T) : μ (g '' S) = 0 := by
  obtain ⟨j, hj⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := P) (M' := T)).1 h.le
  obtain ⟨L, hL⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  set L' : T →L[ℝ] P := LinearMap.toContinuousLinearMap L
  have hsub : g '' S ⊆ (g ∘ L') '' (L' ⁻¹' S) := by
    rintro _ ⟨p, hp, rfl⟩
    have e : L' (j p) = p := congrArg (fun φ => φ p) hL
    exact ⟨j p, by simpa [e] using hp, by simp [e]⟩
  obtain ⟨t, ht, ht0⟩ := L.ker.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt h)
  rw [LinearMap.mem_ker] at ht
  refine measure_mono_null hsub (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun x => (fderiv ℝ g (L' x)).comp L') (fun x hx =>
      (((hg.differentiableAt (hS.mem_nhds hx)).hasFDerivAt).comp x
        L'.hasFDerivAt).hasFDerivWithinAt) fun x _ => ?_)
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 ?_
  rw [Submodule.ne_bot_iff]
  refine ⟨t, ?_, ht0⟩
  rw [LinearMap.mem_ker]
  show fderiv ℝ g (L' x) (L' t) = 0
  rw [show L' t = 0 from ht, map_zero]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {N : ℕ}

/-- The perturbation of `f` by the functions `k` with coefficients `A`. -/
def featurePerturb (f : V → W) (k : V → Fin N → ℝ) (A : Fin N → W) (x : V) : W :=
  f x + ∑ j, k x j • A j

/-- A perturbation is as smooth as the map and the functions. -/
theorem contDiff_featurePerturb {n : WithTop ℕ∞} {f : V → W} {k : V → Fin N → ℝ}
    (hf : ContDiff ℝ n f) (hk : ContDiff ℝ n k) (A : Fin N → W) :
    ContDiff ℝ n (featurePerturb f k A) :=
  hf.add (ContDiff.sum fun j _ => (contDiff_pi.1 hk j).smul contDiff_const)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

end DiscEmbedding
