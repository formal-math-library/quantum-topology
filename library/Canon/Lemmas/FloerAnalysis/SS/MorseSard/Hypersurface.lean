/-
A change of one coordinate by a function with non-vanishing partial derivative.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Replacing a coordinate by a function

If `f` has non-vanishing derivative in the `i`-th coordinate direction at a point of `ℝ^d`, then
the map that replaces the `i`-th coordinate by `f` is a local diffeomorphism of the class of `f`.
-/

open Set Filter Topology Function
open scoped ContDiff

namespace FloerAnalysis.MorseSard

variable {d : ℕ}

/-- If `∂f/∂xᵢ` does not vanish at `a` and `f` is of class `C^n` there, with `n ≠ 0, ∞`, then on a
neighbourhood of `a` the map `y ↦ update y i (f y)` has a left inverse `Ψ`, which is of class
`C^n` on an open set `V` around the image of `a`. -/
theorem exists_coordinate_replacement {n : ℕ} (hn : n ≠ 0) {f : (Fin d → ℝ) → ℝ}
    {a : Fin d → ℝ} {i : Fin d} (hf : ContDiffAt ℝ n f a)
    (hi : fderiv ℝ f a (Pi.single i 1) ≠ 0) :
    ∃ (Ψ : (Fin d → ℝ) → (Fin d → ℝ)) (V : Set (Fin d → ℝ)), IsOpen V ∧
      update a i (f a) ∈ V ∧ (∀ z ∈ V, ContDiffAt ℝ n Ψ z) ∧ Ψ (update a i (f a)) = a ∧
      (∀ᶠ y in 𝓝 a, update y i (f y) ∈ V ∧ Ψ (update y i (f y)) = y) ∧
      ∀ z ∈ V, f (Ψ z) = z i := by
  have hn' : ((n : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  let e : Fin d → ℝ := Pi.single i 1
  let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun y => y + (f y - y i) • e
  have hΦ : ∀ y, Φ y = update y i (f y) := fun y => by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [Φ, e, *]
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.id ℝ _ +
    (fderiv ℝ f a - ContinuousLinearMap.proj i).smulRight e
  have hd : HasFDerivAt Φ L a :=
    (hasFDerivAt_id a).add ((((hf.differentiableAt hn').hasFDerivAt).sub
      (hasFDerivAt_apply i a)).smul_const e)
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hj : ∀ j, j ≠ i → v j = 0 := fun j hj => by
      simpa [L, e, hj] using congrFun hv j
    have hve : v = v i • e := by
      funext j
      rcases eq_or_ne j i with rfl | hne
      · simp [e]
      · simp [e, hne, hj j hne]
    have h0 : fderiv ℝ f a v = 0 := by simpa [L, e] using congrFun hv i
    rw [hve, map_smul, smul_eq_mul] at h0
    rw [hve, (mul_eq_zero.1 h0).resolve_right hi, zero_smul]
  let A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofInjectiveEndo (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      hinj).toContinuousLinearEquiv
  have hA : (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = L := ContinuousLinearMap.ext fun v => rfl
  have hΦc : ContDiffAt ℝ n Φ a :=
    contDiffAt_id.add ((hf.sub (contDiff_apply ℝ ℝ i).contDiffAt).smul contDiffAt_const)
  have hd' : HasFDerivAt Φ (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) a := hA ▸ hd
  let P := hΦc.toOpenPartialHomeomorph Φ hd' hn'
  have hP : (P : (Fin d → ℝ) → (Fin d → ℝ)) = Φ := rfl
  have ha : a ∈ P.source := hΦc.mem_toOpenPartialHomeomorph_source hd' hn'
  have hsymm : ContDiffAt ℝ n P.symm (Φ a) := hΦc.to_localInverse hd' hn'
  obtain ⟨W, hW, hWopen, haW⟩ := eventually_nhds_iff.1 (hsymm.eventually (by simp))
  refine ⟨P.symm, W ∩ P.target, hWopen.inter P.open_target, ?_, fun z hz => hW z hz.1, ?_, ?_, ?_⟩
  · rw [← hΦ]
    exact ⟨haW, P.map_source ha⟩
  · rw [← hΦ]
    exact P.left_inv ha
  · have hc : ∀ᶠ y in 𝓝 a, Φ y ∈ W := hΦc.continuousAt (hWopen.mem_nhds haW)
    filter_upwards [hc, P.open_source.mem_nhds ha] with y hy hy'
    rw [← hΦ]
    exact ⟨⟨hy, P.map_source hy'⟩, P.left_inv hy'⟩
  · intro z hz
    have h1 : Φ (P.symm z) = z := P.right_inv hz.2
    calc f (P.symm z) = update (P.symm z) i (f (P.symm z)) i := by simp
      _ = z i := by rw [← hΦ, h1]

end FloerAnalysis.MorseSard
