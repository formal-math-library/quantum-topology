/-
The metric and the geodesics of a Euclidean space.
-/
import Canon.Geometry.Manifold.AlmostComplex.Conical
import Canon.Lemmas.ComplementaryLemmas.Cotangent.HamiltonEquations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The flat metric

The Hamiltonian flow of a function of the length of covectors on a Euclidean space: the base point
moves along a straight line.
-/

open Set Manifold Filter
open MicrolocalSheaf (ofPair toPair)
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The scalar product of `E`, as an isomorphism from vectors to covectors at every point. -/
def flatMetric (x : E) : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) where
  toFun v := InnerProductSpace.toDual ℝ E v
  invFun ξ := (InnerProductSpace.toDual ℝ E).symm ξ
  map_add' v w := map_add (InnerProductSpace.toDual ℝ E) v w
  map_smul' c v := (InnerProductSpace.toDual ℝ E).map_smulₛₗ c v
  left_inv v := (InnerProductSpace.toDual ℝ E).symm_apply_apply v
  right_inv ξ := (InnerProductSpace.toDual ℝ E).apply_symm_apply ξ

theorem covectorNorm_flatMetric (x : E) (ξ : E →L[ℝ] ℝ) :
    CotangentSpace.covectorNorm (flatMetric x) ξ = ‖ξ‖ := by
  change √(ξ ((InnerProductSpace.toDual ℝ E).symm ξ)) = ‖ξ‖
  rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), LinearIsometryEquiv.norm_map]

/-- The vector of a covector, as a continuous linear map. -/
def dualVector : (E →L[ℝ] ℝ) →L[ℝ] E where
  toFun := (InnerProductSpace.toDual ℝ E).symm
  map_add' := map_add _
  map_smul' := (InnerProductSpace.toDual ℝ E).symm.map_smulₛₗ
  cont := (InnerProductSpace.toDual ℝ E).symm.continuous

theorem norm_dualVector (ξ : E →L[ℝ] ℝ) : ‖dualVector ξ‖ = ‖ξ‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map ξ

/-- The norm of covectors is smooth away from `0`. -/
theorem contDiffAt_norm_dual {ξ : E →L[ℝ] ℝ} (h : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (fun η : E →L[ℝ] ℝ => ‖η‖) ξ := by
  have h1 : dualVector ξ ≠ 0 := by rwa [← norm_ne_zero_iff, norm_dualVector, norm_ne_zero_iff]
  refine ((contDiffAt_norm ℝ h1).comp ξ dualVector.contDiff.contDiffAt).congr_of_eventuallyEq ?_
  exact .of_forall fun η => (norm_dualVector η).symm

/-- The derivative of the norm of covectors. -/
theorem hasFDerivAt_norm_dual {ξ : E →L[ℝ] ℝ} (h : ξ ≠ 0) :
    HasFDerivAt (fun η : E →L[ℝ] ℝ => ‖η‖)
      (ContinuousLinearMap.apply ℝ ℝ (‖ξ‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm ξ)) ξ := by
  have h1 := (dualVector.hasFDerivAt (x := ξ)).norm_sq.sqrt (by simpa [norm_dualVector] using h)
  simp only [norm_dualVector, Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun η => ?_)
  have h2 : ⟪dualVector ξ, dualVector η⟫ = η (dualVector ξ) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  change 1 / (2 * ‖ξ‖) * (2 • ⟪dualVector ξ, dualVector η⟫) = η (‖ξ‖⁻¹ • dualVector ξ)
  rw [h2, map_smul, smul_eq_mul, nsmul_eq_mul]
  have h3 : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 h
  field_simp
  simp

/-- The derivative of an even function at `0` is `0`. -/
theorem eq_zero_of_hasDerivAt_even {f : ℝ → ℝ} {c : ℝ} (hf : ∀ s, f (-s) = f s)
    (h : HasDerivAt f c 0) : c = 0 := by
  have h1 : HasDerivAt (fun s => f (-s)) (c * -1) 0 :=
    HasDerivAt.comp (0 : ℝ) (by rwa [neg_zero]) (hasDerivAt_neg (0 : ℝ))
  have h2 := h.unique (h1.congr_of_eventuallyEq (.of_forall fun s => (hf s).symm))
  linarith

/-- The derivative of a function of the length of covectors. -/
theorem mfderiv_comp_norm (φ : ℝ → ℝ) (z w : E × (E →L[ℝ] ℝ)) :
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ)
      (fun r : CotangentBundle 𝓘(ℝ, E) E => φ ‖(toPair r).2‖) (ofPair z) w =
      w.2 ((deriv φ ‖z.2‖ / ‖z.2‖) • (InnerProductSpace.toDual ℝ E).symm z.2) := by
  obtain ⟨x, ξ⟩ := z
  dsimp only
  by_cases hd : ξ ≠ 0 ∧ DifferentiableAt ℝ φ ‖ξ‖
  · have h1 : HasFDerivAt (fun z : E × (E →L[ℝ] ℝ) => φ ‖(toPair (ofPair z)).2‖)
        (deriv φ ‖ξ‖ • (ContinuousLinearMap.apply ℝ ℝ
          (‖ξ‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm ξ)).comp
          (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))) (toPair (ofPair (x, ξ))) :=
      hd.2.hasDerivAt.comp_hasFDerivAt (x, ξ)
        (HasFDerivAt.comp (x, ξ) (hasFDerivAt_norm_dual hd.1)
          (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).hasFDerivAt)
    rw [mfderiv_cotangentModel h1]
    change deriv φ ‖ξ‖ * w.2 (‖ξ‖⁻¹ • _) = _
    rw [← smul_eq_mul, ← map_smul, smul_smul, div_eq_mul_inv]
  have h0 : (deriv φ ‖ξ‖ / ‖ξ‖) • (InnerProductSpace.toDual ℝ E).symm ξ = 0 := by
    by_cases h : ξ = 0
    · rw [h, map_zero, smul_zero]
    · rw [deriv_zero_of_not_differentiableAt fun h1 => hd ⟨h, h1⟩, zero_div, zero_smul]
  rw [h0, map_zero]
  by_cases hm : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ)
      (fun r : CotangentBundle 𝓘(ℝ, E) E => φ ‖(toPair r).2‖) (ofPair (x, ξ))
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hm]
    rfl
  have h1 := hasFDerivAt_of_mdifferentiableAt_cotangentModel hm
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h2 : HasDerivAt (fun s : ℝ => φ ‖(0 : E →L[ℝ] ℝ) + s • w.2‖) _ 0 :=
      HasFDerivAt.hasLineDerivAt h1 w
    have h3 : ∀ (η : E →L[ℝ] ℝ) (s : ℝ), ‖0 + -s • η‖ = ‖0 + s • η‖ := fun η s => by
      rw [zero_add, zero_add, norm_smul, norm_smul, norm_neg]
    exact eq_zero_of_hasDerivAt_even (f := fun s : ℝ => φ ‖(0 : E →L[ℝ] ℝ) + s • w.2‖)
      (fun s => congrArg φ (h3 w.2 s)) h2
  · refine absurd ⟨hξ, ?_⟩ hd
    have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
    have h2 : DifferentiableAt ℝ (fun u : ℝ => ((x, (u / ‖ξ‖) • ξ) : E × (E →L[ℝ] ℝ))) ‖ξ‖ := by
      fun_prop
    have h3 : ((x, (‖ξ‖ / ‖ξ‖) • ξ) : E × (E →L[ℝ] ℝ)) = toPair (ofPair (x, ξ)) := by
      rw [div_self hn, one_smul]
    rw [← h3] at h1
    refine (h1.differentiableAt.comp ‖ξ‖ h2).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (norm_pos_iff.2 hξ)] with u hu
    change φ u = φ ‖(u / ‖ξ‖) • ξ‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn]

/-- **The flow of a function of the length** on a Euclidean space: the covector `ξ` stays, and the
base point moves in its direction with the speed `φ' |ξ|`. -/
theorem mem_hamiltonianFlow_comp_covectorNorm_iff (φ : ℝ → ℝ) {t : ℝ}
    {p q : CotangentBundle 𝓘(ℝ, E) E} :
    (p, q) ∈ hamiltonianFlow 𝓘(ℝ, E)
        (fun r => φ (CotangentSpace.covectorNorm (flatMetric r.proj) r.2)) t ↔
      toPair q = ((toPair p).1 + t • (deriv φ ‖(toPair p).2‖ / ‖(toPair p).2‖) •
        (InnerProductSpace.toDual ℝ E).symm (toPair p).2, (toPair p).2) := by
  have h1 : (fun r : CotangentBundle 𝓘(ℝ, E) E =>
      φ (CotangentSpace.covectorNorm (flatMetric r.proj) r.2)) = fun r => φ ‖(toPair r).2‖ :=
    funext fun r => congrArg φ (covectorNorm_flatMetric r.proj _)
  rw [h1]
  exact mem_hamiltonianFlow_momentum_iff (f := fun ξ => φ ‖ξ‖)
    (v := fun ξ => (deriv φ ‖ξ‖ / ‖ξ‖) • (InnerProductSpace.toDual ℝ E).symm ξ)
    (mfderiv_comp_norm φ)

/-- The normalized geodesic flow of a Euclidean space: the base point moves along a straight line
with unit speed, in the direction of the covector. -/
def flatGeodesicFlow (t : ℝ) (p : CotangentBundle 𝓘(ℝ, E) E) : CotangentBundle 𝓘(ℝ, E) E :=
  ofPair ((toPair p).1 + t • ‖(toPair p).2‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm (toPair p).2,
    (toPair p).2)

end ComplementaryLemmas
