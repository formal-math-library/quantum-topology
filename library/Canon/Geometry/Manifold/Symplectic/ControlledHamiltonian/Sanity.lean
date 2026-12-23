import Canon.Geometry.Manifold.Symplectic.ControlledHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Abs

open Set Bundle
open scoped Manifold ContDiff
noncomputable section

namespace Manifold.ControlledHamiltonianSanity

/-- The standard metric on `ℝ`: `g x v = (w ↦ w v)`. -/
abbrev stdMetric : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x ≃ₗ[ℝ] (TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) :=
  fun _ => ContinuousLinearMap.toSpanSingletonLE ℝ ℝ ℝ

/-- The negative definite form on `ℝ`: `g x v = (w ↦ -w v)`. -/
abbrev negMetric : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x ≃ₗ[ℝ] (TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) :=
  fun _ => (LinearEquiv.neg ℝ).trans (ContinuousLinearMap.toSpanSingletonLE ℝ ℝ ℝ)

/-- The fibre coordinate `ξ ∈ ℝ →L[ℝ] ℝ` of a point `(x, ξ)` of `T*ℝ`. -/
def fibreCoord (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) : ℝ →L[ℝ] ℝ := p.2

/-- The point `(x, t · id)` of `T*ℝ`. -/
def fibreLine (x t : ℝ) : CotangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨x, t • ContinuousLinearMap.id ℝ ℝ⟩

lemma covectorNorm_stdMetric (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    CotangentSpace.covectorNorm (stdMetric p.proj) p.2 = |fibreCoord p 1| := by
  have h : ∀ c : ℝ, fibreCoord p c = c * fibreCoord p 1 := fun c => by
    simpa using map_smul (fibreCoord p) c 1
  show √(fibreCoord p (fibreCoord p 1)) = _
  rw [h, Real.sqrt_mul_self_eq_abs]

lemma trivializationAt_snd (b : ℝ) (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    (trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Trivial ℝ ℝ x) b p).2 = fibreCoord p := by
  rw [hom_trivializationAt, Trivialization.continuousLinearMap_apply]
  ext
  simp [fibreCoord]
  rfl

lemma continuous_fibreCoord : Continuous fibreCoord := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have h := ((trivializationAt (ℝ →L[ℝ] ℝ)
    (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Trivial ℝ ℝ x) p.proj).continuousAt
      FiberBundle.mem_trivializationAt_proj_source).snd
  convert h using 1
  funext q
  exact (trivializationAt_snd p.proj q).symm

/-- On `T*ℝ` with the standard metric, `(x, ξ) ↦ |ξ(1)|` (the length function) is controlled. -/
theorem isControlledFunction_abs_fibreCoord :
    IsControlledFunction stdMetric fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ => |fibreCoord p 1| :=
  ⟨∅, isCompact_empty, fun p _ => (covectorNorm_stdMetric p).symm⟩

/-- The zero function on `T*ℝ` is not controlled. -/
theorem not_isControlledFunction_zero :
    ¬ IsControlledFunction stdMetric fun _ : CotangentBundle 𝓘(ℝ, ℝ) ℝ => (0 : ℝ) := by
  rintro ⟨K, hK, h⟩
  obtain ⟨R, hR⟩ := (hK.image (FiberBundle.continuous_proj (ℝ →L[ℝ] ℝ) _)).bddAbove
  have hp : fibreLine (R + 1) 1 ∉ K := fun hm =>
    absurd (hR (mem_image_of_mem _ hm)) (by simp [fibreLine])
  have := h _ hp
  rw [covectorNorm_stdMetric] at this
  simp [fibreCoord, fibreLine] at this

/-- On `T*ℝ`, `|ξ(1)| + 1_{x = 0}` is not controlled: it differs from `|ξ|` on the whole fibre
over `0`, which lies over a compact subset of the base but in no compact subset of `T*ℝ`. -/
theorem not_isControlledFunction_abs_add_fibre :
    ¬ IsControlledFunction stdMetric fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ =>
      |fibreCoord p 1| + if p.proj = 0 then 1 else 0 := by
  rintro ⟨K, hK, h⟩
  have hψ : Continuous fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ => fibreCoord p 1 :=
    continuous_fibreCoord.clm_apply continuous_const
  obtain ⟨R, hR⟩ := (hK.image hψ).bddAbove
  have hp : fibreLine 0 (R + 1) ∉ K := fun hm =>
    absurd (hR (mem_image_of_mem _ hm)) (by simp [fibreLine, fibreCoord])
  have := h _ hp
  rw [covectorNorm_stdMetric] at this
  simp [fibreCoord, fibreLine] at this

/-- For the negative definite form on `ℝ` there is no controlled Hamiltonian (`X` must be
Riemannian). -/
theorem isEmpty_controlledHamiltonian_negMetric : IsEmpty (ControlledHamiltonian negMetric) :=
  ⟨fun h => by
    have h1 : (0 : ℝ) < (1 : ℝ) • (-1 : ℝ) :=
      h.metric_pos 0 (1 : ℝ) (by norm_num : (1 : ℝ) ≠ 0)
    norm_num at h1⟩

/-- There is no controlled Hamiltonian on `T*ℝ`: far out on the base it would be `|ξ|` on a whole
fibre, which is not differentiable at `ξ = 0`. -/
theorem isEmpty_controlledHamiltonian_stdMetric : IsEmpty (ControlledHamiltonian stdMetric) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨K, hK, hH⟩ := h.isControlledFunction
  obtain ⟨R, hR⟩ := (hK.image (FiberBundle.continuous_proj (ℝ →L[ℝ] ℝ) _)).bddAbove
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ (fibreLine (R + 1)) := by
    intro t
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_const, ?_⟩
    simp only [trivializationAt_snd]
    exact (contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const)).contMDiffAt
  have heq : h.toFun ∘ fibreLine (R + 1) = fun t => |t| := by
    funext t
    have hct : fibreLine (R + 1) t ∉ K := fun hm =>
      absurd (hR (mem_image_of_mem _ hm)) (by simp [fibreLine])
    rw [Function.comp_apply, hH _ hct, covectorNorm_stdMetric]
    simp [fibreCoord, fibreLine]
  have hd := h.contMDiff.comp hc
  rw [heq, contMDiff_iff_contDiff] at hd
  exact not_differentiableAt_abs_zero (hd.differentiable (by simp) 0)

/-- The zero-dimensional model space `ℝ⁰`. -/
abbrev E0 : Type := Fin 0 → ℝ

/-- The (unique) metric on `ℝ⁰`. -/
abbrev zeroMetric : ∀ x : E0, TangentSpace 𝓘(ℝ, E0) x ≃ₗ[ℝ] (TangentSpace 𝓘(ℝ, E0) x →L[ℝ] ℝ) :=
  fun _ => (LinearEquiv.ofSubsingleton E0 (E0 →L[ℝ] ℝ) : E0 ≃ₗ[ℝ] (E0 →L[ℝ] ℝ))

instance : Subsingleton (E0 →L[ℝ] ℝ) :=
  ⟨fun ξ ζ => ContinuousLinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩

lemma subsingleton_univ_cotangent : (univ : Set (CotangentBundle 𝓘(ℝ, E0) E0)).Subsingleton := by
  rintro ⟨x, ξ⟩ - ⟨y, ζ⟩ -
  obtain rfl : x = y := Subsingleton.elim _ _
  obtain rfl : ξ = ζ := Subsingleton.elim (α := E0 →L[ℝ] ℝ) _ _
  rfl

/-- Dimension zero: `T*ℝ⁰` is a point, compact, so every smooth function, e.g. the constant `7`
(which is not `|ξ| = 0`), is a controlled Hamiltonian. -/
theorem exists_controlledHamiltonian_const_dimZero :
    ∃ h : ControlledHamiltonian zeroMetric, ∀ p, h p = 7 :=
  ⟨{ toFun := fun _ => 7
     contMDiff := contMDiff_const
     isControlledFunction :=
       ⟨univ, subsingleton_univ_cotangent.isCompact, fun p hp => absurd (mem_univ p) hp⟩
     metric_symm := fun _ _ _ => rfl
     metric_pos := fun _ v hv => absurd (Subsingleton.elim (α := E0) v 0) hv }, fun _ => rfl⟩

end Manifold.ControlledHamiltonianSanity
