/-
Covariantly constant sections of the projectivised Verlinde bundle are lines of parallel sections.
-/
import Canon.QuantumRep.SUn.Representation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lines of parallel sections of the Verlinde bundle

A covariantly constant section of the projectivised Verlinde bundle is given by one vector `S h` on
each of its lines, and its derivative along a path may contain a multiple of `S` itself. This is the
notion of the projectivised bundle: along every smooth path in Teichmüller space the vectors can be
multiplied by non-zero numbers so that they become parallel for the connection of the Verlinde
bundle, without a further term.

* `Checks.VerlindeParallel.isCovariantConstant_iff`: the two conditions agree.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Checks.VerlindeParallel

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
  {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}

/-- The values of the operators on a smooth family of sections over a path vary continuously. -/
theorem continuous_operator (hu : Q.IsHitchinOperator k u)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (hmem : ∀ t, S (c t) ∈ Q.smoothSections k)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => S (c q.1) q.2)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    Continuous fun t => u (c t) (markingVelocity c t) (S (c t)) p := by
  have h := hu.smooth_velocity (fun τ x => c (τ + x))
    (fun τ => ⟨fun t => hc.1 _, fun x i j => (hc.2 x i j).comp (contDiff_const.add contDiff_id)⟩)
    (fun x i j => (hc.2 x i j).comp (contDiff_fst.add contDiff_snd)) (fun τ => S (c τ)) hmem hS
  have hv : ∀ t, markingVelocity (fun x => c (t + x)) 0 = markingVelocity c t := fun t => by
    ext x i j
    exact (deriv_comp_const_add (fun τ => (markedGenerator (c τ) x).1 i j) t 0).trans
      (by rw [add_zero]; rfl)
  have h' := h.continuous.comp (Continuous.prodMk_left p)
  refine h'.congr fun t => ?_
  simp only [Function.comp_apply, add_zero, hv]

/-- **Rescaling.** A flat family of vectors which is smooth along a smooth path becomes parallel for
the connection of the Verlinde bundle when it is multiplied by suitable non-zero numbers. -/
theorem exists_parallel_rescaling {hu : Q.IsHitchinOperator k u}
    (hS : Q.IsCovariantConstant k u hu S) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c)
    (hsm : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => S (c q.1) q.2) :
    ∃ f : ℝ → ℂ, Differentiable ℝ f ∧ (∀ t, f t ≠ 0) ∧ ∀ t p,
      HasDerivAt (fun τ => f τ * S (c τ) p)
        (u (c t) (markingVelocity c t) (f t • S (c t)) p) t := by
  choose a ha using hS.2.2 c hc
  have hcont : Continuous a := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    obtain ⟨p, hp⟩ := Function.ne_iff.1 (hS.1 (c t₀) (hc.1 t₀)).2
    have hSp : ContDiff ℝ ∞ fun τ => S (c τ) p :=
      (hsm.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    have hu' := continuous_operator hu hc (fun t => (hS.1 (c t) (hc.1 t)).1.1) hsm p
    have hd : Continuous (deriv fun τ => S (c τ) p) := hSp.continuous_deriv (by simp)
    refine ContinuousAt.congr ((hd.sub hu').continuousAt.div hSp.continuous.continuousAt hp) ?_
    filter_upwards [hSp.continuous.continuousAt.eventually_ne hp] with t ht
    rw [Pi.div_apply, Pi.sub_apply, (ha t p).deriv, add_sub_cancel_left, mul_div_cancel_right₀ _ ht]
  have hf : ∀ t, HasDerivAt (fun t => Complex.exp (-∫ x in (0 : ℝ)..t, a x))
      (Complex.exp (-∫ x in (0 : ℝ)..t, a x) * -a t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).neg.cexp
  refine ⟨_, fun t => (hf t).differentiableAt, fun t => Complex.exp_ne_zero _, fun t p =>
    ((hf t).mul (ha t p)).congr_deriv ?_⟩
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Covariant constancy on lines.** Let `S` be a family of non-zero holomorphic sections,
proportional at the markings of one point and smooth along smooth paths. It is a covariantly
constant section of the projectivised Verlinde bundle exactly when along every smooth path some
non-zero multiples of its vectors are parallel for the connection `∇̂ᵗ - u` of the Verlinde
bundle. -/
theorem isCovariantConstant_iff (hu : Q.IsHitchinOperator k u)
    (hS : ∀ h hh, S h ∈ Q.verlindeFibre k h hh ∧ S h ≠ 0)
    (hS' : ∀ h h', IsTeichmullerPoint h → IsTeichmullerPoint h' → SameMarkedStructure h h' →
      ∃ a : ℂ, S h' = a • S h)
    (hsm : ∀ c, IsSmoothMarkingCurve c →
      ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => S (c q.1) q.2) :
    Q.IsCovariantConstant k u hu S ↔ ∀ c, IsSmoothMarkingCurve c →
      ∃ f : ℝ → ℂ, Differentiable ℝ f ∧ (∀ t, f t ≠ 0) ∧ ∀ t p,
        HasDerivAt (fun τ => f τ * S (c τ) p)
          (u (c t) (markingVelocity c t) (f t • S (c t)) p) t := by
  refine ⟨fun h c hc => exists_parallel_rescaling h hc (hsm c hc),
    fun h => ⟨hS, hS', fun c hc t => ?_⟩⟩
  obtain ⟨f, hf, hf0, hfS⟩ := h c hc
  refine ⟨-deriv f t / f t, fun p => ?_⟩
  have h1 := ((hf t).hasDerivAt.inv (hf0 t)).mul (hfS t p)
  refine (h1.congr_of_eventuallyEq (.of_forall fun τ => ?_)).congr_deriv ?_
  · exact (inv_mul_cancel_left₀ (hf0 τ) _).symm
  · rw [map_smul, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    field_simp [hf0 t]
    ring

end Checks.VerlindeParallel

end
