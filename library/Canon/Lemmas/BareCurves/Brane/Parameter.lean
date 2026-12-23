/-
A parameter of a knot for which the shift of its conormal is constant.
-/
import Canon.Lemmas.BareCurves.ScaledTube
import Canon.Lemmas.Knot.PeriodicParameters

/-!
# The parameter of a shifted conormal

The conormal of a knot is shifted by a positive one-form `b dt` of the knot.  With a suitable
parameter of the knot the function `b` is constant.

## Main results

* `BareCurves.exists_parameter`: the parameter.
* `BareCurves.IsParameter.isSpaceFrame`, `BareCurves.IsParameter.knotConormal_eq`: the frame and the
  conormal for another parameter.
-/

open KnotContact MonotoneInterpolation
open scoped ContDiff RealInnerProductSpace

namespace BareCurves

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space}

section Parameter

variable {K₁ : SpaceKnot} {φ : ℝ → ℝ} {β : ℝ} (h : IsParameter K b φ K₁ β)
include h

/-- The speed of the knot with another parameter. -/
theorem IsParameter.deriv_eq (t : ℝ) :
    deriv (K₁ 0) t = deriv φ t • deriv (K 0) (φ t) := by
  rw [funext h.apply_eq]
  exact (((K.contMDiff 0).contDiff.differentiable (by simp) _).hasDerivAt.scomp t
    (h.contDiff.differentiable (by simp) t).hasDerivAt).deriv

/-- The frame of the knot with another parameter. -/
theorem IsParameter.isSpaceFrame (hN : IsSpaceFrame K N N') :
    IsSpaceFrame K₁ (N ∘ φ) (N' ∘ φ) := by
  refine ⟨⟨hN.contDiff.1.comp h.contDiff, hN.contDiff.2.comp h.contDiff⟩,
    ⟨fun t => ?_, fun t => ?_⟩, fun t => hN.orthonormal _, fun t => ?_⟩
  · simp only [Function.comp_apply, h.add_period, hN.periodic.1 (φ t)]
  · simp only [Function.comp_apply, h.add_period, hN.periodic.2 (φ t)]
  · simp only [Function.comp_apply, h.deriv_eq, real_inner_smul_right, hN.inner_deriv, mul_zero,
      and_self]

/-- The shifted conormal with another parameter of the knot. -/
theorem IsParameter.knotConormal_eq : knotConormal K₁ (fun _ => β) = knotConormal K b := by
  have h1 (q : Phase) (t : ℝ) : ⟪q.2, deriv (K₁ 0) t⟫ = β ↔ ⟪q.2, deriv (K 0) (φ t)⟫ = b (φ t) := by
    rw [h.deriv_eq, real_inner_smul_right, ← h.mul_deriv t, mul_comm (b _),
      mul_right_inj' (h.deriv_pos t).ne']
  ext q
  constructor
  · rintro ⟨t, h2, h3⟩
    exact ⟨φ t, (h.apply_eq t).symm.trans h2, (h1 q t).1 h3⟩
  · rintro ⟨t, h2, h3⟩
    obtain ⟨t, rfl⟩ := Knot.surjective_of_add_period h.contDiff.continuous one_ne_zero
      (by simpa using h.add_period) t
    exact ⟨t, (h.apply_eq t).trans h2, (h1 q t).2 h3⟩

end Parameter

/-- With another parameter of the knot the shift is constant. -/
theorem exists_parameter (h : IsConormalFrame K b g N N') : ∃ (φ : ℝ → ℝ) (K₁ : SpaceKnot) (β : ℝ),
    0 < β ∧ ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t ∧ φ (t + 2 * Real.pi) = φ t + 2 * Real.pi ∧
      b (φ t) * deriv φ t = β ∧ K₁ 0 t = K 0 (φ t)) ∧ IsSpaceFrame K₁ (N ∘ φ) (N' ∘ φ) ∧
      knotConormal K₁ (fun _ => β) = knotConormal K b ∧ ∫ t in (0 : ℝ)..2 * Real.pi, b t =
        2 * Real.pi * β := by
  have hb := h.contDiff_shift.1
  have hb0 (t : ℝ) : 0 < b t := (h.shift_pos t).1
  have hbi (s t : ℝ) := hb.continuous.intervalIntegrable (μ := MeasureTheory.volume) s t
  obtain ⟨β, hβ⟩ : ∃ β, β = (∫ t in (0 : ℝ)..2 * Real.pi, b t) / (2 * Real.pi) := ⟨_, rfl⟩
  have hβ0 : 0 < β := hβ ▸ div_pos
    (intervalIntegral.intervalIntegral_pos_of_pos (hbi _ _) hb0 Real.two_pi_pos) Real.two_pi_pos
  have hint : ∫ t in (0 : ℝ)..2 * Real.pi, b t = 2 * Real.pi * β := by
    rw [hβ, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  -- The inverse of `φ`.
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => (∫ s in (0 : ℝ)..t, b s) / β := ⟨_, rfl⟩
  have hFd (t : ℝ) : HasDerivAt F (b t / β) t :=
    hF ▸ (hb.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.div_const β
  have hFc : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.2
    ⟨fun t => (hFd t).differentiableAt, by
      rw [funext fun t => (hFd t).deriv]
      exact hb.div_const β⟩
  have hF0 (t : ℝ) : 0 < deriv F t := (hFd t).deriv ▸ div_pos (hb0 t) hβ0
  have hFp (t : ℝ) : F (t + 2 * Real.pi) = F t + 2 * Real.pi := by
    have h1 := h.periodic_shift.1.intervalIntegral_add_eq t 0
    rw [zero_add, hint] at h1
    rw [hF]
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hbi 0 t) (hbi t _), h1, add_div,
      mul_div_cancel_right₀ _ hβ0.ne']
  have hFs : Function.Surjective F :=
    Knot.surjective_of_add_period hFc.continuous one_ne_zero (by simpa using hFp)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Function.invFun F := ⟨_, rfl⟩
  have hFφ (t : ℝ) : F (φ t) = t := hφ ▸ apply_invFun (hFs t)
  have hφc : ContDiff ℝ ∞ φ := hφ ▸ contDiff_iff_contDiffAt.2 fun s =>
    contDiffAt_invFun hFc hF0 (hFs s)
  have hφd (t : ℝ) : HasDerivAt φ (β / b (φ t)) t := by
    have h1 := hasDerivAt_invFun hFc hF0 (φ t)
    rwa [← hφ, hFφ, (hFd _).deriv, inv_div] at h1
  have hφ0 (t : ℝ) : 0 < deriv φ t := (hφd t).deriv ▸ div_pos hβ0 (hb0 _)
  have hφp (t : ℝ) : φ (t + 2 * Real.pi) = φ t + 2 * Real.pi :=
    injective_of_deriv_pos hF0 (by rw [hFφ, hFp, hFφ])
  have hbφ (t : ℝ) : b (φ t) * deriv φ t = β := by
    rw [(hφd t).deriv, mul_div_cancel₀ _ (hb0 _).ne']
  have h1 : IsParameter K b φ
      (K.reparam (fun _ => φ) (fun _ => hφc) (fun _ => hφ0) fun _ => hφp) β :=
    ⟨hβ0, hφc, hφ0, hφp, hbφ, fun _ => rfl⟩
  exact ⟨φ, _, β, hβ0, hφc, fun t => ⟨hφ0 t, hφp t, hbφ t, rfl⟩, h1.isSpaceFrame h.toIsSpaceFrame,
    h1.knotConormal_eq, hint⟩

end BareCurves
