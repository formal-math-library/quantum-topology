/-
Non-degenerate zeros of a phase family are isolated up to the phases.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Family
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Isolation of non-degenerate zeros

At a zero `z` of a phase family let the derivative in the second variable, bordered by the
direction of the phases, be injective.  Then the zeros of the same parameter near `z` are
rotations of `z` by phases: a rotation moves a nearby zero to the hyperplane orthogonal to that
direction, on which `z` is an isolated zero by the inverse function theorem.

## Main results

* `SymmetricFamilyCount.IsPhaseFamily.eventually_exists_phaseRot_eq`: the isolation.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricFamilyCount

variable {D H G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Group G] [MulAction G D]
  {j : D →L[ℝ] H} {J : H →L[ℝ] H} {JD : D →L[ℝ] D} {A : G → D ≃L[ℝ] D}
  {U : G → H ≃ₗᵢ[ℝ] H} {Φ : ℝ × D → H}

/-- **Non-degenerate zeros are isolated up to the phases**: if the bordered derivative at a zero
`(t, x₀)` is a bijection, the zeros `(t, x)` near it are carried to it by phases. -/
theorem IsPhaseFamily.eventually_exists_phaseRot_eq (h : IsPhaseFamily j J JD A U Φ univ) {t : ℝ}
    {x₀ : D} (h0 : Φ (t, x₀) = 0)
    (hbij : Function.Bijective (bordered j (spaceDeriv Φ (t, x₀)) (J (j x₀)) 0 1)) :
    ∀ᶠ x in 𝓝 x₀, Φ (t, x) = 0 → ∃ θ : ℝ, phaseRot JD θ x = x₀ := by
  set v := J (j x₀) with hvdef
  set p : D →L[ℝ] ℝ := innerSL ℝ v ∘L j with hpdef
  have hp : ∀ x, p x = ⟪v, j x⟫ := fun x => by simp [hpdef]
  have hp2 : ∀ x, p (JD (JD x)) = -p x := fun x => by
    rw [hp, hp]
    exact h.inner_skew_skew x₀ x
  have hpx : p x₀ = 0 := by
    have h1 := h.skew (j x₀) (j x₀)
    rw [real_inner_comm (J (j x₀)) (j x₀)] at h1
    rw [hp, hvdef]
    linarith
  have hpos : 0 < p (JD x₀) := by
    rw [hp, h.lift, ← hvdef, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 (h.moved _ (mem_univ (t, x₀)) h0)
    positivity
  set Ψ : D × ℝ × ℝ → H × ℝ × ℝ := fun q => (Φ (t, q.1) + q.2.1 • v, p q.1, q.2.2)
  have hd : HasStrictFDerivAt (fun x => Φ (t, x)) (spaceDeriv Φ (t, x₀)) x₀ :=
    ((h.contDiff.contDiffAt (h.isOpen.mem_nhds (mem_univ (t, x₀)))).hasStrictFDerivAt
      one_ne_zero).comp x₀ ((hasStrictFDerivAt_const t x₀).prodMk (hasStrictFDerivAt_id x₀))
  set e := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hΨ : HasStrictFDerivAt Ψ (e : D × ℝ × ℝ →L[ℝ] H × ℝ × ℝ) ((x₀, 0, 0) : D × ℝ × ℝ) := by
    refine (((hd.comp (x₀, 0, 0) (f := Prod.fst)
        (hasStrictFDerivAt_fst (p := ((x₀, 0, 0) : D × ℝ × ℝ)))).add
      ((hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((x₀, 0, 0) : D × ℝ × ℝ))).fst.smul_const v)).prodMk
      ((p.hasStrictFDerivAt.comp _ hasStrictFDerivAt_fst).prodMk
        (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((x₀, 0, 0) : D × ℝ × ℝ))).snd)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    simp [e, hp]
  set Ω := hΨ.toOpenPartialHomeomorph Ψ
  have hrot : Tendsto (fun x => phaseRot JD (phaseAngle p JD x) x) (𝓝 x₀) (𝓝 x₀) := by
    have hc := (hasFDerivAt_phaseRot h.cube_lift
      (differentiableAt_phaseAngle (p := p) hpos.ne').hasFDerivAt).continuousAt.tendsto
    rwa [phaseAngle_eq_zero hpx, phaseRot_apply, Real.sin_zero, Real.cos_zero, sub_self,
      zero_smul, zero_smul, add_zero, add_zero] at hc
  have hsrc : ∀ᶠ y in 𝓝 x₀, ((y, 0, 0) : D × ℝ × ℝ) ∈ Ω.source :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (Ω.open_source.mem_nhds hΨ.mem_toOpenPartialHomeomorph_source)
  filter_upwards [hrot.eventually hsrc,
    (p.continuous.comp JD.continuous).continuousAt.eventually_const_lt hpos]
    with x hxs hx hx0
  refine ⟨phaseAngle p JD x, ?_⟩
  obtain ⟨g, hg⟩ := h.phase (phaseAngle p JD x)
  have hzero : Φ (t, phaseRot JD (phaseAngle p JD x) x) = 0 := by
    rw [← hg, h.equivariant g (t, x) (mem_univ _), hx0, map_zero]
  have heq : Ψ (phaseRot JD (phaseAngle p JD x) x, 0, 0) = Ψ (x₀, 0, 0) := by
    simp [Ψ, hzero, h0, hpx, (functional_phaseRot_phaseAngle h.cube_lift hp2 hx).1]
  exact congrArg Prod.fst (Ω.injOn hxs hΨ.mem_toOpenPartialHomeomorph_source heq)

end SymmetricFamilyCount
