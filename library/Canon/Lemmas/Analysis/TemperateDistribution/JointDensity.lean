/-
Products of distributions with a joint density.
-/
import Canon.Lemmas.Analysis.OscillatoryIntegral.Inversion
import Canon.Lemmas.Analysis.OscillatoryIntegral.UniformDecay
import Canon.Lemmas.Analysis.TemperateDistribution.WaveFront

/-!
# Products of distributions with a joint density

Suppose that `u φ * v ψ` is the integral of `a φ(p) ψ(p - x)` over the differences `x` and further
variables, where `a` is smooth and decays in the directions that `p` does not see at `x = 0`.  Then
the wave front sets of `u` and `v` are transversal, and the product of `u` and `v` is the density
`a` at `x = 0`.

## Main results

* `TemperateDistribution.HasJointDensity.transversal`
* `TemperateDistribution.HasJointDensity.isProduct`
-/

noncomputable section

open Complex Filter MeasureTheory OscillatoryIntegral Topology
open scoped ContDiff Real SchwartzMap

namespace TemperateDistribution

variable {ι : Type*} [Fintype ι] {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The density `a` decays in the directions that `T` sees, and `T` and `p` see all directions in
which the first variable is constant. -/
structure IsDensity {κ : Type*} [Fintype κ] (a : (κ → ℝ) × S → ℂ) (p : (κ → ℝ) × S →L[ℝ] ι → ℝ)
    (T : (κ → ℝ) × S →L[ℝ] W) : Prop where
  exists_decay : ∃ (w : (κ → ℝ) × S → ℝ) (g : ℕ → ℕ),
    HasUniformDecay w g (fun _ : Unit => a) ∧ ∀ q, 1 + ‖T q‖ ≤ w q
  eq_zero (s : S) : T (0, s) = 0 → p (0, s) = 0 → s = 0

/-- The integrand of two test functions is a Schwartz function. -/
theorem IsDensity.contDiff_and_bound [FiniteDimensional ℝ S] {a : (ι → ℝ) × S → ℂ}
    {p : (ι → ℝ) × S →L[ℝ] ι → ℝ} {T : (ι → ℝ) × S →L[ℝ] W} (h : IsDensity a p T)
    (φ ψ : 𝓢(ι → ℝ, ℂ)) :
    ContDiff ℝ ∞ (fun q => a q * (φ (p q) * ψ (p q - q.1))) ∧ ∀ k r : ℕ, ∃ C : ℝ, ∀ q,
      (1 + ‖q‖) ^ r * ‖iteratedFDeriv ℝ k (fun q => a q * (φ (p q) * ψ (p q - q.1))) q‖ ≤ C := by
  obtain ⟨w, g, ha, hw⟩ := h.exists_decay
  let P : (ι → ℝ) × S →L[ℝ] ι → ℝ := p - ContinuousLinearMap.fst ℝ _ _
  have hw0 : ∀ q, 0 ≤ w q := fun q => by linarith [hw q, norm_nonneg (T q)]
  have h1 := ha.mul ((hasUniformDecay_schwartzMap (ι := Unit) φ p).mul
    (hasUniformDecay_schwartzMap ψ P) (fun q => by positivity) fun q => by positivity) hw0
    fun q => by positivity
  obtain ⟨B, hB0, hB⟩ := exists_one_add_norm_le_mul T (p.prod P) fun q h2 hq => by
    have h3 : p q = 0 := congrArg Prod.fst hq
    have h4 : p q - q.1 = 0 := congrArg Prod.snd hq
    rw [h3, zero_sub, neg_eq_zero] at h4
    have h5 : q = (0, q.2) := Prod.ext h4 rfl
    rw [h5] at h2 h3
    rw [h5, h.eq_zero _ h2 h3]
    rfl
  have h2 : ∀ q, 1 + ‖q‖ ≤ B * (w q * ((1 + ‖p q‖) * (1 + ‖P q‖))) := fun q => by
    refine (hB q).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hw q) ?_ (by positivity)
      (hw0 q)) hB0)
    have h3 := norm_nonneg (p q)
    have h4 := norm_nonneg (P q)
    change 1 + max ‖p q‖ ‖P q‖ ≤ _
    rcases max_choice ‖p q‖ ‖P q‖ with h | h <;> rw [h] <;> nlinarith
  refine ⟨h1.contDiff (), fun k r => ?_⟩
  obtain ⟨C, hC⟩ := h1.exists_bound (fun q => mul_nonneg (hw0 q) (by positivity)) h2 k r
  exact ⟨C, fun q => hC () q⟩

variable [MeasurableSpace S]

/-- The products `u φ * v ψ` are given by the density `a`: the arguments of `φ` and `ψ` are `p` and
`p - x`, where `x` is the first variable. -/
structure HasJointDensity (u v : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ) (a : (ι → ℝ) × S → ℂ)
    (p : (ι → ℝ) × S →L[ℝ] ι → ℝ) (T : (ι → ℝ) × S →L[ℝ] W) (σ : Measure S) : Prop extends
    IsDensity a p T where
  mul_eq (φ ψ : 𝓢(ι → ℝ, ℂ)) :
    u φ * v ψ = ∫ q, a q * (φ (p q) * ψ (p q - q.1)) ∂volume.prod σ

namespace HasJointDensity

variable {u v : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ} {a : (ι → ℝ) × S → ℂ} {p : (ι → ℝ) × S →L[ℝ] ι → ℝ}
  {T : (ι → ℝ) × S →L[ℝ] W} {σ : Measure S} (h : HasJointDensity u v a p T σ)
include h

/-- The products of the local Fourier transforms. -/
theorem localFourier_mul_localFourier (φ ψ : 𝓢(ι → ℝ, ℂ)) (η η' : ι → ℝ) :
    localFourier u φ η * localFourier v ψ η' = ∫ q, wave η (p q) * wave η' (p q - q.1) *
      (a q * (φ (p q) * ψ (p q - q.1))) ∂volume.prod σ := by
  rw [localFourier, localFourier, h.mul_eq]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_wave _), smul_eq_mul]
  ring

variable [FiniteDimensional ℝ S] [BorelSpace S] [σ.IsAddHaarMeasure]

/-- **The product** is the density at equal arguments. -/
theorem isProduct {w : ((ι → ℝ) → ℂ) → ℂ}
    (hw : ∀ ψ : 𝓢(ι → ℝ, ℂ), w ψ = ∫ s, a (0, s) * ψ (p (0, s)) ∂σ) : IsProduct u v w := by
  refine fun x => ⟨Set.univ, univ_mem, fun φ _ _ ξ => ?_⟩
  set φ' : 𝓢(ι → ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (wave ξ) φ with hφ'
  have hφ'' : ∀ x, φ' x = wave ξ x * φ x := fun x => by
    rw [hφ', SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_wave _), smul_eq_mul]
  obtain ⟨h1, h2⟩ := h.contDiff_and_bound φ φ'
  obtain ⟨h3, h4⟩ := integral_fourier σ h1 h2
    (G := fun η => localFourier u φ η * localFourier v φ (ξ - η)) fun η => by
      rw [h.localFourier_mul_localFourier]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      have h5 : wave η (p q) * wave (ξ - η) (p q - q.1) = wave η q.1 * wave ξ (p q - q.1) := by
        conv_lhs => rw [← add_sub_cancel q.1 (p q), wave_add_right, add_sub_cancel]
        conv_rhs => rw [← add_sub_cancel η ξ, wave_add_left]
        ring
      simp only [h5, hφ'']
      change _ = wave η q.1 * _
      ring
  refine ⟨h3, h4.trans ?_⟩
  have h5 : (fun x => φ x ^ 2 * wave ξ x) = SchwartzMap.smulLeftCLM ℂ φ φ' := funext fun x => by
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, hφ'', smul_eq_mul]
    ring
  rw [h5, hw]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [sub_zero, SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul]

/-- The products of the local Fourier transforms decay. -/
theorem exists_bound_localFourier (φ ψ : 𝓢(ι → ℝ, ℂ)) (q₀ : (ι → ℝ) × S) (N : ℕ) :
    ∃ C : ℝ, ∀ η η' : ι → ℝ, |∑ i, p q₀ i * η i + ∑ i, (p q₀ - q₀.1) i * η' i| ^ N *
      ‖localFourier u φ η * localFourier v ψ η'‖ ≤ C := by
  obtain ⟨h1, h2⟩ := h.contDiff_and_bound φ ψ
  obtain ⟨C, hC⟩ := exists_abs_pow_mul_norm_integral_le (volume.prod σ) h1 h2 q₀ N
  refine ⟨C, fun η η' => ?_⟩
  let dot : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ := fun η =>
    ∑ i, η i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have hdot : ∀ η x, dot η x = ∑ i, x i * η i := fun η x => by simp [dot, mul_comm]
  let ℓ : (ι → ℝ) × S →L[ℝ] ℝ := (dot η).comp p +
    (dot η').comp (p - ContinuousLinearMap.fst ℝ (ι → ℝ) S)
  have h3 : ∀ q, ℓ q = ∑ i, p q i * η i + ∑ i, (p q - q.1) i * η' i := fun q => by
    rw [← hdot, ← hdot]
    rfl
  refine le_trans (le_of_eq ?_) (hC ℓ)
  rw [h.localFourier_mul_localFourier]
  simp only [h3]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  refine congrArg (· * (a q * (φ (p q) * ψ (p q - q.1)))) ?_
  rw [wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The wave front sets are transversal.** -/
theorem transversal {x ξ : ι → ℝ} (hu : (x, ξ) ∈ waveFrontSet u) : (x, -ξ) ∉ waveFrontSet v := by
  intro hv
  obtain ⟨φ, hφ, hφx⟩ := exists_hasCompactSupport_ne_zero x
  have hu' := hu.2 φ hφ hφx
  have hv' := hv.2 φ hφ hφx
  obtain ⟨η₀, hη₀⟩ := exists_ne_zero_of_not_decaysNear hu'
  obtain ⟨η₁, hη₁⟩ := exists_ne_zero_of_not_decaysNear hv'
  have hb := h.exists_bound_localFourier φ φ (ξ, 0)
  let dot : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ := fun y =>
    ∑ i, y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have hdot : ∀ y η, dot y η = ∑ i, y i * η i := fun y η => by simp [dot]
  by_cases h0 : dot (p (ξ, 0)) ξ = 0
  · refine hv' (decaysNear_of_forall_le (dot (p (ξ, 0) - ξ)) (dot (p (ξ, 0)) η₀) ?_ fun N => ?_)
    · have h1 : dot (p (ξ, 0) - ξ) (-ξ) = dot ξ ξ - dot (p (ξ, 0)) ξ := by
        simp only [hdot, Pi.sub_apply, Pi.neg_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h0, sub_zero, hdot]
      intro h2
      refine hu.1 (funext fun i => ?_)
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_self_nonneg (ξ i)).1 h2 i (Finset.mem_univ i))
    · obtain ⟨C, hC⟩ := hb N
      refine ⟨C / ‖localFourier u φ η₀‖, fun η => ?_⟩
      rw [le_div_iff₀ (norm_pos_iff.2 hη₀), mul_assoc, mul_comm ‖localFourier v φ η‖, ← norm_mul,
        hdot, hdot, add_comm]
      exact hC η₀ η
  · refine hu' (decaysNear_of_forall_le (dot (p (ξ, 0))) (dot (p (ξ, 0) - ξ) η₁) h0 fun N => ?_)
    obtain ⟨C, hC⟩ := hb N
    refine ⟨C / ‖localFourier v φ η₁‖, fun η => ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 hη₁), mul_assoc, ← norm_mul, hdot, hdot]
    exact hC η η₁

end HasJointDensity

end TemperateDistribution

end
