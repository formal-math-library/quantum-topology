/-
Replaced terms of flow equations: families, further properties and clocks.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyMaps
import Canon.Lemmas.Analysis.SemilinearFlow.RadialFlow
import Canon.Lemmas.Analysis.SemilinearFlow.Translates

/-!
# Replaced terms

The terms of a smooth family replace one of them if the parameters converge.  Properties which all
solutions near a path have may be added to those which single them out.

A function which does not see the rotations and changes along a path is a *clock*: each path near it
can be translated, by a small amount, such that the function has the same value at time zero.

## Main results

* `SemilinearFlow.ReplacesTerm.comp`, `SemilinearFlow.ReplacesTerm.and`
* `SemilinearFlow.IsFlowLine.exists_replacesTerm`: smooth families.
* `SemilinearFlow.IsCircleAction.eventually_exists_apply_eq`: translations by a clock.
-/

open Filter Metric Set
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

namespace SemilinearFlow

variable {ι ι' ι'' H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H}

section Replaced

variable {N : H → H} {y : ℝ →ᵇ H} {l : Filter ι'} {W : ι' → H → H} {Q : ι' → (ℝ →ᵇ H) → Prop}
  {r : ℝ} {M : ι' → (ℝ →ᵇ H) → ℝ →ᵇ H}

/-- A sequence of terms in a family. -/
theorem ReplacesTerm.comp (h : ReplacesTerm b lam J N y l W Q r M) {f : ι'' → ι'} {l' : Filter ι''}
    (hf : Tendsto f l' l) : ReplacesTerm b lam J N y l' (fun i => W (f i)) (fun i => Q (f i)) r
      fun i => M (f i) where
  pos := h.pos
  eventually_norm_le η hη := hf.eventually (h.eventually_norm_le η hη)
  eventually_iff := hf.eventually h.eventually_iff

/-- Properties which all solutions have may be added. -/
theorem ReplacesTerm.and (h : ReplacesTerm b lam J N y l W Q r M) {Q' : ι' → (ℝ →ᵇ H) → Prop}
    (hQ' : ∀ᶠ i in l, ∀ z ∈ closedBall y r, ∀ g : ℝ → ℝ, Continuous g →
      IsSolution b lam (fun t => -(W i (z t) + g t • J (z t))) z → Q i z → Q' i z) :
    ReplacesTerm b lam J N y l W (fun i z => Q i z ∧ Q' i z) r M where
  pos := h.pos
  eventually_norm_le := h.eventually_norm_le
  eventually_iff := by
    filter_upwards [h.eventually_iff, hQ'] with i h1 h2 z hz g hg
    exact (h1 z hz g hg).trans ⟨fun h3 => ⟨h3.1, h3.2, h2 z hz g hg h3.1 h3.2⟩,
      fun h3 => ⟨h3.1, h3.2.1⟩⟩

end Replaced

/-- **The terms of a smooth family** replace the one of the limit of the parameters. -/
theorem IsFlowLine.exists_replacesTerm {U : Set H} (hU : IsOpen U) {N : P → H → H}
    (hN : ContDiffOn ℝ ∞ (fun p : P × H => N p.1 p.2) (univ ×ˢ U)) {x x' : H} {y : ℝ →ᵇ H}
    (hy : IsFlowLine b lam (N 0) x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    {l : Filter ι'} {ε : ι' → P} (hε : Tendsto ε l (𝓝 0)) :
    ∃ r M, ReplacesTerm b lam J (N 0) y l (fun i => N (ε i)) (fun _ _ => True) r M := by
  obtain ⟨K, hKU, hK, hyK⟩ := exists_isCompact_subset_of_tendsto hy.continuous hy.tendsto_atBot
    hy.tendsto_atTop hyU hx hx'
  obtain ⟨r, hr, -, -, M, hM, hM'⟩ := exists_map_add_smul hU (I := N) (E := fun _ : H => (0 : H))
    (hN.prodMk contDiffOn_const) hK hKU hyK hε (β := fun _ _ _ => 0) one_pos fun η hη =>
      .of_forall fun i z _ => ⟨continuous_const, fun z' _ t => by
        simpa using ⟨hη.le, mul_nonneg hη.le (norm_nonneg (z - z'))⟩⟩
  refine ⟨r, M, hr, hM', hM.mono fun i hi z hz g _ => ?_⟩
  simp only [hi z hz, zero_smul, add_zero, and_true]

/-- **Translations by a clock.** -/
theorem IsCircleAction.eventually_exists_apply_eq (hJ : IsCircleAction b lam J) {y : ℝ → H}
    (hy : UniformContinuous y) {f : H → ℝ} (hf : Continuous f)
    (hfJ : ∀ θ x, f (rotate J θ x) = f x) {d : ℝ} (hd : d ≠ 0)
    (hfy : HasDerivAt (fun t => f (y t)) d 0) {l : Filter ι'} {z : ι' → ℝ → H}
    (hz : ∀ᶠ i in l, Continuous (z i))
    (h : ∀ r > 0, ∀ᶠ i in l, ∀ t, ∃ α, ‖z i t - rotate J α (y t)‖ < r) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∃ τ, (∀ t, ‖y (t + τ) - y t‖ ≤ δ) ∧ f (z i τ) = f (y 0) := by
  obtain ⟨η, hη, h1⟩ := Metric.uniformContinuous_iff.1 hy δ hδ
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < d * (t⁻¹ * (f (y t) - f (y 0))) := by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 hfy).const_mul d
    simpa [slope, mul_comm] using h3.eventually_const_lt (mul_self_pos.2 hd)
  obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  set τ := min η ρ / 2
  have hτ : 0 < τ := by positivity
  have hτη : τ < η := (half_lt_self (lt_min hη hρ)).trans_le (min_le_left _ _)
  have hτρ : τ < ρ := (half_lt_self (lt_min hη hρ)).trans_le (min_le_right _ _)
  have h4 (t : ℝ) (ht : t ≠ 0) (ht' : |t| < ρ) : 0 < d * (t⁻¹ * (f (y t) - f (y 0))) :=
    h3 ⟨by simpa using ht', ht⟩
  -- the values of the clock at two times
  have h5 (t : ℝ) : Tendsto (fun i => f (z i t)) l (𝓝 (f (y t))) := by
    refine Metric.tendsto_nhds.2 fun r hr => ?_
    obtain ⟨s, hs, h6⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := y t)) r hr
    filter_upwards [h s hs] with i hi
    obtain ⟨α, hα⟩ := hi t
    rw [← hJ.norm_rotate (-α), map_sub, hJ.rotate_neg_rotate, ← dist_eq_norm] at hα
    rw [← hfJ (-α)]
    exact h6 hα
  have h6 := (((h5 τ).sub_const (f (y 0))).const_mul d).eventually_const_lt (u := 0) (by
    have := h4 τ hτ.ne' (by rwa [abs_of_pos hτ])
    rw [mul_left_comm] at this
    exact (pos_iff_pos_of_mul_pos this).1 (inv_pos.2 hτ))
  have h7 := (((h5 (-τ)).sub_const (f (y 0))).const_mul d).eventually_lt_const (u := 0) (by
    have := h4 (-τ) (neg_ne_zero.2 hτ.ne') (by rwa [abs_neg, abs_of_pos hτ])
    rw [mul_left_comm, inv_neg, neg_mul] at this
    nlinarith [inv_pos.2 hτ])
  filter_upwards [hz, h6, h7] with i hi h8 h9
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (by linarith : -τ ≤ τ)
    (f := fun t => d * (f (z i t) - f (y 0))) (by fun_prop) ⟨h9.le, h8.le⟩
  refine ⟨s, fun t => ?_, sub_eq_zero.1 ((mul_eq_zero.1 hs').resolve_left hd)⟩
  rw [← dist_eq_norm]
  exact (h1 (by simpa using (abs_le.2 hs).trans_lt hτη)).le

end SemilinearFlow
