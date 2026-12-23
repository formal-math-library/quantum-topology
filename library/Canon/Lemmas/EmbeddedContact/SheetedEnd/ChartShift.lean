/-
The coordinates on the cylinder over a closed orbit in two charts.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartOrbit

/-!
# The cylinder over a closed orbit in two charts

A trajectory in a closed orbit runs along it with the same speed. So two fibred charts about one
closed orbit have the same coordinates on the cylinder over it, up to a shift of the angle.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_shift`
-/

open Filter Function Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M}
  {K K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ Φ' : ℝ × ℝ × ℂ → ℝ × M}

/-- Two trajectories run along a curve with the same speed. -/
theorem eq_one_of_isReebTrajectory {γ γ' : ℝ → M} (hγ : IsReebTrajectory α γ)
    (hγ' : IsReebTrajectory α γ') {v : ℝ → ℝ} {t v' : ℝ} (hv : HasDerivAt v v' t)
    (h : γ' =ᶠ[𝓝 t] fun t => γ (v t)) : v' = 1 := by
  have h1 := (((hγ.1 _).hasMFDerivAt.comp t hv.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
    h).mfderiv
  let L : ℝ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (v t)
  let A : Space →L[ℝ] ℝ := contactCovector α (γ (v t))
  have h2 : A (L 1) = 1 := (contactCovector_apply _ _).trans (hγ.2 (v t)).1
  have h3 : A (L (v' • 1)) = 1 := by
    refine Eq.trans ?_ ((contactCovector_apply _ _).trans (hγ'.2 t).1)
    rw [h1, h.self_of_nhds]
    exact congrArg (fun x => A (L x)) (mul_comm v' 1)
  rwa [map_smul, map_smul, h2, smul_eq_mul, mul_one] at h3

/-- A trajectory in a closed orbit runs along it. -/
theorem IsFibredChart.eventually_eq_add (hΦ : IsFibredChart α X σ C K Φ) {γ γ' : ℝ → M} {c : ℝ}
    (hc : c ≠ 0) (hγ : IsReebTrajectory α γ) (h0 : ∀ s t : ℝ, Φ (s, t, 0) = (c * s, γ (c * t)))
    (hγ' : IsReebTrajectory α γ') (hC : ∀ t, γ' t ∈ C) {t₀ a : ℝ} (h : γ' t₀ = γ (t₀ + a)) :
    ∀ᶠ t in 𝓝 t₀, γ' t = γ (t + a) := by
  have hl := hΦ.isLocalDiffeomorphAt (p := (0, (t₀ + a) / c, 0)) (by simp)
  have hp : Φ (0, (t₀ + a) / c, 0) = (0, γ' t₀) := by
    rw [h0, mul_div_cancel₀ _ hc, mul_zero, h]
  let u (t : ℝ) : ℝ × ℝ × ℂ := hl.localInverse (0, γ' t)
  have hu0 : u t₀ = (0, (t₀ + a) / c, 0) := by
    simp only [u, ← hp]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have h1 (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t => ((0 : ℝ), γ' t)) t :=
    mdifferentiableAt_const.prodMk (hγ'.1 t)
  have h2 : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ u t ∧ Φ (u t) = (0, γ' t) := by
    filter_upwards [(h1 t₀).continuousAt.eventually_mem (hl.localInverse_open_source.mem_nhds
      (hp ▸ hl.localInverse_mem_source))] with t ht
    exact ⟨(((hl.localInverse_contMDiffOn.contMDiffAt (hl.localInverse_open_source.mem_nhds
      ht)).mdifferentiableAt (by simp)).comp t (h1 t)).differentiableAt,
        hl.localInverse_right_inv ht⟩
  have h3 : ∀ᶠ t in 𝓝 t₀, ‖(u t).2.2‖ < 1 :=
    h2.self_of_nhds.1.continuousAt.snd.snd.norm.eventually_lt continuousAt_const (by simp [hu0])
  have h4 : ∀ᶠ t in 𝓝 t₀, γ' t = γ (c * (u t).2.1) := by
    filter_upwards [h2, h3] with t ht h4
    have h5 := (hΦ.mem_iff h4).1 (ht.2 ▸ hC t)
    have h6 : u t = ((u t).1, (u t).2.1, 0) := Prod.ext rfl (Prod.ext rfl h5)
    exact congrArg Prod.snd (ht.2.symm.trans ((congrArg Φ h6).trans (h0 _ _)))
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and h4.eventually_nhds)
  have h6 (t : ℝ) (ht : t ∈ Metric.ball t₀ ε) : HasDerivAt (fun t => c * (u t).2.1) 1 t := by
    have h7 := ((h5 t ht).1.1.snd.fst.const_mul c).hasDerivAt
    exact h7.congr_deriv (eq_one_of_isReebTrajectory hγ hγ' h7 (h5 t ht).2)
  have h7 := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball t₀ ε).isPreconnected
    (g := (· + a)) (fun t ht => (h6 t ht).differentiableAt.differentiableWithinAt) (by fun_prop)
    (fun t ht => by simp [(h6 t ht).deriv])
    (Metric.mem_ball_self hε) (by rw [hu0, mul_div_cancel₀ _ hc])
  filter_upwards [Metric.ball_mem_nhds t₀ hε, h4] with t ht h8
  exact h8.trans (congrArg γ (h7 ht))

/-- The period of a closed orbit does not depend on the parametrisation. -/
theorem period_le_of_eq_add {γ γ' : ℝ → M} {T T' a : ℝ} (hγ : IsReebOrbit α γ T)
    (hγ' : IsReebOrbit α γ' T') (h : ∀ t, γ' t = γ (t + a)) : T ≤ T' := by
  by_contra! h1
  refine hγ'.1.ne (eq_of_isReebOrbit hγ (a := 0) (b := T') ?_
    (by simpa [abs_of_pos hγ'.1] using h1))
  have h2 := hγ'.2.2.1 (-a)
  rw [h, h] at h2
  simpa using h2.symm

/-- **Two charts about one orbit** have the same coordinates on the cylinder up to a shift. -/
theorem IsFibredChart.exists_shift (hΦ : IsFibredChart α X σ C K Φ)
    (hΦ' : IsFibredChart α X σ C K' Φ') :
    ∃ c, ∀ s t : ℝ, Φ' (s, t, 0) = Φ (s, t + c, 0) := by
  obtain ⟨γ, T, hγ, rfl, h0, -⟩ := hΦ.exists_isReebOrbit
  obtain ⟨γ', T', hγ', hC, h0', -⟩ := hΦ'.exists_isReebOrbit
  have hc : (σ : ℤ) * T ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) hγ.1.ne'
  have h1 (t : ℝ) : γ' t ∈ range γ := hC ▸ mem_range_self t
  obtain ⟨a, ha⟩ := h1 0
  have h2 {t a : ℝ} (h : γ' t = γ (t + a)) : ∀ᶠ t in 𝓝 t, γ' t = γ (t + a) :=
    hΦ.eventually_eq_add hc hγ.2.1 h0 hγ'.2.1 h1 h
  have h3 : IsClopen {t | γ' t = γ (t + a)} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_),
      isOpen_iff_mem_nhds.2 fun t => h2⟩
    obtain ⟨b, hb⟩ := h1 t
    filter_upwards [h2 (t := t) (a := b - t) (by rw [add_sub_cancel, hb])] with t' h4 h5
    obtain ⟨n, hn⟩ := exists_eq_add_zsmul hγ (h5.symm.trans h4)
    refine ht (hb.symm.trans ?_)
    rw [← hγ.2.2.1.zsmul n b]
    congr 1
    linarith
  have h4 (t : ℝ) : γ' t = γ (t + a) :=
    Set.ext_iff.1 (h3.eq_univ ⟨0, by simp [ha]⟩) t |>.2 trivial
  have h5 : T' = T := (period_le_of_eq_add hγ' hγ (a := -a) fun t => by simp [h4]).antisymm
    (period_le_of_eq_add hγ hγ' h4)
  refine ⟨a / ((σ : ℤ) * T), fun s t => ?_⟩
  rw [h0, h0', h5, h4, mul_add, mul_div_cancel₀ _ hc]

end EmbeddedContact.Ends
