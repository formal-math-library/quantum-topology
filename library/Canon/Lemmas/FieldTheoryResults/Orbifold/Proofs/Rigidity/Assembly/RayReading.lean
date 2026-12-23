/-
Directions of framed points read in local coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.GraphReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Squeeze

/-!
# Directions read in local coordinates

Where a map of space is a local diffeomorphism it reads a chart near one of its points, with the
differentials.  A framed curve in the chart is then read as a framed curve, and two readings with
the same directions differ by positive factors, multiples of the velocity and a change of the
parameter, which is smooth where a height along both curves is regular.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_of_pointRays_eq`: what equal directions mean.
* `FieldTheoryResults.Orbifold.Rigidity.pointRays_scale`: directions with both velocities scaled.
* `FieldTheoryResults.Orbifold.Rigidity.exists_rayReading`: a chart read near a point.
* `FieldTheoryResults.Orbifold.Rigidity.exists_reparametrisation`: the change of the parameter.
-/

open Set Filter Function RibbonGraphB DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FieldTheoryResults.Orbifold.Rigidity

section Rays

variable {C : Type u} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {φ φ' : ℝ × ℝ × ℝ → X}
  {p v f p' v' f' : ℝ × ℝ × ℝ} {col : C}

/-- **What equal directions mean**: one point, velocities equal up to a positive factor and
framings up to one and a multiple of the velocity. -/
theorem exists_of_pointRays_eq (h : pointRays φ p v f col = pointRays φ' p' v' f' col) :
    φ p = φ' p' ∧ ∃ μ > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p v : EuclideanSpace ℝ (Fin (2 + 1))) =
        μ • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' p' v' :
          EuclideanSpace ℝ (Fin (2 + 1))) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p f : EuclideanSpace ℝ (Fin (2 + 1))) =
        b • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' p' f' :
            EuclideanSpace ℝ (Fin (2 + 1))) +
          c • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' p' v' :
            EuclideanSpace ℝ (Fin (2 + 1))) := by
  obtain ⟨_, ⟨μ, hμ, b, hb, c, rfl⟩, e⟩ := h.le (show pushPoint φ (p, v, f, col) ∈
    pointRays φ p v f col from ⟨_, ⟨1, one_pos, 1, one_pos, 0, rfl⟩, by simp⟩)
  let D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p
  let D' : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' p'
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
  have e₂' : ((D' (μ • v'), D' (b • f' + c • v'), col) :
      EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1)) × C) =
      (D v, D f, col) := eq_of_heq e₂
  simp only [Prod.mk.injEq, map_add, map_smul] at e₂'
  exact ⟨e₁.symm, μ, hμ, b, hb, c, e₂'.1.symm, e₂'.2.1.symm⟩

/-- Equal directions stay equal when both velocities are scaled by one number. -/
theorem pointRays_scale {s : ℝ} (hs : s ≠ 0)
    (h : pointRays φ p v f col = pointRays φ' p' v' f' col) :
    pointRays φ p (s • v) f col = pointRays φ' p' (s • v') f' col := by
  obtain ⟨hp, μ, hμ, b, hb, c, hv, hf⟩ := exists_of_pointRays_eq h
  let D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p
  let D' : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' p'
  refine pointRays_eq col hμ hb (c := c / s) hp ?_ ?_
  · show D (s • v) = μ • D' (s • v')
    rw [map_smul, map_smul, smul_comm μ s]
    exact congrArg (s • ·) hv
  · show D f = b • D' f' + (c / s) • D' (s • v')
    rw [map_smul, smul_smul, div_mul_cancel₀ c hs]
    exact hf

end Rays

/-- **A chart read near a point**: where `φ` is a local diffeomorphism it has near `p` an inverse,
through which the chart `ψ` is read near `x₀` with its differential. -/
theorem exists_rayReading {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {φ ψ : ℝ × ℝ × ℝ → X} {p x₀ : ℝ × ℝ × ℝ} {N : Set (ℝ × ℝ × ℝ)}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ p) (hN : IsOpen N)
    (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ ψ N) (hx : x₀ ∈ N) (he : ψ x₀ = φ p) :
    ∃ (Ω V : Set (ℝ × ℝ × ℝ)) (R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      IsOpen Ω ∧ p ∈ Ω ∧ InjOn φ Ω ∧
      (∀ z ∈ Ω, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z)) ∧
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ N ∧ (∀ y ∈ N, ψ y ∈ φ '' Ω → y ∈ V) ∧ ContDiffOn ℝ ∞ R V ∧
      ∀ y ∈ V, R y ∈ Ω ∧ φ (R y) = ψ y ∧ ∀ w,
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ y w : EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (R y) (fderiv ℝ R y w) := by
  obtain ⟨Φ, hp, heq⟩ := hφ
  have hloc : ∀ z ∈ Φ.source,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ z := fun z hz => ⟨Φ, hz, heq⟩
  have hV : IsOpen (N ∩ ψ ⁻¹' Φ.target) :=
    hψ.continuousOn.isOpen_inter_preimage hN Φ.open_target
  have hR : ContDiffOn ℝ ∞ (Φ.symm ∘ ψ) (N ∩ ψ ⁻¹' Φ.target) :=
    contMDiffOn_iff_contDiffOn.1
      (Φ.contMDiffOn_invFun.comp (hψ.mono inter_subset_left) fun _ hy => hy.2)
  have hread : ∀ y ∈ N ∩ ψ ⁻¹' Φ.target, Φ.symm (ψ y) ∈ Φ.source ∧ φ (Φ.symm (ψ y)) = ψ y :=
    fun y hy => ⟨Φ.map_target hy.2, (heq (Φ.map_target hy.2)).trans (Φ.right_inv hy.2)⟩
  refine ⟨Φ.source, N ∩ ψ ⁻¹' Φ.target, Φ.symm ∘ ψ, Φ.open_source, hp,
    fun a ha b hb e => Φ.injOn ha hb (((heq ha).symm.trans e).trans (heq hb)),
    fun z hz => ?_, hV, ⟨hx, ?_⟩, inter_subset_left, fun y hy hm => ⟨hy, ?_⟩, hR,
    fun y hy => ⟨(hread y hy).1, (hread y hy).2, fun w => ?_⟩⟩
  · rw [← (hloc z hz).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hloc z hz).mfderivToContinuousLinearEquiv (by simp)).injective
  · show ψ x₀ ∈ Φ.target
    rw [he, heq hp]
    exact Φ.map_source hp
  · obtain ⟨z, hz, e⟩ := hm
    show ψ y ∈ Φ.target
    rw [← e, heq hz]
    exact Φ.map_source hz
  · have h : ψ =ᶠ[𝓝 y] φ ∘ (Φ.symm ∘ ψ) := by
      filter_upwards [hV.mem_nhds hy] with x hx' using (hread x hx').2.symm
    rw [h.mfderiv_eq, mfderiv_comp y (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (((hloc _ (hread y hy).1)).mdifferentiableAt (by simp))
      ((hR.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv]
    rfl

/-- **The change of the parameter is smooth at the start**: parameters on which two curves have
one height agree near zero with a smooth function, when both heights descend. -/
theorem exists_reparametrisation {G H θ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hG : ContDiffOn ℝ ∞ G I) (hH : ContDiff ℝ ∞ H) (hG' : deriv G 0 < 0) (hH' : deriv H 0 < 0)
    (hθ : Tendsto θ (𝓝[≥] 0) (𝓝 0)) (he : ∀ᶠ u in 𝓝[≥] (0 : ℝ), G (θ u) = H u) :
    ∃ ϑ : ℝ → ℝ, ContDiff ℝ ∞ ϑ ∧ ϑ 0 = 0 ∧ 0 < deriv ϑ 0 ∧
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), θ u = ϑ u := by
  obtain ⟨g, hg, hge⟩ := Germs.exists_extension (f := fun x => -G x) hI hG.neg isCompact_singleton
    (singleton_subset_iff.2 h0)
  rw [nhdsSet_singleton] at hge
  have hge' : g =ᶠ[𝓝 0] fun x => -G x := hge
  have hg0 : 0 < deriv g 0 := by
    rw [hge'.deriv_eq, deriv.fun_neg]
    exact neg_pos.2 hG'
  obtain ⟨δ, hδ, hpos⟩ := Metric.eventually_nhds_iff.1
    ((hg.continuous_deriv (by simp)).continuousAt.eventually_const_lt hg0)
  obtain ⟨L, hL, hL', hLg⟩ := Germs.exists_inverse_on hg
    (show -(δ / 2) ≤ δ / 2 by linarith) fun x hx => hpos (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.2 hx).trans_lt (half_lt_self hδ))
  have hmem : ∀ᶠ x in 𝓝 (0 : ℝ), g x = -G x ∧ x ∈ Icc (-(δ / 2)) (δ / 2) :=
    hge'.and (Icc_mem_nhds (by linarith) (by linarith))
  have hθ0 : θ 0 = 0 := tendsto_nhds_unique (tendsto_pure_nhds θ 0)
    (hθ.mono_left (pure_le_nhdsWithin self_mem_Ici))
  have hH0 : -H 0 = g 0 := by
    rw [hge'.self_of_nhds, ← he.self_of_nhdsWithin self_mem_Ici, hθ0]
  refine ⟨fun u => L (-H u), hL.comp hH.neg, ?_, ?_, ?_⟩
  · show L (-H 0) = 0
    rw [hH0, hLg 0 ⟨by linarith, by linarith⟩]
  · have hd := (hL.differentiable (by simp) (-H 0)).hasDerivAt.comp (0 : ℝ)
      (hH.differentiable (by simp) 0).hasDerivAt.neg
    rw [show deriv (fun u => L (-H u)) 0 = _ from hd.deriv]
    exact mul_pos (hL' _) (neg_pos.2 hH')
  · filter_upwards [hθ.eventually hmem, he] with u hu hu'
    show θ u = L (-H u)
    rw [← hu', ← hu.1, hLg _ hu.2]

end FieldTheoryResults.Orbifold.Rigidity

end
