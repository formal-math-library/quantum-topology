/-
The basin of a minimum as a space in which a circle comes from a plane.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Directions
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Twist

/-!
# The basin of a minimum straightened along a circle

A circle on a level comes from a minimum.  The basin of the minimum is a Euclidean space, on which
the flow is the radial one outside a ball.  The coordinates can be chosen so that the points of the
circle are those on the rays of a plane.

## Main result

* `Checks.MorseDiagrams.exists_ball`: these coordinates.
-/

noncomputable section

open Set Function Filter Metric Canon
open Manifold (IsSmoothEmbedding)
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 3)}
  {φ : ℝ → M → M} {p : M} {γ : Circle → M} {r : ℝ}

/-- **The basin of a minimum straightened along a circle.**  A circle on a level comes from a
minimum.  The basin of the minimum is a Euclidean space, on which outside the ball of radius `R` the
flow is the radial one and the circle comes from a plane. -/
theorem exists_ball (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hX : IsGradientLike f X)
    (hφ : IsFlowOf φ X) {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hχ : IsMorseChart f p 0 χ) (hχ' : IsLinearChart X p 0 χ) (hr : f p < r)
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ) (hγr : ∀ u, f (γ u) = r)
    (hγp : ∀ u, Tendsto (fun t => φ t (γ u)) atBot (𝓝 p)) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → M) (c : ℝ), 0 < c ∧ c ≤ δ ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧ Injective e ∧ e 0 = p ∧
      (∀ x, x ∈ range e ↔ Tendsto (fun t => φ t x) atBot (𝓝 p)) ∧
      (∀ y, R ≤ ‖y‖ → ∀ t, 0 ≤ t → φ t (e y) = e (Real.exp t • y)) ∧
      (∀ y, R ≤ ‖y‖ → X (e y) = differential (𝓡 3) (𝓡 3) e y y) ∧
      (∀ y, ‖y‖ < R + 1 → f (e y) < r ∧ (R ≤ ‖y‖ → f (e y) = f p + c * ‖y‖ ^ 2)) ∧
      ∀ y, R ≤ ‖y‖ → (y 2 = 0 ↔ ∃ t u, φ t (γ u) = e y) := by
  obtain ⟨E, hE, hEχ⟩ := hχ'.exists_isBasinMap hφ hX.1
  -- the directions of the circle are those of the equator
  obtain ⟨T, hT, hTγ⟩ := exists_isotopic_equator (isSmoothEmbedding_sphereDir hf hX hφ hE hr.ne hγ
    hγr fun u => hE.mem_range_iff.2 (hγp u))
  have hTi : Injective T := by
    obtain ⟨Φ, -, -, -, rfl, -⟩ := hT
    exact (Φ 1).injective
  obtain ⟨G, hG0, hG⟩ := exists_diffeomorph_taper hT
    (contMDiff_const (c := (0 : ℝ)) (I := 𝓡 2) (I' := 𝓘(ℝ))) (half_pos hR)
  -- the function near the minimum
  obtain ⟨ρ, hρ, hρE⟩ : ∃ ρ > 0, ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ < ρ →
      f (E z) < r ∧ f (E z) = f p + ‖z‖ ^ 2 := by
    have h1 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), f (E z) < r :=
      (hf.continuous.comp hE.isLocalDiffeomorph.contMDiff.continuous).continuousAt.eventually_lt
        continuousAt_const (by rwa [comp_apply, hE.map_zero])
    have h2 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), z ∈ χ.target :=
      χ.open_target.mem_nhds (hχ.2.2.1 ▸ χ.map_source hχ.2.1)
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and hEχ)
    refine ⟨ρ, hρ, fun z hz => ⟨(h z (mem_ball_zero_iff.2 hz)).1.1, ?_⟩⟩
    obtain ⟨⟨-, h3⟩, h4⟩ := h z (mem_ball_zero_iff.2 hz)
    rw [h4, hχ.2.2.2 _ (χ.map_target h3), χ.right_inv h3, EuclideanSpace.real_norm_sq_eq]
    simp [morseSign]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    (R + 1)).exists_bound_of_continuousOn G.continuous.continuousOn
  obtain ⟨c, hc, hcδ, hcB⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 ≤ δ ∧ ∀ y, ‖y‖ < R + 1 → ‖c • G y‖ < ρ := by
    have h0 : 0 < min (√δ) (ρ / (|B| + 1)) := lt_min (Real.sqrt_pos.2 hδ) (by positivity)
    refine ⟨_, h0, (pow_le_pow_left₀ h0.le (min_le_left _ _) 2).trans (Real.sq_sqrt hδ.le).le,
      fun y hy => ?_⟩
    have h := (hB y (mem_closedBall_zero_iff.2 hy.le)).trans (le_abs_self B)
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    refine (mul_le_mul (min_le_right _ _) h (norm_nonneg _) (by positivity)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hGn : ∀ y : EuclideanSpace ℝ (Fin 3), R / 2 ≤ ‖y‖ →
      G y = ‖y‖ • (T (sphereDir (m := 2) y) : EuclideanSpace ℝ (Fin 3)) := fun y hy => by
    simp [hG y hy, dilationExtend]
  set e : EuclideanSpace ℝ (Fin 3) → M := fun y => E (c • G y) with he
  have hflow : ∀ y t, R / 2 ≤ ‖y‖ → R / 2 ≤ ‖Real.exp t • y‖ → φ t (e y) = e (Real.exp t • y) := by
    intro y t h1 h2
    have h3 : G (Real.exp t • y) = Real.exp t • G y := by
      rw [hG _ h1, hG _ h2]
      exact dilationExtend_smul (m := 2) T _ (Real.exp_pos t) y
    simp only [he]
    rw [← hE.map_exp_smul, h3, smul_comm]
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := fun y =>
    ((G.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne') : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3)).toDiffeomorph).isLocalDiffeomorph y).comp (K := 𝓡 3) (P := M)
        (g := E) (hg := hE.isLocalDiffeomorph _)
  have hy0 : ∀ y : EuclideanSpace ℝ (Fin 3), R ≤ ‖y‖ → y ≠ 0 := fun y hy h => by
    rw [h, norm_zero] at hy
    exact hR.not_ge hy
  have hey : ∀ y : EuclideanSpace ℝ (Fin 3), R ≤ ‖y‖ →
      e y = E ((c * ‖y‖) • (T (sphereDir (m := 2) y) : EuclideanSpace ℝ (Fin 3))) := fun y hy => by
    simp only [he]
    rw [hGn y (by linarith), smul_smul]
  have hEz : ∀ u, E (invFun E (γ u)) = γ u := fun u => invFun_eq (hE.mem_range_iff.2 (hγp u))
  have hφz : ∀ t u, φ t (γ u) = E (Real.exp t • invFun E (γ u)) := fun t u => by
    rw [hE.map_exp_smul, hEz]
  have hz0 : ∀ u, invFun E (γ u) ≠ 0 := fun u h => hr.ne (by
    rw [← hγr u, ← hEz, h, hE.map_zero])
  refine ⟨e, c ^ 2, by positivity, hcδ, hloc, ?_, ?_, fun x => ?_, fun y hy t ht => ?_,
    fun y hy => ?_, fun y hy => ⟨(hρE _ (hcB y hy)).1, fun h => ?_⟩,
    fun y hy => ⟨fun h => ?_, ?_⟩⟩
  · exact hE.injective.comp ((smul_right_injective _ hc.ne').comp G.injective)
  · simp [he, hG0.eq_of_nhds, hE.map_zero]
  · rw [← hE.mem_range_iff]
    refine ⟨fun ⟨y, hy⟩ => ⟨_, hy⟩, fun ⟨z, hz⟩ => ⟨G.symm (c⁻¹ • z), ?_⟩⟩
    simp only [he, G.apply_symm_apply, smul_inv_smul₀ hc.ne', hz]
  · refine hflow y t (by linarith) ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
    nlinarith [Real.one_le_exp ht]
  · have h : ∀ᶠ t in 𝓝 (0 : ℝ), R / 2 < ‖Real.exp t • y‖ :=
      continuousAt_const.eventually_lt (by fun_prop) (by simpa using by linarith)
    exact field_eq_differential hφ hloc (h.mono fun t ht => hflow y t (by linarith) ht.le)
  · rw [(hρE _ (hcB y hy)).2, hGn y (by linarith), smul_smul, norm_smul, norm_eq_of_mem_sphere,
      mul_one, Real.norm_of_nonneg (by positivity), mul_pow]
  · have h1 : T (sphereDir (m := 2) y) ∈ range fun u => sphereDir (m := 2) (invFun E (γ u)) := by
      rw [← hTγ]
      refine mem_image_of_mem T ?_
      rw [mem_ofPred_eq, coe_sphereDir (m := 2) (hy0 y hy)]
      simp [h]
    obtain ⟨u, hu⟩ := h1
    have h2 : 0 < c * ‖y‖ * ‖invFun E (γ u)‖⁻¹ :=
      mul_pos (mul_pos hc (norm_pos_iff.2 (hy0 y hy))) (inv_pos.2 (norm_pos_iff.2 (hz0 u)))
    refine ⟨Real.log (c * ‖y‖ * ‖invFun E (γ u)‖⁻¹), u, ?_⟩
    rw [hφz, Real.exp_log h2, mul_smul, ← coe_sphereDir (m := 2) (hz0 u), hey y hy]
    exact congrArg (fun v : UnitSphere 2 => E ((c * ‖y‖) • (v : EuclideanSpace ℝ (Fin 3)))) hu
  · rintro ⟨t, u, h⟩
    rw [hφz, hey y hy] at h
    have h1 := congrArg (sphereDir (m := 2)) (hE.injective h)
    rw [sphereDir_smul_of_pos (m := 2) (Real.exp_pos t) (hz0 u),
      sphereDir_smul (m := 2) (mul_pos hc (norm_pos_iff.2 (hy0 y hy)))] at h1
    obtain ⟨v, hv, hvT⟩ := hTγ.ge ⟨u, h1⟩
    have h2 : (sphereDir (m := 2) y : EuclideanSpace ℝ (Fin 3)) 2 = 0 := hTi hvT ▸ hv
    rw [coe_sphereDir (m := 2) (hy0 y hy)] at h2
    simpa [hy0 y hy] using h2

end Checks.MorseDiagrams
