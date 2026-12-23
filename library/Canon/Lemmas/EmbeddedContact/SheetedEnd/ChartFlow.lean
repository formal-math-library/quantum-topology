/-
The linearised Reeb flow along a closed orbit in a fibred chart.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.Ends.Winding
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Chart

/-!
# The linearised flow in fibred charts

In coordinates near a closed orbit in which the planes across it are complex lines, the linearised
Reeb flow along the orbit turns the normal directions by the linear flow of the normal term. The
orbit is run backwards if the height tends to minus infinity.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_flowDifferential_eq`
-/

open Complex Filter Function Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Φ : ℝ × ℝ × ℂ → ℝ × M} {c : ℝ}

/-- The differential of a chart that is invariant under translations of the line. -/
theorem chartDeriv_apply (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ)
    (hr : ∀ (a : ℝ) p, Φ (p + (a, 0, 0)) = raise (c * a) (Φ p)) (p : ℝ × ℂ) (v : ℝ × ℝ × ℂ) :
    chartDeriv Φ (0, p) v = (c * v.1 + fderiv ℝ (fun q => (Φ (0, q)).1) p v.2,
      modelDeriv (fun q => (Φ (0, q)).2) p v.2) := by
  have hs (q : ℝ × ℝ × ℂ) : Φ q = ((Φ (0, q.2)).1 + c * q.1, (Φ (0, q.2)).2) := by
    have h := hr q.1 (0, q.2)
    rwa [Prod.mk_add_mk, zero_add, Prod.mk_zero_zero, add_zero] at h
  have hi : ContDiff ℝ ∞ fun q : ℝ × ℂ => ((0 : ℝ), q) := contDiff_prodMk_right 0
  have h1 : ContDiff ℝ ∞ fun q => (Φ (0, q)).1 :=
    (contMDiff_fst.comp (hΦ.comp hi.contMDiff)).contDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun q => (Φ (0, q)).2 :=
    contMDiff_snd.comp (hΦ.comp hi.contMDiff)
  refine Prod.ext ?_ ?_
  · have h3 := (((h1.differentiable (by simp) p).hasFDerivAt.comp (0, p) hasFDerivAt_snd).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), p))).const_mul c)).fderiv
    have h4 := congrArg (fun A => A v) ((congrArg (fun f => fderiv ℝ f (0, p))
      (funext fun q => congrArg Prod.fst (hs q))).trans h3)
    exact h4.trans (add_comm ..)
  · have h3 := ((h2.mdifferentiable (by simp) p).hasMFDerivAt.comp ((0 : ℝ), p)
      (hasFDerivAt_snd (𝕜 := ℝ)).hasMFDerivAt).mfderiv
    exact (congrArg (fun f : ℝ × ℝ × ℂ → M => (show ℝ × ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 3) f (0, p)) v) (funext fun q => congrArg Prod.snd (hs q))).trans
        (congrArg (fun A => A v) h3)

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
  (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ)
  (hr : ∀ (a : ℝ) p, Φ (p + (a, 0, 0)) = raise (c * a) (Φ p))
include hΦ hr

omit hr in
/-- The differential of the chart is periodic. -/
theorem IsFibredChart.modelDeriv_add_intCast (p : ℝ × ℂ) (k : ℤ) :
    modelDeriv (fun q => (Φ (0, q)).2) (p + ((k : ℝ), 0)) =
      modelDeriv (fun q => (Φ (0, q)).2) p := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun q => (Φ (0, q)).2 :=
    contMDiff_snd.comp (hΦ.contMDiff.comp (contDiff_prodMk_right (0 : ℝ)).contMDiff)
  have h2 : (fun q => (Φ (0, q)).2) ∘ (· + ((k : ℝ), (0 : ℂ))) = fun q => (Φ (0, q)).2 := by
    funext q
    have h3 := Periodic.zsmul hΦ.map_add_one k (0, q)
    simpa using congrArg Prod.snd h3
  have h3 : HasFDerivAt (· + ((k : ℝ), (0 : ℂ))) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) p :=
    (hasFDerivAt_id p).add_const _
  have h4 := ((h1.mdifferentiable (by simp) (p + ((k : ℝ), 0))).hasMFDerivAt.comp p
    h3.hasMFDerivAt).mfderiv
  rw [h2] at h4
  exact h4.symm

/-- The Reeb field in the chart. -/
theorem IsFibredChart.modelDeriv_apply {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    modelDeriv (fun q => (Φ (0, q)).2) p (K p (1, 0, 0)).2 = c • reebVector α (Φ (0, p)).2 := by
  have h1 := congrArg (fun A => A (1, 0, 0)) (hΦ.chartDeriv_comp (0, p) hp)
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [chartDeriv_apply hΦ.contMDiff hr, chartDeriv_apply hΦ.contMDiff hr, Prod.mk_zero_zero,
    map_zero, map_zero, mul_one, add_zero] at h1
  exact (congrArg Prod.snd h1).trans
    ((congrArg (c • reebVector α (Φ (0, p)).2 + ·) (map_zero (J _))).trans (add_zero _))

/-- The chart is a local diffeomorphism to the manifold along the orbit. -/
theorem IsFibredChart.bijective_modelDeriv (hc : c ≠ 0) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    Bijective (modelDeriv (fun q => (Φ (0, q)).2) p) := by
  let A := modelDeriv (fun q => (Φ (0, q)).2) p
  have h1 : Injective A.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    refine (Prod.ext_iff.1 (hΦ.injective_chartDeriv (0, p) hp
      (a₁ := (-(c⁻¹ * fderiv ℝ (fun q => (Φ (0, q)).1) p v), v)) (a₂ := 0) ?_)).2
    rw [chartDeriv_apply hΦ.contMDiff hr, map_zero, mul_neg, mul_inv_cancel_left₀ hc,
      neg_add_cancel]
    exact Prod.ext rfl hv
  exact ⟨h1, (A.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h1⟩

/-- **The linearised flow** in a fibred chart: across the orbit it is the linear flow `S` of the
normal term. -/
theorem IsFibredChart.exists_flowDifferential_eq [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {γ : ℝ → M}
    (hγ : IsReebTrajectory α γ) (hc : c ≠ 0) (h0 : ∀ t : ℝ, (Φ (0, t, 0)).2 = γ (c * t))
    {S : ℝ → ℂ →L[ℝ] ℂ} (hS0 : S 0 = ContinuousLinearMap.id ℝ ℂ)
    (hS : ∀ t, HasDerivAt S (I • (normalTerm K t).comp (S t)) t) (q₀ : ℝ × ℂ) (t : ℝ) : ∃ a : ℝ,
      flowDifferential φ (c * t) (γ 0) (modelDeriv (fun q => (Φ (0, q)).2) (0, 0) q₀) =
        modelDeriv (fun q => (Φ (0, q)).2) (t, 0) (a, S t q₀.2) ∧
      contactCovector α (Φ (0, t, 0)).2
          (modelDeriv (fun q => (Φ (0, q)).2) (t, 0) (a, S t q₀.2)) =
        contactCovector α (Φ (0, 0, 0)).2 (modelDeriv (fun q => (Φ (0, q)).2) (0, 0) q₀) := by
  obtain ⟨q, hq0, hqd, hq⟩ := exists_flowDifferential_eq_modelDeriv hα hφ hγ
    (contMDiff_snd.comp (hΦ.contMDiff.comp (contDiff_prodMk_right (0 : ℝ)).contMDiff)) h0
    (fun t => hΦ.bijective_modelDeriv hr hc (by simp)) (k := fun p => (K p (1, 0, 0)).2)
    ((hΦ.contDiff.clm_apply contDiff_const).snd.differentiable (by simp))
    (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun w hw θ =>
      hΦ.modelDeriv_apply hr (mem_ball_zero_iff.1 hw)) q₀
  have h1 := eq_zero_of_apply_eq_zero (x := fun t => (q t).2 - S t q₀.2) (μ := 0) (t := 0)
    hΦ.isSymmetricLoop (fun t => (((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t
      (hqd t)).fun_sub (hasDerivAt_flow_apply hS q₀.2 t)).congr_deriv ?_) (by simp [hq0, hS0])
  · have h2 : q t = ((q t).1, S t q₀.2) := Prod.ext rfl (sub_eq_zero.1 (congrFun h1 t))
    exact ⟨(q t).1, h2 ▸ hq t⟩
  · refine (congrArg (· - _) (hΦ.fderiv_field t (q t))).trans ?_
    simp [mul_sub]

end EmbeddedContact.Ends
