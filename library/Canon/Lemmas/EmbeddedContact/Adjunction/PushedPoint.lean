/-
The points near the cylinder over a closed orbit, pushed off the orbit.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.TubeSign
import Canon.Lemmas.EmbeddedContact.Index.TubeChart

/-!
# Pushed points near a cylinder

Near the cylinder over a closed orbit of the Reeb field a surface can be pushed off the orbit in two
ways: by a motion of the manifold, and by a shift in coordinates across the cylinder.  Both move the
cylinder to the same side, so that far out they can be deformed into each other without new common
points with another surface.

## Main definitions

* `EmbeddedContact.IsDirectedTube α ψ γ T Ψ`: coordinates near an orbit with the direction `ψ` for
  the first one across it.
* `EmbeddedContact.pushedPoint`: a point after a motion and a shift.

## Main results

* `EmbeddedContact.IsTubeChart.eventually_re_pos`: the side to which a motion moves the orbit.
* `EmbeddedContact.IsTubeChart.eventually_ne`: two ends do not meet far out while one of them is
  pushed off the orbit.
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T ρ : ℝ}
  {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {N : Set M} {κ η : M → ℂ}
  {P : ℝ → M → M} {σ : ℤˣ}

variable (α ψ γ T Ψ) in
/-- The coordinates `Ψ` near the closed orbit `γ` have the direction `ψ` for the first one across
the orbit. -/
structure IsDirectedTube : Prop extends IsOrbitTube α γ T Ψ where
  isReebOrbit : IsReebOrbit α γ T
  exists_smul (θ : ℝ) : ∃ c : ℝ, 0 < c ∧ Ends.modelDeriv Ψ (θ, 0) (0, 1) = c • ψ (γ (T * θ))

/-- Coordinates near an orbit that fit a section have its direction. -/
theorem IsFramedTube.isDirectedTube (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hΨ : IsFramedTube α J ψ γ T Ψ K) : IsDirectedTube α ψ γ T Ψ where
  toIsOrbitTube := hΨ.isOrbitTube hα hJ
  isReebOrbit := hΨ.isReebOrbit
  exists_smul := hΨ.exists_smul

/-- **A motion in the direction of the frame** moves the orbit to one side. -/
theorem IsTubeChart.eventually_re_pos (hc : IsTubeChart γ Ψ ρ N κ η) (hα : IsContactForm o α)
    (hΨ : IsDirectedTube α ψ γ T Ψ) (hP : IsMotion P ψ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t, 0 < (η (P s (γ t))).re := by
  have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t, 0 < s → 0 < (η (P s (γ t))).re := by
    refine eventually_forall_orbit (p := fun s y => 0 < s → 0 < (η (P s y)).re) hΨ.isReebOrbit
      fun t => ?_
    obtain ⟨θ, rfl⟩ : ∃ θ, T * θ = t := ⟨t / T, mul_div_cancel₀ _ hΨ.isReebOrbit.1.ne'⟩
    obtain ⟨c, hc0, hcψ⟩ := hΨ.exists_smul θ
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η (γ (T * θ))
    have hL : L (Ends.modelDeriv Ψ (θ, 0) (0, 1)) = 1 := by
      have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) η (Ψ (θ, 0)) L := by
        rw [hΨ.map_zero]
        exact ((hc.contMDiffAt _).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => η (Ψ (θ, w))) 0
          (L.comp ((Ends.modelDeriv Ψ (θ, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) :=
        h1.comp (0 : ℂ) (((hΨ.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt).comp
          (0 : ℂ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ (0 : ℂ)).hasMFDerivAt)
      have h3 : (fun w : ℂ => η (Ψ (θ, w))) =ᶠ[𝓝 0] id := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc.pos] with w hw
        exact (hc.map_eq θ (mem_ball_zero_iff.1 hw)).2
      exact DFunLike.congr_fun (hasMFDerivAt_unique h2
        ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) (0 : ℂ)).congr_of_eventuallyEq h3)) (1 : ℂ)
    have hL' : L (ψ (γ (T * θ))) = (c⁻¹ : ℝ) := by
      have h1 : Ends.modelDeriv Ψ (θ, 0) (0, 1) =
          c • (show EuclideanSpace ℝ (Fin 3) from ψ (γ (T * θ))) := hcψ
      rw [h1, map_smul, real_smul] at hL
      rw [ofReal_inv]
      exact eq_inv_of_mul_eq_one_right hL
    -- the coordinate across the orbit of the moved points
    let F (q : ℝ × ℝ) : ℂ := η (P q.1 (γ q.2))
    have hη : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ η (P 0 (γ (T * θ))) := by
      rw [hP.map_zero]
      exact hc.contMDiffAt _
    have hF : HasStrictFDerivAt F (fderiv ℝ F (0, T * θ)) (0, T * θ) := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun q : ℝ × ℝ => P q.1 (γ q.2) :=
        hP.contMDiff.comp (contDiff_fst.contMDiff.prodMk
          ((contMDiff_trajectory hα hΨ.isReebOrbit.2.1).comp contDiff_snd.contMDiff))
      exact (hη.comp (0, T * θ) (h2 (0, T * θ))).contDiffAt.hasStrictFDerivAt (by simp)
    have hF1 : fderiv ℝ F (0, T * θ) (1, 0) = (c⁻¹ : ℝ) := by
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s => η (P s (γ (T * θ)))) 0
          (L.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight
            (show EuclideanSpace ℝ (Fin 3) from ψ (γ (T * θ))))) := by
        have h3 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) η (P 0 (γ (T * θ))) L := by
          rw [hP.map_zero]
          exact ((hc.contMDiffAt _).mdifferentiableAt (by simp)).hasMFDerivAt
        exact h3.comp (0 : ℝ) (hP.hasMFDerivAt (γ (T * θ)))
      have h3 := hF.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (T * θ))
      have h4 : fderiv ℝ F (0, T * θ) (1, 0) = L ((1 : ℝ) • ψ (γ (T * θ))) :=
        DFunLike.congr_fun (hasMFDerivAt_unique h3.hasMFDerivAt h2) (1 : ℝ)
      rwa [one_smul, hL'] at h4
    have h2 : Tendsto (fun q : ℝ × ℝ => (q, ((0 : ℝ), q.2))) (𝓝 (0, T * θ))
        (𝓝 ((0, T * θ), (0, T * θ))) := Continuous.tendsto (by fun_prop) (0, T * θ)
    filter_upwards [(hF.isLittleO.comp_tendsto h2).bound (half_pos (inv_pos.2 hc0))] with q hq hq0
    have h3 : q - (0, q.2) = q.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp)
    have h4 : F (0, q.2) = 0 := by
      simp only [F, hP.map_zero]
      exact (hc.map_orbit hΨ.map_zero hΨ.isReebOrbit.1 q.2).2
    have h5 : ‖q.1 • ((1 : ℝ), (0 : ℝ))‖ = q.1 := by
      rw [norm_smul, Real.norm_of_nonneg hq0.le]
      simp [Prod.norm_def]
    simp only [Function.comp_apply, h3, map_smul, hF1, h4, sub_zero, h5, real_smul] at hq
    have h6 := (abs_le.1 ((abs_re_le_norm _).trans hq)).1
    rw [sub_re, re_ofReal_mul, ofReal_re] at h6
    have h7 := mul_pos (inv_pos.2 hc0) hq0
    change 0 < (F q).re
    linarith
  filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s hs hs0 t using hs t hs0

/-- A motion keeps the points near the orbit near it for small times. -/
theorem IsTubeChart.eventually_mem (hc : IsTubeChart γ Ψ ρ N κ η) (hΨ : IsOrbitTube α γ T Ψ)
    (hT : 0 < T) (hP : IsMotion P ψ) {r : ℝ} (hr : 0 < r) : ∀ᶠ q : ℝ × ℂ in 𝓝 0, ∀ θ : ℝ,
      P q.1 (Ψ (θ, q.2)) ∈ N ∧ ‖η (P q.1 (Ψ (θ, q.2)))‖ < r := by
  refine Ends.eventually_forall_of_periodic (P := fun θ (q : ℝ × ℂ) =>
    P q.1 (Ψ (θ, q.2)) ∈ N ∧ ‖η (P q.1 (Ψ (θ, q.2)))‖ < r) (fun θ => ?_) fun q θ => ?_
  · have h1 : ContinuousAt (fun x : (ℝ × ℂ) × ℝ => P x.1.1 (Ψ (x.2, x.1.2))) (0, θ) :=
      (hP.contMDiff.continuous.comp (continuous_fst.fst.prodMk (hΨ.contMDiff.continuous.comp
        (continuous_snd.prodMk continuous_fst.snd)))).continuousAt
    have h2 : P 0 (Ψ (θ, 0)) = γ (T * θ) := by rw [hP.map_zero, hΨ.map_zero]
    have h3 : γ (T * θ) ∈ N := hc.range_subset (mem_range_self _)
    have h4 : ∀ᶠ y in 𝓝 (γ (T * θ)), y ∈ N ∧ ‖η y‖ < r := by
      refine (hc.isOpen.eventually_mem h3).and
        ((hc.continuousOn.continuousAt (hc.isOpen.mem_nhds h3)).norm.eventually_lt
          continuousAt_const ?_)
      rwa [(hc.map_orbit hΨ.map_zero hT _).2, norm_zero]
    exact h1.eventually (by rwa [← h2] at h4)
  · beta_reduce
    rw [hΨ.map_add_one]

/-- Far out two ends do not meet while one of them is pushed off the orbit. -/
theorem IsTubeChart.eventually_ne (hc : IsTubeChart γ Ψ ρ N κ η) (hΨ : IsOrbitTube α γ T Ψ)
    (hT : 0 < T) (hP : IsMotion P ψ) {ε : ℝ} {e : ℂ} (he : 0 < e.re)
    (hN : ∀ s ∈ Icc 0 ε, ∀ t, P s (γ t) ∈ N) (hε : ∀ s ∈ Ioc 0 ε, ∀ t, 0 < (η (P s (γ t))).re)
    (hε0 : 0 < ε) : ∀ᶠ q : ℂ × ℂ in 𝓝 0, ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1,
      q.1 ≠ η (P (t * ε) (Ψ (θ, q.2))) + (1 - t) * e := by
  refine Ends.eventually_forall_of_periodic (P := fun θ (q : ℂ × ℂ) => ∀ t ∈ Icc (0 : ℝ) 1,
    q.1 ≠ η (P (t * ε) (Ψ (θ, q.2))) + (1 - t) * e) (fun θ => ?_) fun q θ => ?_
  · refine isCompact_Icc.eventually_forall_of_forall_eventually (P := fun (x : (ℂ × ℂ) × ℝ) t =>
      x.1.1 ≠ η (P (t * ε) (Ψ (x.2, x.1.2))) + (1 - t) * e) fun t ht => ?_
    have htε : t * ε ∈ Icc 0 ε :=
      ⟨mul_nonneg ht.1 hε0.le, mul_le_of_le_one_left hε0.le ht.2⟩
    have h1 : Continuous fun x : ((ℂ × ℂ) × ℝ) × ℝ => P (x.2 * ε) (Ψ (x.1.2, x.1.1.2)) :=
      hP.contMDiff.continuous.comp ((continuous_snd.mul continuous_const).prodMk
        (hΨ.contMDiff.continuous.comp (continuous_fst.snd.prodMk continuous_fst.fst.snd)))
    have h2 : P (t * ε) (Ψ (θ, 0)) ∈ N := by
      rw [hΨ.map_zero]
      exact hN _ htε _
    have h3 : ContinuousAt (fun x : ((ℂ × ℂ) × ℝ) × ℝ =>
        η (P (x.2 * ε) (Ψ (x.1.2, x.1.1.2))) + (1 - x.2) * e) ((0, θ), t) :=
      ((hc.continuousOn.continuousAt (hc.isOpen.mem_nhds h2)).comp_of_eq h1.continuousAt rfl).add
        (by fun_prop)
    have h4 : ContinuousAt (fun x : ((ℂ × ℂ) × ℝ) × ℝ => x.1.1.1) ((0, θ), t) := by fun_prop
    refine (h4.ne_iff_eventually_ne h3).1 fun h5 => ?_
    have h6 : (0 : ℂ) = η (P (t * ε) (Ψ (θ, 0))) + (1 - t) * e := h5
    have h7 : 0 < (η (P (t * ε) (Ψ (θ, 0))) + (1 - t : ℝ) * e).re := by
      rw [add_re, re_ofReal_mul, hΨ.map_zero]
      obtain h8 | h8 := ht.1.eq_or_lt
      · rw [← h8, zero_mul, hP.map_zero, (hc.map_orbit hΨ.map_zero hT _).2]
        simpa
      · exact add_pos_of_pos_of_nonneg (hε _ ⟨mul_pos h8 hε0, htε.2⟩ _)
          (mul_nonneg (sub_nonneg.2 ht.2) he.le)
    rw [ofReal_sub, ofReal_one, ← h6, zero_re] at h7
    exact h7.false
  · beta_reduce
    rw [hΨ.map_add_one]

variable (Ψ κ η P) in
/-- The point `q` near the cylinder over an orbit, moved for the time `s` and then shifted by `e`
across the cylinder. -/
def pushedPoint (s : ℝ) (e : ℂ) (q : ℝ × M) : ℝ × M :=
  cylinderPoint Ψ (Real.exp q.1 * κ (P s q.2), η (P s q.2) + e)

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsTubeChart.pushedPoint_zero (hc : IsTubeChart γ Ψ ρ N κ η) {s : ℝ} {q : ℝ × M}
    (hq : P s q.2 ∈ N) : pushedPoint Ψ κ η P s 0 q = (q.1, P s q.2) := by
  rw [pushedPoint, add_zero]
  exact hc.cylinderPoint_eq hq _

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsTubeChart.fst_pushedPoint (hc : IsTubeChart γ Ψ ρ N κ η) {s : ℝ} {e : ℂ} {q : ℝ × M}
    (hq : P s q.2 ∈ N) : (pushedPoint Ψ κ η P s e q).1 = q.1 := by
  have h1 := congrArg Prod.fst (hc.pushedPoint_zero hq)
  exact h1

theorem IsTubeChart.continuousAt_pushedPoint (hc : IsTubeChart γ Ψ ρ N κ η)
    (hΨ : IsOrbitTube α γ T Ψ) (hP : IsMotion P ψ) {x : (ℝ × ℂ) × ℝ × M}
    (hx : P x.1.1 x.2.2 ∈ N) :
    ContinuousAt (fun x : (ℝ × ℂ) × ℝ × M => pushedPoint Ψ κ η P x.1.1 x.1.2 x.2) x := by
  have h1 : Continuous fun x : (ℝ × ℂ) × ℝ × M => P x.1.1 x.2.2 :=
    hP.contMDiff.continuous.comp (continuous_fst.fst.prodMk continuous_snd.snd)
  have h2 : ContinuousOn (fun x : (ℝ × ℂ) × ℝ × M => (Real.exp x.2.1 * κ (P x.1.1 x.2.2) : ℂ))
      {x | P x.1.1 x.2.2 ∈ N} :=
    (continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd.fst)).continuousOn.mul
      (hc.continuousOn_angle.comp h1.continuousOn fun x hx => hx)
  have h3 : ContinuousOn (fun x : (ℝ × ℂ) × ℝ × M => η (P x.1.1 x.2.2) + x.1.2)
      {x | P x.1.1 x.2.2 ∈ N} :=
    (hc.continuousOn.comp h1.continuousOn fun x hx => hx).add continuous_fst.snd.continuousOn
  exact (continuousOn_cylinderPoint hΨ.contMDiff hΨ.map_add_one (h2.prodMk h3) fun x hx =>
    mul_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne') (hc.ne_zero hx)).continuousAt
      ((hc.isOpen.preimage h1).mem_nhds hx)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The shift of a graph is the graph of the shifted braid. -/
theorem IsTubeChart.pushedPoint_tubePoint (hc : IsTubeChart γ Ψ ρ N κ η)
    (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) (hP : ∀ y, P 0 y = y) {b w : ℂ} (hw : ‖w‖ < ρ) (e : ℂ) :
    pushedPoint Ψ κ η P 0 e (tubePoint T Ψ σ (b, w)) = tubePoint T Ψ σ (b, w + e) := by
  obtain ⟨h1, h2⟩ := hc.map_eq ((σ : ℤ) * b.im) hw
  rw [pushedPoint, hP, tubePoint_eq_cylinderPoint hΨ b (w + e), tubePoint, h1, h2, ofReal_exp,
    ← exp_add]
  congr 3
  push_cast
  ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- A common point of a graph and a pushed surface. -/
theorem IsTubeChart.eq_of_tubePoint_eq (hc : IsTubeChart γ Ψ ρ N κ η)
    (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) {r : ℝ}
    (hinj : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < r}) {b w e : ℂ} {s : ℝ} {q : ℝ × M}
    (hw : ‖w‖ < r) (hq : P s q.2 ∈ N) (hη : ‖η (P s q.2) + e‖ < r)
    (h : tubePoint T Ψ σ (b, w) = pushedPoint Ψ κ η P s e q) :
    (σ : ℤ) * (T * b.re) = q.1 ∧ w = η (P s q.2) + e := by
  refine ⟨(congrArg Prod.fst h).trans (hc.fst_pushedPoint hq), ?_⟩
  rw [tubePoint_eq_cylinderPoint hΨ] at h
  exact congrArg Prod.snd (hinj ⟨exp_ne_zero _, hw⟩
    ⟨mul_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne') (hc.ne_zero hq), hη⟩ h)

end EmbeddedContact
