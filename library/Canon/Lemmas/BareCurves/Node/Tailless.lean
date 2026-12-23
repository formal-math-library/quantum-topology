/-
Surfaces without tails have complex tangent planes.
-/
import Canon.Lemmas.BareCurves.Node.FlatPlanes
import Canon.Lemmas.BareCurves.Node.SheetSeries

/-!
# Surfaces without tails

A surface that is holomorphic with tails is holomorphic if its tails are zero.

## Main result

* `BareCurves.IsTailed.hasComplexPlaneAt_of_zero`
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

open Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S} {u : S → X} {ε : Fin n → ℂ}

theorem HasSheets.convex (h : HasSheets J' i t₀ u φ U Ω κ) : Convex ℝ Ω := by
  rcases h.domain with rfl | rfl
  · rw [halfDisc_eq]
    exact (convex_halfSpace_im_ge 0).inter (convex_ball 0 2)
  · exact convex_ball 0 2

theorem HasSheets.nonempty_interior (h : HasSheets J' i t₀ u φ U Ω κ) :
    (interior Ω ∩ ball 0 1).Nonempty := by
  refine ⟨Complex.I / 2, ?_, by simp; norm_num⟩
  rcases h.domain with rfl | rfl
  · rw [interior_halfDisc]
    refine ⟨by simp, by simp; norm_num⟩
  · rw [isOpen_ball.interior_eq]
    simp
    norm_num

/-- Over the disc a surface without tails is holomorphic, also at the boundary. -/
private theorem IsTailed.exists_eq_smul (h : HasSheets J' i t₀ u φ U Ω κ) {w : S → X} {t : ℝ}
    (hT : IsTailed J' i φ U Ω κ ε (t, 0, 0) w) (k : Fin n) {a : ℂ} (ha : a ∈ Ω)
    (ha' : ‖a‖ < 15 / 8) {L : ℂ →L[ℝ] Fin 3 → ℂ}
    (hL : HasFDerivWithinAt (fun a => φ t (w (κ k a))) L Ω a) : ∀ z, L z = z • L 1 := by
  set f : ℂ → Fin 3 → ℂ := fun a => φ t (w (κ k a))
  set Ω' := Ω ∩ ball 0 (15 / 8) with hΩ'
  have hf : ContDiffOn ℝ ∞ f Ω' :=
    (h.contDiffOn_sheet (O := {(t, 0, 0)}) (w := fun _ => w)
      (hT.contMDiff.comp contMDiff_snd).contMDiffOn (fun e he => he ▸ hT) k).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun a ha => ⟨rfl, ha⟩
  have hc : Convex ℝ Ω' := h.convex.inter (convex_ball 0 _)
  have hi : interior Ω' = interior Ω ∩ ball 0 (15 / 8) := by
    rw [hΩ', interior_inter, isOpen_ball.interior_eq]
  have hn : (interior Ω').Nonempty := by
    rw [hi]
    exact h.nonempty_interior.mono (inter_subset_inter_right _ (ball_subset_ball (by norm_num)))
  have hu := uniqueDiffOn_convex hc hn
  have hG := hf.continuousOn_fderivWithin hu (by simp)
  have hd : ∀ a ∈ interior Ω', DifferentiableAt ℂ f a := fun a ha => by
    rw [hi] at ha
    by_cases ha2 : ‖a‖ ^ 2 < 2
    · exact (hT.differentiableOn_inner k).differentiableAt ((isOpen_interior.inter
        (isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨ha.1, ha2⟩)
    · have h1 := (hT.differentiableOn_outer k).differentiableAt ((isOpen_interior.inter
        ((isOpen_lt continuous_const continuous_norm).and
          (isOpen_lt continuous_norm continuous_const))).mem_nhds
            ⟨ha.1, ?_, mem_ball_zero_iff.1 ha.2⟩)
      · have h2 : cutTail (ε k) (0, 0) = 0 := by
          funext a
          simp [cutTail, outer]
        rw [h2] at h1
        simpa using h1
      · by_contra! h3
        nlinarith [norm_nonneg a]
  have h1 : EqOn (fun a => fderivWithin ℝ f Ω' a Complex.I)
      (fun a => Complex.I • fderivWithin ℝ f Ω' a 1) Ω' := by
    refine EqOn.of_subset_closure (s := interior Ω') (fun a ha => ?_)
      (hG.clm_apply continuousOn_const) ((continuous_const_smul Complex.I).comp_continuousOn
        (hG.clm_apply continuousOn_const)) interior_subset (subset_closure.trans_eq
        (hc.closure_interior_eq_closure_of_nonempty_interior hn).symm)
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ha),
      (hd a ha).fderiv_restrictScalars ℝ]
    change fderiv ℂ f a Complex.I = Complex.I • fderiv ℂ f a 1
    rw [← map_smul, smul_eq_mul, mul_one]
  have ha2 : a ∈ Ω' := ⟨ha, mem_ball_zero_iff.2 ha'⟩
  have h2 : fderivWithin ℝ f Ω' a = L := (hL.mono inter_subset_left).fderivWithin (hu a ha2)
  have h3 := h1 ha2
  simp only [h2] at h3
  intro z
  have h4 : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  nth_rw 1 [h4]
  rw [map_add, map_smul, map_smul, h3]
  nth_rw 3 [← Complex.re_add_im z]
  rw [add_smul, mul_smul]
  simp

/-- The derivative of a sheet in the flat chart. -/
private theorem HasSheets.exists_hasFDerivWithinAt (h : HasSheets J' i t₀ u φ U Ω κ) {v : S → X}
    {t : ℝ} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v) {k : Fin n} {a : ℂ} (ha : a ∈ Ω)
    (hU : (t, v (κ k a)) ∈ U) : ∃ L : ℂ →L[ℝ] Fin 3 → ℂ,
      HasFDerivWithinAt (fun a => φ t (v (κ k a))) L Ω a ∧ ∀ z : ℂ, L z =
        (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (v (κ k a))
          (curveDeriv (E := E) v (κ k a) (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a z))) := by
  have h1 := (((h.contMDiffOn k).mdifferentiableOn (by simp)) a ha).hasMFDerivWithinAt
  have h2 := (hv.mdifferentiable (by simp) (κ k a)).hasMFDerivAt
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (v (κ k a)) :=
    ((h.isFlatChart.contMDiffOn.contMDiffAt (h.isFlatChart.isOpen.mem_nhds hU)).comp (v (κ k a))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  exact ⟨_, (h3.hasMFDerivAt.comp_hasMFDerivWithinAt a
    (h2.comp_hasMFDerivWithinAt a h1)).hasFDerivWithinAt, fun z => rfl⟩

/-- **Surfaces without tails** have complex tangent planes. -/
theorem IsTailed.hasComplexPlaneAt_of_zero (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hu' : ∀ p, HasComplexPlaneAt (J' t₀) u p) {w : S → X}
    {t : ℝ} (hT : IsTailed J' i φ U Ω κ ε (t, 0, 0) w) (p : S) : HasComplexPlaneAt (J' t) w p := by
  by_cases hp : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a
  · exact hT.hasComplexPlaneAt p hp
  push Not at hp
  obtain ⟨k, a, ha, ha', rfl⟩ := hp
  have ha2 : ‖a‖ < 15 / 8 := ha'.trans_lt (by norm_num)
  obtain ⟨L₁, h1, hL₁⟩ := h.exists_hasFDerivWithinAt hu ha (h.mem k a ha).1
  obtain ⟨L₂, h2, hL₂⟩ := h.exists_hasFDerivWithinAt hT.contMDiff ha (hT.mem k a ha ha2)
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a
  have hΩ : UniqueDiffWithinAt ℝ Ω a :=
    uniqueDiffOn_convex h.convex (h.nonempty_interior.mono inter_subset_left) a ha
  have h3 {f : ℂ → Fin 3 → ℂ} {L : ℂ →L[ℝ] Fin 3 → ℂ} (hf : HasFDerivWithinAt f L Ω a)
      (h0 : ∀ b ∈ Ω, ‖b‖ < 15 / 8 → f b 0 = b) (z : ℂ) : L z 0 = z := by
    have h5 : id =ᶠ[𝓝[Ω] a] fun b => f b 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha2))] with b hb hb' using
          (h0 b hb (mem_ball_zero_iff.1 hb')).symm
    have h4 := (hasFDerivWithinAt_pi'.1 hf 0).congr_of_eventuallyEq h5 (h0 a ha ha2).symm
    exact (DFunLike.congr_fun (hΩ.eq h4 (hasFDerivWithinAt_id a Ω)) z :)
  have h4 := h3 h1 fun b hb _ => h.apply_zero k b hb
  have h5 := h3 h2 fun b hb hb' => hT.apply_zero k b hb hb'
  have hD : Function.Injective D := fun z z' hz => by
    rw [← h4 z, ← h4 z', hL₁, hL₁]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E)
      𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u (κ k a)) (curveDeriv (E := E) u (κ k a) v)) 0) hz
  have hD' : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by simp)).1 hD
  let B := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hD)
    (LinearMap.range_eq_top.2 hD')
  have hB (v) : D (B.symm v) = v := B.apply_symm_apply v
  have h6 := hT.exists_eq_smul h k ha ha2 h2
  let A : ℂ →L[ℝ] ℂ := (B.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
    (planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
  have hA (v) : A (planeEquiv v) = B.symm v := congrArg B.symm (planeEquiv.symm_apply_apply v)
  have h7 (v) : L₁ (B.symm v) = (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀)
      (u (κ k a)) (curveDeriv (E := E) u (κ k a) v)) := by
    rw [hL₁]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E)
      𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u (κ k a)) (curveDeriv (E := E) u (κ k a) v))) (hB v)
  have h8 (v) : L₂ (B.symm v) = (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t)
      (w (κ k a)) (curveDeriv (E := E) w (κ k a) v)) := by
    rw [hL₂]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E)
      𝓘(ℝ, Fin 3 → ℂ) (φ t) (w (κ k a)) (curveDeriv (E := E) w (κ k a) v))) (hB v)
  refine h.isFlatChart.hasComplexPlaneAt (hT.mem k a ha ha2) (A := A) ?_ (c := L₂ 1) ?_
    (fun v => ?_)
  · refine h.isFlatChart.det_pos (h.mem k a ha).1 (hu' _) (j := 0) ?_ fun v => ?_
    · intro h0
      have h9 := congrArg D ((hA (D 1)).symm.trans (DFunLike.congr_fun h0 (planeEquiv (D 1))))
      rw [hB, zero_apply, map_zero] at h9
      exact one_ne_zero (hD (h9.trans (map_zero D).symm))
    · rw [← h7, h4, hA]
  · intro h0
    have h9 := h5 1
    rw [h0] at h9
    exact zero_ne_one h9
  · rw [← h8, h6, hA]

end BareCurves
