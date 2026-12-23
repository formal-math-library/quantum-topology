/-
Moves of four-space which keep a plane: pushes along it and prescribed germs at a point of it.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.Surface.PlaneIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic

/-!
# Supported moves which keep a plane

In `ℂ × ℂ` the plane `ℂ × 0` is kept by two kinds of supported families.  A path in the plane is
followed by a push supported in any neighbourhood of the plane set in which it runs.  A germ at a
point of the plane which keeps the plane, and preserves the orientations of the plane and of its
normal, is the last stage of a family supported as near the point as wished.

## Main results

* `DiscEmbedding.exists_planePush`: the pushes.
* `DiscEmbedding.exists_planeGerm`: the germs.
-/

open Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- Two points of a connected open set of the plane are exchanged by a family supported in any
neighbourhood of it in `ℂ × ℂ` which only moves points along the plane. -/
theorem exists_planePush {O : Set (ℂ × ℂ)} (hO : IsOpen O) {N : Set ℂ} (hN : IsOpen N)
    (hNc : IsPreconnected N) (hNO : ∀ y ∈ N, (y, (0 : ℂ)) ∈ O) {a b : ℂ} (ha : a ∈ N)
    (hb : b ∈ N) :
    ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, Manifold.IsSupportedFamily O Θ ∧ (∀ t x, (Θ t x).2 = x.2) ∧
      Θ 1 (a, 0) = (b, 0) := by
  obtain ⟨P, hP, hab⟩ := Manifold.exists_isSupportedFamily_apply_eq hN hNc ha hb
  obtain ⟨h1, h2, ⟨P', h3, h4⟩, C, hC, hCN, hid⟩ := hP
  obtain ⟨u, v, -, hv, hCu, h0v, huv⟩ := generalized_tube_lemma hC (isCompact_singleton (x := (0 : ℂ)))
    hO (fun x hx => by
      obtain ⟨hx1, hx2⟩ := hx
      rw [show x = (x.1, (0 : ℂ)) from Prod.ext rfl hx2]
      exact hNO _ (hCN hx1))
  obtain ⟨δ, hδ, hδv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (h0v rfl))
  let χ : ContDiffBump (0 : ℂ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hsm : ∀ {Q : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (uncurry Q) →
      ContDiff ℝ ∞ (uncurry fun t (x : ℂ × ℂ) => (Q (t * χ x.2) x.1, x.2)) := fun {Q} hQ =>
    (hQ.comp ((contDiff_fst.mul (χ.contDiff.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  refine ⟨fun t x => (P (t * χ x.2) x.1, x.2), ⟨hsm h1, fun x => by simp [h2],
    ⟨fun t x => (P' (t * χ x.2) x.1, x.2), hsm h3, fun t x => ?_⟩,
    C ×ˢ closedBall 0 δ, hC.prod (isCompact_closedBall 0 δ),
    (prod_mono hCu hδv).trans huv, fun t x hx => ?_⟩, fun t x => rfl, ?_⟩
  · simp [(h4 _ x.1).1, (h4 _ x.1).2]
  · by_cases hx1 : x.1 ∈ C
    · have hx2 : δ ≤ dist x.2 0 := le_of_lt (not_le.1 fun h => hx ⟨hx1, h⟩)
      simp [χ.zero_of_le_dist hx2, h2]
    · simp [hid _ _ hx1]
  · have : χ 0 = 1 := χ.one_of_mem_closedBall (mem_closedBall_self (half_pos hδ).le)
    simp [this, hab]

/-- **Germs which keep a plane extend.**  A germ at a point of `ℂ × 0` which fixes it, keeps the
plane and has positive determinant along and across it is the last stage of a family supported in
a given neighbourhood of the point whose stages keep the plane. -/
theorem exists_planeGerm {ψ : ℂ × ℂ → ℂ × ℂ} {c : ℂ × ℂ} (hc : c.2 = 0)
    (hψ : ∀ᶠ x in 𝓝 c, ContDiffAt ℝ ∞ ψ x) (hψc : ψ c = c)
    (hplane : ∀ᶠ y in 𝓝 c.1, (ψ (y, 0)).2 = 0)
    (hp : 0 < ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      ((fderiv ℝ ψ c).comp (ContinuousLinearMap.inl ℝ ℂ ℂ))).det)
    (hr : 0 < ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      ((fderiv ℝ ψ c).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))).det)
    {O : Set (ℂ × ℂ)} (hO : IsOpen O) (hcO : c ∈ O) :
    ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t x, (Θ t x).2 = 0 ↔ x.2 = 0) ∧ ∀ᶠ x in 𝓝 c, Θ 1 x = ψ x := by
  have hc' : c = (c.1, 0) := Prod.ext rfl hc
  set D := fderiv ℝ ψ c with hDdef
  have hDd : HasFDerivAt ψ D c := (hψ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  -- the differential keeps the plane
  have hD2 : ∀ x, (D (x, 0)).2 = 0 := fun x => by
    have h1 : HasFDerivAt (fun y : ℂ => (ψ (y, 0)).2) ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))) c.1 :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp c.1
        ((hc' ▸ hDd : HasFDerivAt ψ D (c.1, 0)).comp c.1
          (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt)
    have h0 := h1.unique ((hasFDerivAt_const (0 : ℂ) c.1).congr_of_eventuallyEq hplane)
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A x) h0
  set p := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) with hp'
  set q := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) with hq'
  set r := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) with hr'
  have hDxy : ∀ x : ℂ × ℂ, D x = (p x.1 + q x.2, r x.2) := fun x => by
    conv_lhs => rw [show x = (x.1, 0) + (0, x.2) by simp, map_add]
    exact Prod.ext rfl (by simp [hr', hD2])
  obtain ⟨P', hPd', hPc', hP0', hP1'⟩ := Surface.Plane.exists_linear_family p hp
  obtain ⟨Q', hQd', hQc', hQ0', hQ1'⟩ := Surface.Plane.exists_linear_family r hr
  let P : ℝ → ℂ →L[ℝ] ℂ := fun s => P' (1 - s)
  let Q : ℝ → ℂ →L[ℝ] ℂ := fun s => Q' (1 - s)
  have hPd : ∀ s, (P s).det ≠ 0 := fun s => (hPd' _).ne'
  have hQd : ∀ s, (Q s).det ≠ 0 := fun s => (hQd' _).ne'
  set τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  -- the linear path
  let L : ℝ → ℂ × ℂ → ℂ × ℂ := fun s x => (P s x.1 + τ s • q x.2, Q s x.2)
  have hLc : ContDiff ℝ ∞ (uncurry L) :=
    ((hPc'.comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd))).add
      ((hτ.comp contDiff_fst).smul (q.contDiff.comp (contDiff_snd.comp contDiff_snd)))).prodMk
        (hQc'.comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)))
  have hinj : ∀ A : ℂ →L[ℝ] ℂ, A.det ≠ 0 → Injective A := fun A hA =>
    (LinearMap.equivOfDetNeZero (A : ℂ →ₗ[ℝ] ℂ) hA).injective
  let Ls : ℝ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun s =>
    ((P s).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      τ s • q.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
        ((Q s).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hLs : ∀ s x, Ls s x = L s x := fun s x => rfl
  have hLbij : ∀ s, Bijective (Ls s) := fun s => by
    have hi : Injective (Ls s) := (injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hx
      have h2 : x.2 = 0 := hinj _ (hQd s) (e2.trans (map_zero _).symm)
      have h1 : P s x.1 = 0 := by simpa [Ls, h2] using e1
      exact Prod.ext (hinj _ (hPd s) (h1.trans (map_zero _).symm)) h2
    exact ⟨hi, (LinearMap.injective_iff_surjective (K := ℝ)
      (f := (Ls s : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hi⟩
  have hL0 : ∀ x, L 0 x = x := fun x => by
    simp [L, P, Q, τ, hP1', hQ1', Real.smoothTransition.zero]
  have hL1 : ∀ x, L 1 x = D x := fun x => by
    simp [L, P, Q, τ, hP0', hQ0', Real.smoothTransition.one, hDxy]
  -- the non-linear part
  let De : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
    (LinearEquiv.ofBijective (Ls 1 : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) (hLbij 1)).toContinuousLinearEquiv
  have hDe : ∀ x, De x = D x := fun x => hL1 x
  set u : ℂ × ℂ → ℂ × ℂ := fun y => De.symm (ψ y - c) - (y - c) with hu
  have hus : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ u y := hψ.mono fun y hy =>
    (De.symm.contDiff.contDiffAt.comp y (hy.sub contDiffAt_const)).sub
      (contDiffAt_id.sub contDiffAt_const)
  have hud : HasFDerivAt u (0 : ℂ × ℂ →L[ℝ] ℂ × ℂ) c := by
    refine ((De.symm.hasFDerivAt.comp c (hDd.sub_const c)).sub
      ((hasFDerivAt_id c).sub_const c)).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [← hDe x]
  have huc : u c = 0 := by simp [u, hψc]
  have hsmall : ∀ᶠ y in 𝓝 c, ‖fderiv ℝ u y‖ < 1 / 2 := by
    have hcont := (hus.self_of_nhds.continuousAt_fderiv (by simp)).norm
    refine hcont.eventually_lt continuousAt_const ?_
    rw [hud.fderiv, norm_zero]
    norm_num
  have hpl : ∀ᶠ y in 𝓝 c, (u (y.1, 0)).2 = 0 := by
    have h := (continuous_fst.tendsto c).eventually hplane
    filter_upwards [h] with y hy
    have h2 : (De.symm (ψ (y.1, 0) - c)).2 = 0 := by
      have he : D (De.symm (ψ (y.1, 0) - c)) = ψ (y.1, 0) - c := by
        rw [← hDe, De.apply_symm_apply]
      refine hinj r hr.ne' ?_
      rw [map_zero]
      have := congrArg Prod.snd (hDxy (De.symm (ψ (y.1, 0) - c)))
      rw [he] at this
      simpa [hy, hc] using this.symm
    rw [show u (y.1, 0) = De.symm (ψ (y.1, 0) - c) - ((y.1, 0) - c) from rfl, Prod.snd_sub, h2]
    simp [hc]
  obtain ⟨δ, hδ, hW⟩ := Metric.eventually_nhds_iff_ball.1 (hus.and (hsmall.and hpl))
  let f : ℝ → ℂ × ℂ → ℂ × ℂ := fun s y => c + L s ((y - c) + τ s • u y)
  have hfc : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ ball c δ) := by
    have hu' : ContDiffOn ℝ ∞ (fun z : ℝ × (ℂ × ℂ) => u z.2) (univ ×ˢ ball c δ) := fun z hz =>
      ((hW z.2 hz.2).1.comp z contDiffAt_snd).contDiffWithinAt
    exact contDiffOn_const.add (hLc.comp_contDiffOn (contDiffOn_fst.prodMk
      (((contDiff_snd.sub contDiff_const).contDiffOn).add
        ((hτ.comp contDiff_fst).contDiffOn.smul hu'))))
  have hf0 : ∀ y ∈ ball c δ, f 0 y = y := fun y _ => by
    simp [f, hL0, τ, Real.smoothTransition.zero]
  have hkeep : ∀ s, ∀ y ∈ ball c δ,
      (f s y ∈ LinearMap.ker (LinearMap.snd ℝ ℂ ℂ) ↔ y ∈ LinearMap.ker (LinearMap.snd ℝ ℂ ℂ)) := by
    intro s y hy
    simp only [LinearMap.mem_ker, LinearMap.snd_apply]
    have hy0 : (y.1, (0 : ℂ)) ∈ ball c δ := by
      rw [mem_ball, dist_eq_norm, Prod.norm_def] at hy ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, hc, sub_zero, norm_zero] at hy ⊢
      exact lt_of_le_of_lt (max_le (le_max_left _ _) ((norm_nonneg _).trans (le_max_right _ _))) hy
    have hb : ‖(u y).2‖ ≤ 1 / 2 * ‖y.2‖ := by
      have h := (convex_ball c δ).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hW z hz).1.differentiableAt (by simp)) (fun z hz => (hW z hz).2.1.le) hy0 hy
      have h' : ‖y - (y.1, 0)‖ = ‖y.2‖ := by simp [Prod.norm_def]
      rw [h'] at h
      refine le_trans ?_ h
      rw [show (u y).2 = (u y - u (y.1, 0)).2 by simp [(hW y hy).2.2]]
      exact norm_snd_le _
    have hf2 : (f s y).2 = Q s (y.2 + τ s • (u y).2) := by simp [f, L, hc]
    rw [hf2]
    constructor
    · intro h
      have h' : y.2 + τ s • (u y).2 = 0 := hinj _ (hQd s) (h.trans (map_zero _).symm)
      have : ‖y.2‖ ≤ 1 / 2 * ‖y.2‖ := by
        calc ‖y.2‖ = ‖τ s • (u y).2‖ := by rw [eq_neg_of_add_eq_zero_left h', norm_neg]
          _ ≤ 1 * ‖(u y).2‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
            exact mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one s) (norm_nonneg _)
          _ ≤ 1 / 2 * ‖y.2‖ := by rw [one_mul]; exact hb
      exact norm_le_zero_iff.1 (by linarith)
    · intro h
      have : (u y).2 = 0 := norm_le_zero_iff.1 (by simpa [h] using hb)
      simp [h, this]
  have hfd : ∀ s, HasFDerivAt (f s) (Ls s) c := fun s => by
    have h1 : HasFDerivAt (fun y => (y - c) + τ s • u y)
        (ContinuousLinearMap.id ℝ (ℂ × ℂ)) c := by
      simpa [Pi.add_def, Pi.smul_def] using
        ((hasFDerivAt_id c).sub_const c).fun_add (hud.fun_const_smul (τ s))
    simpa [f, hLs] using ((Ls s).hasFDerivAt.comp c h1).const_add c
  obtain ⟨Θ, σ, hΘ, -, hA, -, -, hσ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (isCompact_singleton (x := c)) isOpen_ball
      (singleton_subset_iff.2 (mem_ball_self hδ)) hfc hf0 hO isOpen_empty
      (fun s y hy => hy.1.elim) (fun s _ => injOn_singleton _ _)
      (fun s _ y hy => by rw [hy, (hfd s).fderiv]; exact hLbij s)
      (fun s _ y hy => Or.inl (by
        rw [hy]; simpa [f, huc, ← hLs] using hcO))
  refine ⟨Θ, hΘ, fun t x => by simpa using hA _ (fun s _ y hy => hkeep s y hy) t x, ?_⟩
  rw [nhdsSet_singleton] at hag
  filter_upwards [hag] with y hy
  rw [hy 1, hσ1]
  simp only [f, τ, Real.smoothTransition.one, one_smul, u, add_sub_cancel, hL1, ← hDe,
    De.apply_symm_apply]

end DiscEmbedding
