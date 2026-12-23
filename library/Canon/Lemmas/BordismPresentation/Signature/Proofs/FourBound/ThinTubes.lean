/-
Surgery tubes thinned away from their cores.
-/
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Manifold.RadialPush
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# Thin tubes with the same germs

The radial map of the plane with the profile which is the identity up to `δ / 4` and stays below
`δ` thins the tubes of a framed surgery: the thinned tubes agree with the old ones near the
cores, so they are tubes of a surgery with the same exterior map, and their closures lie in the
old tubes.

## Main results

* `BordismPresentation.Signature.exists_thin_gluing`.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace BordismPresentation.Signature

/-- The plane mapped radially into the disc of radius `δ`, fixed near the origin. -/
def discShrink (δ : ℝ) : ℂ → ℂ :=
  Manifold.radialAlong (fun w => ‖w‖) (SmoothReparam.shrink δ)

variable {δ : ℝ} (hδ : 0 < δ)
include hδ

/-- The norm of the image is the profile of the norm. -/
theorem norm_discShrink (w : ℂ) : ‖discShrink δ w‖ = SmoothReparam.shrink δ ‖w‖ :=
  Manifold.apply_radialAlong norm_nonneg (fun _ => norm_eq_zero.1)
    (fun s hs y => by rw [norm_smul, Real.norm_of_nonneg hs]) (SmoothReparam.shrink_zero hδ)
    (fun x hx => (SmoothReparam.shrink_zero hδ).symm.trans_lt
      (SmoothReparam.strictMono_shrink hδ hx)) w

/-- Near the origin nothing moves. -/
theorem discShrink_of_le {w : ℂ} (hw : ‖w‖ ≤ δ / 4) : discShrink δ w = w := by
  simp [discShrink, Manifold.radialAlong, SmoothReparam.shrink_of_le hδ hw]

/-- The thinning of the plane is smooth. -/
theorem contDiff_discShrink : ContDiff ℝ ∞ (discShrink δ) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith : (0 : ℝ) < δ / 4)] with u hu
    exact discShrink_of_le hδ (mem_ball_zero_iff.1 hu).le
  have hn : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖) w := contDiffAt_norm ℝ hw
  have hρn : ContDiffAt ℝ ∞ (fun u : ℂ => SmoothReparam.shrink δ ‖u‖) w :=
    ContDiffAt.comp w (SmoothReparam.contDiff_shrink δ).contDiffAt hn
  exact (contDiffAt_const.add ((hρn.sub hn).div hn (norm_ne_zero_iff.2 hw))).smul contDiffAt_id

/-- The image of the thinning is the set of points whose norm is a value of the profile. -/
theorem range_discShrink :
    range (discShrink δ) = {w : ℂ | ‖w‖ ∈ range (SmoothReparam.shrink δ)} := by
  refine Subset.antisymm (range_subset_iff.2 fun w => ⟨‖w‖, (norm_discShrink hδ w).symm⟩) ?_
  rintro w ⟨t, ht⟩
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, discShrink_of_le hδ (by rw [norm_zero]; linarith)⟩
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have ht0 : 0 < t := by
    by_contra! hle
    have := (SmoothReparam.strictMono_shrink hδ).monotone hle
    rw [SmoothReparam.shrink_zero hδ, ht] at this
    linarith
  refine ⟨(t / ‖w‖) • w, ?_⟩
  have hn : ‖(t / ‖w‖) • w‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos ht0 hw').le, div_mul_cancel₀ _ hw'.ne']
  rw [discShrink, Manifold.radialAlong, hn, ht, smul_smul]
  convert one_smul ℝ w using 2
  field_simp
  ring

/-- The thinning of the plane is an injective local diffeomorphism. -/
theorem isLocalDiffeomorph_discShrink :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (discShrink δ) ∧ Injective (discShrink δ) := by
  obtain ⟨hopen, ν, hν, hνρ⟩ := SmoothReparam.exists_contDiffOn_leftInverse
    (SmoothReparam.contDiff_shrink δ) (SmoothReparam.deriv_shrink_pos hδ)
  let R' : ℂ → ℂ := Manifold.radialAlong (fun w : ℂ => ‖w‖) ν
  have hpos : ∀ x, 0 < x → 0 < SmoothReparam.shrink δ x := fun x hx =>
    (SmoothReparam.shrink_zero hδ).symm.trans_lt (SmoothReparam.strictMono_shrink hδ hx)
  have hleft : ∀ w : ℂ, R' (discShrink δ w) = w := fun w =>
    Manifold.radialAlong_radialAlong (E := ℂ) (p := fun w : ℂ => ‖w‖) norm_nonneg
      (fun _ => norm_eq_zero.1) (fun s hs y => by rw [norm_smul, Real.norm_of_nonneg hs])
      (SmoothReparam.shrink_zero hδ) hpos hνρ w
  have hTo : IsOpen (range (discShrink δ)) := by
    rw [range_discShrink hδ]
    exact hopen.preimage continuous_norm
  have hinv : ∀ w ∈ range (discShrink δ), ContDiffAt ℝ ∞ R' w := by
    rintro _ ⟨v, rfl⟩
    rcases eq_or_ne v 0 with rfl | hv
    · rw [discShrink_of_le hδ (by rw [norm_zero]; linarith)]
      refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith : (0 : ℝ) < δ / 4)] with u hu
      have h := hleft u
      rwa [discShrink_of_le hδ (mem_ball_zero_iff.1 hu).le] at h
    have hne : discShrink δ v ≠ 0 := by
      rw [← norm_pos_iff, norm_discShrink hδ]
      exact hpos _ (norm_pos_iff.2 hv)
    have hn : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖) (discShrink δ v) := contDiffAt_norm ℝ hne
    have hνn : ContDiffAt ℝ ∞ (fun u : ℂ => ν ‖u‖) (discShrink δ v) :=
      ContDiffAt.comp _ (hν.contDiffAt (hopen.mem_nhds ⟨‖v‖, (norm_discShrink hδ v).symm⟩)) hn
    exact (contDiffAt_const.add ((hνn.sub hn).div hn (norm_ne_zero_iff.2 hne))).smul
      contDiffAt_id
  let Ψ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toPartialEquiv :=
        { toFun := discShrink δ
          invFun := R'
          source := univ
          target := range (discShrink δ)
          map_source' := fun w _ => mem_range_self w
          map_target' := fun _ _ => mem_univ _
          left_inv' := fun w _ => hleft w
          right_inv' := by
            rintro _ ⟨v, rfl⟩
            rw [hleft] }
      open_source := isOpen_univ
      open_target := hTo
      contMDiffOn_toFun := (contDiff_discShrink hδ).contMDiff.contMDiffOn
      contMDiffOn_invFun := ContDiffOn.contMDiffOn fun w hw => (hinv w hw).contDiffWithinAt }
  exact ⟨fun w => ⟨Ψ, mem_univ w, fun _ _ => rfl⟩, LeftInverse.injective hleft⟩

omit hδ

attribute [local instance] finrank_real_complex_fact'

open Canon in
open Canon.UnknotTube (V) in
/-- **Surgery on thinned tubes**: with the same exterior map, tubes with the same germs whose
closures lie in the old tubes of radius `δ`. -/
theorem exists_thin_gluing {N N' : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace V N]
    [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace V N'] [IsManifold (𝓡 3) ∞ N']
    {ι : Type} {o : ManifoldOrientation (𝓡 3) N} {o' : ManifoldOrientation (𝓡 3) N'}
    {τ : ι → Circle × ℂ → N} {σ : ι → Circle × ℂ → N'} {ψ : N → N'}
    (g : IsFramedSurgeryGluing o o' τ σ ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ' σ', IsFramedSurgeryGluing o o' τ' σ' ψ ∧
      (∀ i (q : Circle × ℂ), ‖q.2‖ < δ / 4 → τ' i q = τ i q) ∧
      ∀ i, closure (range (τ' i)) ⊆ τ i '' {q | ‖q.2‖ ≤ δ} := by
  obtain ⟨hR, hRi⟩ := isLocalDiffeomorph_discShrink hδ
  let G : Circle × ℂ → Circle × ℂ := fun q => (q.1, discShrink δ q.2)
  have hG : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ G := fun q =>
    SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _) (hR _)
  have hGi : Injective G := fun p q e =>
    Prod.ext (congrArg Prod.fst e :) (hRi (congrArg Prod.snd e :))
  let L : V → V := fun v =>
    !₂[v 0, (discShrink δ ⟨v 1, v 2⟩).re, (discShrink δ ⟨v 1, v 2⟩).im]
  have hL : ∀ v, G (solidTorusCoord v) = solidTorusCoord (L v) := fun v =>
    Prod.ext (by simp [G, L, solidTorusCoord]) (by simp [G, L, solidTorusCoord])
  have hd : HasFDerivAt L (ContinuousLinearMap.id ℝ V) 0 := by
    refine (hasFDerivAt_id (0 : V)).congr_of_eventuallyEq ?_
    have h0 : Continuous fun v : V => (solidTorusCoord v).2 :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.prodMk
          (EuclideanSpace.proj (2 : Fin 3)).continuous)
    filter_upwards [(isOpen_lt h0.norm continuous_const).mem_nhds
      (show ‖(solidTorusCoord (0 : V)).2‖ < δ / 4 by
        rw [show (solidTorusCoord (0 : V)).2 = 0 by apply Complex.ext <;> simp [solidTorusCoord],
          norm_zero]
        linarith)] with v hv
    have he : discShrink δ ⟨v 1, v 2⟩ = ⟨v 1, v 2⟩ := discShrink_of_le hδ (le_of_lt hv)
    ext i
    fin_cases i <;> simp [L, he]
  have hl : IsFramedLinkTubes o fun i => τ i ∘ G :=
    { tube := fun i => SlamDunk.isOrientedTube_comp (g.link.tube i) hG hGi hL hd (by simp)
      disjoint := fun i j hij =>
        (g.link.disjoint hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
      finite := g.link.finite }
  have hgerm : ∀ i (q : Circle × ℂ), ‖q.2‖ < δ / 4 → (τ i ∘ G) q = τ i q := fun i q hq =>
    congrArg (τ i) (Prod.ext rfl (discShrink_of_le hδ hq.le))
  obtain ⟨σ', hσ'⟩ := g.of_germ hl (δ := fun _ => δ / 4) (fun _ => by linarith) hgerm
  refine ⟨_, σ', hσ', hgerm, fun i => ?_⟩
  have hK : IsCompact ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) δ) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  refine (closure_minimal ?_
    (hK.image (g.link.tube i).isOpenEmbedding.continuous).isClosed).trans ?_
  · rintro _ ⟨q, rfl⟩
    exact mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2
      ((norm_discShrink hδ q.2).trans_le (SmoothReparam.shrink_lt hδ _).le)⟩
  · exact image_mono fun q hq => mem_closedBall_zero_iff.1 hq.2

end BordismPresentation.Signature

end
