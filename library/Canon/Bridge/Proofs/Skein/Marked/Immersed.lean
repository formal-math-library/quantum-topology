/-
A band moved, with its ends fixed, to one whose core has immersed shadow.
-/
import Canon.Bridge.Proofs.Skein.Marked.Normals
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.GeneralPosition
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.EndZone
import Canon.Other.Proofs.Lemmas.Skein.UprightArc.Family

/-!
# Bands with cores of immersed shadow

Diffeomorphisms of the surface which fix a neighbourhood of the boundary and depend quadratically
on the height move a band with horizontal ends and transversal entry, keeping its ends.  Where
the shadow of a curve on the band is singular its height moves, so almost all coefficients give
it an immersed shadow.

## Main results

* `Skein.MarkedBridge.exists_immersed_deformation`: the moved bands.
-/

noncomputable section

open Set Filter Function MeasureTheory Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {g : ℝ × ℝ → F × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A band moved by a layered map is a band. -/
theorem IsRectBand.layerMap (hg : IsRectBand (𝓡∂ 2) g) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {Φ : P → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (hΦ : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : P × F => Φ p.1 p.2)
    {ρ : ℝ → P} (hρ : ContDiff ℝ ∞ ρ) : IsRectBand (𝓡∂ 2) (layerMap Φ ρ ∘ g) where
  smooth := (contMDiff_layerMap hΦ hρ).comp_contMDiffOn hg.smooth
  immersion p hp := by
    rw [mfderiv_comp_mfderivWithin p ((contMDiff_layerMap hΦ hρ).mdifferentiableAt (by simp))
      (hg.smooth.mdifferentiableOn (by simp) p hp) (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt]
    exact (injective_mfderiv_layerMap hΦ hρ (g p)).comp (hg.immersion p hp)
  injOn p hp q hq e := hg.injOn hp hq (injective_layerMap e)
  boundary_iff p hp := by
    rw [← hg.boundary_iff p hp, TangleStack.mem_boundary_prod_real_iff,
      TangleStack.mem_boundary_prod_real_iff]
    exact isBoundaryPoint_diffeomorph _ _

variable [T2Space F] [CompactSpace F]

/-- **A band is moved, with its ends fixed and nothing changed near them, to a band whose core
has immersed shadow.** -/
theorem exists_immersed_deformation (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσm : MapsTo σ (Icc 0 1) (Icc (-1) 1)) :
    ∃ G : ℝ → ℝ × ℝ → F × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun p : ℝ × ℝ × ℝ => G p.1 p.2)
        (univ ×ˢ bandRect) ∧
      (∀ u, IsRectBand (𝓡∂ 2) (G u)) ∧ (∀ p, G 0 p = g p) ∧
      (∀ u, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u =ᶠ[𝓝[bandRect] p] g) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, shadowVelocity (fun u => (G 1 (u, σ u)).1) t ≠ 0 := by
  classical
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  set line : ℝ → ℝ × ℝ := fun t => (t, σ t)
  have hl : ContDiff ℝ ∞ line := contDiff_id.prodMk hσ
  have hm : MapsTo line (Icc 0 1) bandRect := fun t ht => ⟨ht, hσm ht⟩
  set x : ℝ → F := fun t => (g (line t)).1
  set h : ℝ → ℝ := fun t => (g (line t)).2
  have hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => g (line t)) (Icc 0 1) :=
    hg.smooth.comp hl.contMDiff.contMDiffOn hm
  have hx : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1) := contMDiff_fst.comp_contMDiffOn hγ
  have hhs : ContDiffOn ℝ ∞ h (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hγ)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin line (Icc 0 1) t = (1, deriv σ t) := fun t ht =>
    (((hasDerivAt_id t).prodMk ((hσ.differentiable (by simp)) t).hasDerivAt).hasDerivWithinAt
      ).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, ((shadowVelocity x t, derivWithin h (Icc 0 1) t) : Vec3) =
      (1 : ℝ) • bandVel g (line t) + deriv σ t • bandAcross g (line t) := fun t ht => by
    rw [← arcVelocity_prodMk ht ((hx t ht).mdifferentiableWithinAt (by simp))
      (hhs.differentiableOn (by simp) t ht)]
    have e := arcVelocity_comp hg.smooth hl.contDiffOn hm ht
    rw [hd t ht] at e
    exact e
  -- the shadow moves at the ends and where the height is stationary
  have hend : ∀ t, t = 0 ∨ t = 1 → shadowVelocity x t ≠ 0 := fun t hte h0 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := by rcases hte with rfl | rfl <;> simp
    have e := congrArg (fun v : Vec3 => v.1 0) (hvel t ht)
    simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      (bandAcross_end hg hh (hm ht) hte).1, h0, PiLp.zero_apply, one_mul, mul_zero,
      add_zero] at e
    exact hgood _ (hm ht) hte e.symm
  have hstat : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin h (Icc 0 1) t = 0 → shadowVelocity x t ≠ 0 :=
    fun t ht h0 h1 => by
      have e := hvel t ht
      rw [h0, h1] at e
      exact one_ne_zero (LinearIndependent.pair_iff.1
        (linearIndependent_bandVel_bandAcross hg (hm ht)) 1 _ e.symm).1
  -- a closed neighbourhood of the boundary over which the core is immersed
  obtain ⟨U₀, hU₀, -, hv₀⟩ :=
    exists_injOn_of_shadowVelocity_ne_zero hx (left_mem_Icc.2 zero_le_one) (hend 0 (.inl rfl))
  obtain ⟨U₁, hU₁, -, hv₁⟩ :=
    exists_injOn_of_shadowVelocity_ne_zero hx (right_mem_Icc.2 zero_le_one) (hend 1 (.inr rfl))
  set I₀ := Icc (0 : ℝ) 1 \ interior (U₀ ∪ U₁)
  have hI₀ : IsCompact I₀ := isCompact_Icc.diff isOpen_interior
  have hC : IsClosed (x '' I₀) :=
    (hI₀.image_of_continuousOn (hx.continuousOn.mono sdiff_subset)).isClosed
  have hdisj : Disjoint ((𝓡∂ 2).boundary F) (x '' I₀) := by
    rw [disjoint_left]
    rintro _ hb ⟨t, ht, rfl⟩
    rcases (hg.boundary_iff _ (hm ht.1)).1 (TangleStack.mem_boundary_prod_real_iff.2 hb)
      with e | e
    · obtain rfl : t = 0 := e
      exact ht.2 (interior_mono subset_union_left (mem_interior_iff_mem_nhds.2 hU₀))
    · obtain rfl : t = 1 := e
      exact ht.2 (interior_mono subset_union_right (mem_interior_iff_mem_nhds.2 hU₁))
  obtain ⟨W, hWo, hWb, hWC⟩ :=
    normal_exists_closure_subset ((𝓡∂ 2).isClosed_boundary (n := ∞) (M := F) (by simp))
      hC.isOpen_compl
      (subset_compl_iff_disjoint_right.2 hdisj)
  set Z := closure W
  have hzone : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Z → shadowVelocity x t ≠ 0 := fun t ht hz => by
    have hi : t ∈ interior (U₀ ∪ U₁) := by_contra fun hn => hWC hz ⟨t, ⟨ht, hn⟩, rfl⟩
    rcases interior_subset hi with h' | h'
    exacts [hv₀ t ⟨h', ht⟩, hv₁ t ⟨h', ht⟩]
  have hK : IsCompact (x '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hx.continuousOn
  obtain ⟨N, Ψ, hΨ, hΨ0, hΨZ, hΨs⟩ := exists_pushFamily (I := 𝓡∂ 2) (by simp) hK
    (isClosed_closure (s := W)) fun y _ hy => interior_maximal subset_closure hWo
      (hWb (not_not.1 fun hn => hy (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hn)))
  obtain ⟨O, hOsub, hO, hO0⟩ := mem_nhds_iff.1 hΨs
  set Θ := (Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ)
  set J : Unit → Set ℝ := fun _ => Ioo 0 1 ∩ x ⁻¹' Zᶜ
  set A : Unit → ℝ → Θ →L[ℝ] (Fin N → ℂ) := fun _ t => heightPath (h t)
  set q : Unit → ℝ × (Fin N → ℂ) → F := fun _ r => Ψ r.2 (x r.1)
  have hJo : ∀ k, IsOpen (J k) := fun _ =>
    (hx.continuousOn.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo
      isClosed_closure.isOpen_compl
  have hJI : ∀ k, J k ⊆ Icc 0 1 := fun _ t ht => Ioo_subset_Icc_self ht.1
  have hAs : ∀ k, ContDiffOn ℝ ∞ (A k) (J k) := fun k =>
    contDiff_heightPath.comp_contDiffOn (hhs.mono (hJI k))
  have hqs : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × (Fin N → ℂ)) (𝓡∂ 2) ∞ (q k) (J k ×ˢ O) := fun k =>
    hΨ.comp_contMDiffOn (contDiff_snd.contMDiff.contMDiffOn.prodMk
      ((hx.mono (hJI k)).comp contDiff_fst.contMDiff.contMDiffOn fun r hr => hr.1))
  have hsub : ∀ k, ∀ t ∈ J k, ∀ v ∈ O,
      Surjective (mfderiv 𝓘(ℝ, Fin N → ℂ) (𝓡∂ 2) (fun v => q k (t, v)) v) := fun k t ht v hv =>
    hOsub hv _ (mem_image_of_mem x (hJI k ht)) ht.2
  -- small generic coefficients
  have hsmall : ∀ᶠ θ in 𝓝 (0 : Θ), ∀ t ∈ Icc (0 : ℝ) 1, heightPath (h t) θ ∈ O := by
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hhs.continuousOn
    have hc : Continuous fun z : Θ × ℝ => heightPath z.2 z.1 :=
      ((contDiff_heightPath (V := Fin N → ℂ)).continuous.comp continuous_snd).clm_apply
        continuous_fst
    have key := (isCompact_closedBall (0 : ℝ) R).eventually_forall_of_forall_eventually
      (x₀ := (0 : Θ)) (P := fun θ a => heightPath a θ ∈ O) fun a _ =>
        hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa using hO0))
    exact key.mono fun θ hθ t ht => hθ _ (mem_closedBall_zero_iff.2 (hR t ht))
  obtain ⟨Θ₀, hΘ₀sub, hΘ₀, h0Θ₀⟩ := mem_nhds_iff.1 hsmall
  borelize Θ
  set μ : Measure Θ := Measure.addHaar
  obtain ⟨θ, hθ, hgen⟩ := exists_mem_notMem_of_null μ hΘ₀ ⟨0, h0Θ₀⟩
    (null_setOf_singular hJo hO hAs hqs hsub μ (by simp))
  simp only [mem_ofPred_eq, not_exists, not_and] at hgen
  -- the deformation
  set ρ : ℝ → Fin N → ℂ := fun a => heightPath a θ
  have hρ : ContDiff ℝ ∞ ρ := contDiff_heightPath.clm_apply contDiff_const
  refine ⟨fun u => layerMap Ψ (fun a => u • ρ a) ∘ g, ?_,
    fun u => hg.layerMap hΨ (hρ.const_smul u), fun p => ?_, fun u p hp hpe => ?_, ?_⟩
  · have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun p : ℝ × ℝ × ℝ => g p.2)
        (univ ×ˢ bandRect) :=
      hg.smooth.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
    exact (hΨ.comp_contMDiffOn ((contDiff_fst.contMDiff.contMDiffOn.smul
      (hρ.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn h2))).prodMk
      (contMDiff_fst.comp_contMDiffOn h2))).prodMk (contMDiff_snd.comp_contMDiffOn h2)
  · refine Prod.ext ?_ rfl
    show Ψ ((0 : ℝ) • ρ _) _ = _
    rw [zero_smul, hΨ0]
  · have hW : W ∈ 𝓝 (g p).1 :=
      hWo.mem_nhds (hWb (TangleStack.mem_boundary_prod_real_iff.1 ((hg.boundary_iff p hp).2 hpe)))
    filter_upwards [((contMDiff_fst.comp_contMDiffOn hg.smooth).continuousOn p hp) hW] with z hz
    exact Prod.ext (hΨZ _ _ (subset_closure hz)) rfl
  · intro t ht
    show shadowVelocity (fun u => Ψ ((1 : ℝ) • ρ (h u)) (x u)) t ≠ 0
    simp only [one_smul]
    have hvd : DifferentiableWithinAt ℝ (fun u => ρ (h u)) (Icc 0 1) t :=
      (hρ.comp_contDiffOn hhs).differentiableOn (by simp) t ht
    by_cases hz : x t ∈ Z
    · refine mfderivWithin_family_ne_zero hΨ (uniqueDiffOn_Icc zero_lt_one t ht) hvd
        ((hx t ht).mdifferentiableWithinAt (by simp)) ?_ (hzone t ht hz)
      rw [show (fun v => Ψ v (x t)) = fun _ => x t from funext fun v => hΨZ v _ hz, mfderiv_const]
      rfl
    have hti : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩ <;>
      · rintro rfl
        exact hz (subset_closure (hWb (TangleStack.mem_boundary_prod_real_iff.1
          ((hg.boundary_iff _ (hm ht)).2 (by simp [line])))))
    have hnh : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds hti.1 hti.2
    have hh' : HasDerivAt h (derivWithin h (Icc 0 1) t) t := by
      rw [derivWithin_of_mem_nhds hnh]
      exact ((hhs.contDiffAt hnh).differentiableAt (by simp)).hasDerivAt
    by_cases hd0 : derivWithin h (Icc 0 1) t = 0
    · refine mfderivWithin_family_ne_zero hΨ (uniqueDiffOn_Icc zero_lt_one t ht) hvd
        ((hx t ht).mdifferentiableWithinAt (by simp)) ?_ (hstat t ht hd0)
      have hv : HasDerivAt (fun u => ρ (h u)) 0 t := by
        have := (hρ.differentiable (by simp) (h t)).hasDerivAt.scomp t hh'
        rwa [hd0, zero_smul] at this
      exact (congrArg _ (hv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))).trans
        (map_zero _)
    · rw [shadowVelocity, mfderivWithin_of_mem_nhds hnh]
      exact hgen () t ⟨⟨hti, hz⟩, hΘ₀sub hθ t ht⟩ (surjective_heightPath_velocity hh' hd0)

end Skein.MarkedBridge
