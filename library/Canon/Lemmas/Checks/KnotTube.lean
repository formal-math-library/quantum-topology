/-
Tubular neighbourhoods of links are embeddings of closed solid tori.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# Tubular neighbourhoods and embedded solid tori

`Knot.Tube L` parametrises a neighbourhood of each component of a link by all of `S¹ × ℂ`.  A
tubular neighbourhood is usually an embedding of closed solid tori `S¹ × D²` whose cores
`S¹ × {0}` are the components.  The two agree: such an embedding, smooth up to the boundary,
extends to a tube, and a tube restricts to one.

## Main results

* `Checks.KnotTube.exists_extension`: an embedding of a closed solid torus extends to `S¹ × ℂ`.
* `Checks.KnotTube.exists_tube_eqOn_iff`: the embeddings of solid tori `S¹ × D²` with the components
  of a link as cores are the restrictions of its tubes.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.KnotTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The closed solid torus `S¹ × D²`, with the circle unrolled: `ℝ × D²`. -/
def solid : Set (ℝ × ℂ) := univ ×ˢ closedBall (0 : ℂ) 1

/-- A point of `ℝ × ℂ` lies in the solid torus if its disc coordinate has norm at most `1`. -/
theorem mem_solid {p : ℝ × ℂ} : p ∈ solid ↔ ‖p.2‖ ≤ 1 := by
  simp [solid]

/-- Derivatives within the solid torus are unique, at boundary points too. -/
theorem uniqueDiffOn_solid : UniqueDiffOn ℝ solid :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩)

variable [IsManifold (𝓡 3) ∞ M] {f : ℝ × ℂ → M}

/-- Near a point of the solid torus a map that is smooth on it, with injective differential, is
read in a chart of its value by a local diffeomorphism of `ℝ × ℂ`. -/
theorem exists_chart_extension (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f solid) {p : ℝ × ℂ}
    (hp : p ∈ solid) (hd : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f solid p)) :
    ∃ Γ : OpenPartialHomeomorph (ℝ × ℂ) (EuclideanSpace ℝ (Fin 3)), p ∈ Γ.source ∧
      ContDiffOn ℝ ∞ Γ.symm Γ.target ∧ ∀ q ∈ Γ.source, q ∈ solid →
        f q ∈ (extChartAt (𝓡 3) (f p)).source ∧ Γ q = extChartAt (𝓡 3) (f p) (f q) := by
  set κ := extChartAt (𝓡 3) (f p) with hκ
  -- the map in the chart is smooth on the part of the solid torus near the point
  obtain ⟨U, hU, hpU, hUs⟩ : ∃ U : Set (ℝ × ℂ), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, q ∈ solid → f q ∈ κ.source := by
    have h := (hf.continuousOn p hp).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := 𝓡 3) (f p))
    obtain ⟨U, hU, hpU, hUs⟩ := mem_nhdsWithin.1 h
    exact ⟨U, hU, hpU, fun q hq hqs => hUs ⟨hq, hqs⟩⟩
  have hκf : ContDiffOn ℝ ∞ (κ ∘ f) (U ∩ solid) := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := f p)).comp
      (hf.mono inter_subset_right) fun q hq => ?_
    simpa [hκ, extChartAt_source] using hUs q hq.1 hq.2
  -- it extends smoothly to a neighbourhood
  obtain ⟨g, O, hO, hpO, hg, hgf⟩ : ∃ (g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (O : Set (ℝ × ℂ)),
      IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ g O ∧ ∀ q ∈ O, q ∈ solid → g q = κ (f q) := by
    rcases (mem_solid.1 hp).lt_or_eq with h | h
    · refine ⟨κ ∘ f, U ∩ {q | ‖q.2‖ < 1}, hU.inter (isOpen_lt (by fun_prop) continuous_const),
        ⟨hpU, h⟩, hκf.mono fun q hq => ⟨hq.1, mem_solid.2 (le_of_lt hq.2)⟩, fun _ _ _ => rfl⟩
    · have hρ : ContDiff ℝ ∞ fun q : ℝ × ℂ => 1 - ‖q.2‖ ^ 2 :=
        contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)
      have hset : ∀ q : ℝ × ℂ, 0 ≤ 1 - ‖q.2‖ ^ 2 ↔ q ∈ solid := fun q => by
        rw [mem_solid, sub_nonneg, sq_le_one_iff₀ (norm_nonneg _)]
      have hv : fderiv ℝ (fun q : ℝ × ℂ => 1 - ‖q.2‖ ^ 2) p (0, p.2) ≠ 0 := by
        have h1 : HasFDerivAt (fun q : ℝ × ℂ => 1 - ‖q.2‖ ^ 2)
            (-((2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
          ((hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd).const_sub 1
        rw [h1.fderiv]
        have h2 : innerSL ℝ p.2 p.2 = 1 := by
          rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, h, one_pow]
        simp [h2]
      obtain ⟨g, O, hO, hpO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_of_regular
        hU hpU hρ.contDiffOn hv (hU.mem_nhds hpU)
        (hκf.mono fun q hq => ⟨hq.1, (hset q).1 hq.2⟩)
      exact ⟨g, O, hO, hpO, hg, fun q hq hqs => hgf q hq ((hset q).2 hqs)⟩
  -- the extension has the differential of the map
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f solid p :=
    (hf p hp).mdifferentiableWithinAt (by simp)
  have hgd : Injective (fderiv ℝ g p) := by
    have h1 : fderiv ℝ g p = fderivWithin ℝ (κ ∘ f) solid p := by
      rw [← ((hg.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).fderivWithin
        (uniqueDiffOn_solid p hp)]
      refine Filter.EventuallyEq.fderivWithin_eq ?_ (hgf p hpO hp)
      filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hpO), self_mem_nhdsWithin] with q hq hqs
      exact hgf q hq hqs
    rw [h1]
    have h2 := hd
    simp only [hmd.mfderivWithin, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id,
      inter_univ, preimage_id, Function.comp_id, id] at h2
    exact h2
  obtain ⟨A, hA⟩ : ∃ A : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ g p := by
    have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Complex.finrank_real_complex,
        Module.finrank_self]
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ g p : ℝ × ℂ →ₗ[ℝ] _) hgd
      hfin).toContinuousLinearEquiv, by ext <;> rfl⟩
  obtain ⟨Γ, hpΓ, hΓ, hΓg, -, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (hO.inter hU) ⟨hpO, hpU⟩ (hg.mono inter_subset_left) (A := A) (by
      rw [hA]
      exact ((hg.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt)
  exact ⟨Γ, hpΓ, hΓs, fun q hq hqs => ⟨hUs q (hΓ hq).2 hqs, by
    rw [hΓg, hgf q (hΓ hq).1 hqs]⟩⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The image of a closed part of the solid torus that is invariant under the period is compact. -/
theorem isCompact_image (hf : ContinuousOn f solid)
    (hper : ∀ (k : ℤ) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → f (t + k * (2 * Real.pi), w) = f (t, w))
    {Q : Set (ℝ × ℂ)} (hQ : IsClosed Q)
    (hQp : ∀ (k : ℤ) (t : ℝ) (w : ℂ), (t, w) ∈ Q → (t + k * (2 * Real.pi), w) ∈ Q) :
    IsCompact (f '' (solid ∩ Q)) := by
  have h1 : f '' (solid ∩ Q) = f '' ((Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) ∩ Q) := by
    refine subset_antisymm ?_ (image_mono fun p hp => ⟨⟨mem_univ _, hp.1.2⟩, hp.2⟩)
    rintro _ ⟨⟨t, w⟩, ⟨hw, hQw⟩, rfl⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
    rw [zsmul_eq_mul, zero_add] at hk
    exact ⟨(t + k * (2 * Real.pi), w), ⟨⟨Ico_subset_Icc_self hk, hw.2⟩, hQp k t w hQw⟩,
      hper k t w (mem_solid.1 hw)⟩
  rw [h1]
  exact ((isCompact_Icc.prod (isCompact_closedBall 0 1)).inter_right hQ).image_of_continuousOn
    (hf.mono fun p hp => ⟨mem_univ _, hp.1.2⟩)

/-- **An embedding of a closed solid torus extends to an embedding of `S¹ × ℂ`**, with image in any
given neighbourhood of its image. -/
theorem exists_extension [T2Space M] [SigmaCompactSpace M]
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f solid)
    (hper : ∀ t w, ‖w‖ ≤ 1 → f (t + 2 * Real.pi, w) = f (t, w))
    (hd : ∀ p ∈ solid, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f solid p))
    (hinj : ∀ p ∈ solid, ∀ q ∈ solid, f p = f q →
      p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi))
    {O : Set M} (hO : IsOpen O) (hfO : MapsTo f solid O) :
    ∃ F : ℝ × ℂ → M, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F ∧
      (∀ t w, F (t + 2 * Real.pi, w) = F (t, w)) ∧
      (∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F p)) ∧
      (∀ p q, F p = F q → p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) ∧
      (∀ p, F p ∈ O) ∧ EqOn F f solid := by
  classical
  have hper' : ∀ (k : ℤ) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → f (t + k * (2 * Real.pi), w) = f (t, w) :=
    fun k t w hw => (show Function.Periodic (fun t => f (t, w)) (2 * Real.pi) from
      fun t => hper t w hw).int_mul k t
  have hpi := Real.two_pi_pos
  set c := Knot.ExpTube.tubeFun with hc
  have hcp : ∀ (k : ℤ) (t : ℝ) (w : ℂ), c (t + k * (2 * Real.pi), w) = c (t, w) := fun k t w =>
    (show Function.Periodic (fun t => c (t, w)) (2 * Real.pi) from
      fun t => Knot.ExpTube.tubeFun_add_two_pi t w).int_mul k t
  have hK : IsCompact (f '' solid) := by
    simpa using isCompact_image hf.continuousOn hper' isClosed_univ fun _ _ _ _ => mem_univ _
  -- the inverse of the embedding, with values in the standard solid torus of space
  set u : M → EuclideanSpace ℝ (Fin 3) := fun x =>
    if h : ∃ p, p ∈ solid ∧ f p = x then c h.choose else 0 with hu
  have huf : ∀ p ∈ solid, u (f p) = c p := fun p hp => by
    have h : ∃ q, q ∈ solid ∧ f q = f p := ⟨p, hp, rfl⟩
    simp only [hu, dif_pos h]
    obtain ⟨h2, k, hk⟩ := hinj _ h.choose_spec.1 p hp h.choose_spec.2
    have e : h.choose = (p.1 + k * (2 * Real.pi), p.2) := Prod.ext (by linarith) h2
    rw [e, hcp]
  -- it extends smoothly
  obtain ⟨G, hG, hGu⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓡 3) hK.isClosed
    (f := u) (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨Γ, hpΓ, hΓs, hΓf⟩ := exists_chart_extension hf hp (hd p hp)
      set κ := extChartAt (𝓡 3) (f p)
      set Q : Set (ℝ × ℂ) := {q | ∀ k : ℤ, (q.1 + k * (2 * Real.pi), q.2) ∉ Γ.source} with hQ
      have hQc : IsClosed Q := by
        simp only [hQ, ofPred_forall]
        exact isClosed_iInter fun k => (Γ.open_source.preimage
          (by fun_prop : Continuous fun q : ℝ × ℂ => (q.1 + k * (2 * Real.pi), q.2))).isClosed_compl
      have hQp : ∀ (k : ℤ) (t : ℝ) (w : ℂ), (t, w) ∈ Q → (t + k * (2 * Real.pi), w) ∈ Q :=
        fun k t w h l => by
          have := h (k + l)
          push_cast at this
          rwa [add_mul, ← add_assoc] at this
      have hB : IsClosed (f '' (solid ∩ Q)) :=
        (isCompact_image hf.continuousOn hper' hQc hQp).isClosed
      have hpB : f p ∉ f '' (solid ∩ Q) := by
        rintro ⟨q, ⟨hq, hqQ⟩, e⟩
        obtain ⟨h2, k, hk⟩ := hinj p hp q hq e.symm
        refine hqQ k ?_
        rwa [← h2, ← hk, add_sub_cancel]
      have hκp : κ (f p) ∈ Γ.target := by
        rw [← (hΓf p hpΓ hp).2]
        exact Γ.map_source hpΓ
      refine ⟨(κ.source ∩ κ ⁻¹' Γ.target) ∩ (f '' (solid ∩ Q))ᶜ,
        inter_mem (inter_mem (extChartAt_source_mem_nhds _)
          ((continuousAt_extChartAt _).preimage_mem_nhds (Γ.open_target.mem_nhds hκp)))
          (hB.isOpen_compl.mem_nhds hpB), fun x => c (Γ.symm (κ x)), ?_, ?_⟩
      · refine (contMDiff_iff_contDiff.2 Knot.ExpTube.contDiff_tubeFun).comp_contMDiffOn ?_
        exact (contMDiffOn_iff_contDiffOn.2 hΓs).comp
          (contMDiffOn_extChartAt.mono fun z hz => by
            simpa [κ, extChartAt_source] using hz.1.1) fun z hz => hz.1.2
      · rintro _ ⟨⟨-, hzB⟩, q, hq, rfl⟩
        obtain ⟨k, hk⟩ : ∃ k : ℤ, (q.1 + k * (2 * Real.pi), q.2) ∈ Γ.source := by
          by_contra h
          exact hzB ⟨q, ⟨hq, not_exists.1 h⟩, rfl⟩
        have hq' : ((q.1 + k * (2 * Real.pi), q.2) : ℝ × ℂ) ∈ solid := mem_solid.2 (mem_solid.1 hq)
        have e : f (q.1 + k * (2 * Real.pi), q.2) = f q := hper' k q.1 q.2 (mem_solid.1 hq)
        show c (Γ.symm (κ (f q))) = u (f q)
        rw [huf q hq, ← e, ← (hΓf _ hk hq').2, Γ.left_inv hk, hcp])
  have hGf : ∀ p ∈ solid, G (f p) = c p := fun p hp => by rw [hGu ⟨p, hp, rfl⟩, huf p hp]
  -- the extension is a local diffeomorphism along the solid torus
  have hcd : ∀ p, Injective (fderiv ℝ c p) := Knot.ExpTube.fderiv_tubeFun_injective
  have hcs : ContDiff ℝ ∞ c := Knot.ExpTube.contDiff_tubeFun
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Complex.finrank_real_complex,
      Module.finrank_self]
  have hGd : ∀ p ∈ solid, Bijective (mfderiv (𝓡 3) (𝓡 3) G (f p)) := by
    intro p hp
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (G ∘ f) solid p
        ((mfderiv (𝓡 3) (𝓡 3) G (f p)).comp (mfderivWithin 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f solid p)) :=
      ((hG.mdifferentiableAt (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt p
        ((hf p hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h3 : HasFDerivWithinAt (G ∘ f) (fderiv ℝ c p) solid p :=
      ((hcs.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt).congr
        (fun q hq => hGf q hq) (hGf p hp)
    have key : ∀ v : ℝ × ℂ, mfderiv (𝓡 3) (𝓡 3) G (f p)
        (mfderivWithin 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f solid p v) = fderiv ℝ c p v := fun v =>
      congrArg (fun A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
        ((uniqueDiffOn_solid p hp).eq (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1) h3)
    have hsurj : Surjective (fderiv ℝ c p) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
        (f := (fderiv ℝ c p : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 (hcd p)
    have hs : Surjective (mfderiv (𝓡 3) (𝓡 3) G (f p)) := fun y => by
      obtain ⟨v, hv⟩ := hsurj y
      exact ⟨_, (key v).trans hv⟩
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) G (f p)
    exact ⟨(LinearMap.injective_iff_surjective (f := A.toLinearMap)).2 hs, hs⟩
  have hld : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) G x) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint) (.of_forall fun y => hG.contMDiffAt) hx
  -- it is injective on a neighbourhood of the solid torus
  obtain ⟨N, hN, hNinj⟩ : ∃ N ∈ 𝓝ˢ (f '' solid), InjOn G N := by
    refine InjOn.exists_mem_nhdsSet ?_ hK (fun x _ => hG.continuous.continuousAt) ?_
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
      rw [hGf p hp, hGf q hq] at e
      obtain ⟨h2, k, hk⟩ := Knot.ExpTube.tubeFun_injective e
      rw [show p = (q.1 + k * (2 * Real.pi), q.2) from Prod.ext (by linarith) h2,
        hper' k q.1 q.2 (mem_solid.1 hq)]
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨Φ, hxΦ, hΦ⟩ := hld _ (hGd p hp)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ,
        fun a ha b hb e => Φ.injOn ha hb (by rwa [← hΦ ha, ← hΦ hb])⟩
  set V : Set M := interior N ∩ interior {x | Bijective (mfderiv (𝓡 3) (𝓡 3) G x)} ∩ O
  have hV : IsOpen V := (isOpen_interior.inter isOpen_interior).inter hO
  have hfV : ∀ p ∈ solid, f p ∈ V := fun p hp =>
    ⟨⟨subset_interior_iff_mem_nhdsSet.2 hN ⟨p, hp, rfl⟩, mem_interior_iff_mem_nhds.2
      (Manifold.eventually_bijective_mfderiv (hG.contMDiffAt.of_le (by simp)) (hGd p hp))⟩,
      hfO hp⟩
  have hVinj : InjOn G V := hNinj.mono fun x hx => interior_subset hx.1.1
  have hVld : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x := fun x hx =>
    hld x (interior_subset hx.1.2 :)
  have hGV : IsOpen (G '' V) := Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hV hVld
  have : Nonempty M := ⟨f 0⟩
  set e := invFunOn G V
  have heG : ∀ x ∈ V, e (G x) = x := fun x hx => hVinj.leftInvOn_invFunOn hx
  have he : ∀ y ∈ G '' V, e y ∈ V ∧ G (e y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [heG x hx]
    exact ⟨hx, rfl⟩
  have hes : ∀ y ∈ G '' V, ContMDiffAt (𝓡 3) (𝓡 3) ∞ e y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_invFunOn hV hVinj hx (hVld x hx)).contMDiffAt
  -- a slightly larger solid torus lies in the range of the extension
  obtain ⟨b, hb1, hb⟩ : ∃ b : ℝ, 1 < b ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < b → c p ∈ G '' V := by
    have hcV : Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1 ⊆ c ⁻¹' (G '' V) := fun p hp =>
      ⟨f p, hfV p ⟨mem_univ _, hp.2⟩, hGf p ⟨mem_univ _, hp.2⟩⟩
    obtain ⟨A, B, -, hB, hA', hB', hAB⟩ := generalized_tube_lemma isCompact_Icc
      (isCompact_closedBall (0 : ℂ) 1) (hGV.preimage hcs.continuous) hcV
    obtain ⟨δ, hδ, hδB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hB hB'
    refine ⟨δ + 1, by linarith, fun p hp => ?_⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos p.1 0
    rw [zsmul_eq_mul, zero_add] at hk
    have h2 : p.2 ∈ B := hδB (by
      rw [thickening_closedBall hδ zero_le_one]
      exact mem_ball_zero_iff.2 hp)
    have h3 : (p.1 + k * (2 * Real.pi), p.2) ∈ c ⁻¹' (G '' V) :=
      hAB ⟨hA' (Ico_subset_Icc_self hk), h2⟩
    rwa [mem_preimage, hcp] at h3
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one hb1
  set r : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, ψ p.2) with hr
  have hrs : ContDiff ℝ ∞ r := contDiff_fst.prodMk (hψ.comp contDiff_snd)
  have hrd : ∀ p, Injective (fderiv ℝ r p) := fun p => by
    have h1 : DifferentiableAt ℝ (fun q : ℝ × ℂ => (q.1, σ q.2)) (r p) :=
      differentiableAt_fst.prodMk (((hσ.contDiffAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (hψb p.2)))).differentiableAt (by simp)).comp (r p)
        differentiableAt_snd)
    have h2 : (fun q : ℝ × ℂ => (q.1, σ q.2)) ∘ r = id := funext fun q => Prod.ext rfl (hσψ q.2)
    have h3 := fderiv_comp p h1 (hrs.differentiable (by simp) p)
    rw [h2, fderiv_id] at h3
    exact LeftInverse.injective fun v => (DFunLike.congr_fun h3 v).symm
  have hrV : ∀ p, c (r p) ∈ G '' V := fun p => hb (r p) (hψb p.2)
  have hFs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => e (c (r p)) := fun p =>
    (hes _ (hrV p)).comp p (contMDiff_iff_contDiff.2 (hcs.comp hrs)).contMDiffAt
  refine ⟨fun p => e (c (r p)), hFs, fun t w => ?_, fun p => ?_, fun p q h => ?_,
    fun p => (he _ (hrV p)).1.2, fun p hp => ?_⟩
  · show e (c (t + 2 * Real.pi, ψ w)) = e (c (t, ψ w))
    rw [hc, Knot.ExpTube.tubeFun_add_two_pi]
  · have h1 := mfderiv_comp p (hG.mdifferentiableAt (x := e (c (r p))) (by simp))
      (hFs.mdifferentiableAt (x := p) (by simp))
    have h2 : (G ∘ fun p => e (c (r p))) = c ∘ r := funext fun q => (he _ (hrV q)).2
    rw [h2, mfderiv_eq_fderiv, fderiv_comp p (hcs.differentiable (by simp) _)
      (hrs.differentiable (by simp) p)] at h1
    refine Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3) G (e (c (r p)))) ?_
    have h3 : Injective fun v => fderiv ℝ c (r p) (fderiv ℝ r p v) := (hcd _).comp (hrd p)
    exact fun v w hvw => h3 ((DFunLike.congr_fun h1 v).trans
      (hvw.trans (DFunLike.congr_fun h1 w).symm))
  · have h1 : c (r p) = c (r q) := by
      rw [← (he _ (hrV p)).2, ← (he _ (hrV q)).2]
      exact congrArg G h
    obtain ⟨h2, hk⟩ := Knot.ExpTube.tubeFun_injective h1
    exact ⟨by rw [← hσψ p.2, ← hσψ q.2]; exact congrArg σ h2, hk⟩
  · show e (c (p.1, ψ p.2)) = f p
    rw [hψ1 p.2 (mem_solid.1 hp), ← heG (f p) (hfV p hp), hGf p hp]

/-- **A tubular neighbourhood of a link is an embedding of solid tori with the link as core.**
Maps `f i` of `ℝ × D²` are the solid tori of a tube of the link `L` exactly if they are smooth up to
the boundary with injective differentials, two of their values agree only for the same point of the
same solid torus `S¹ × D²`, and the core `S¹ × {0}` of the `i`-th one is the `i`-th component. -/
theorem exists_tube_eqOn_iff [SigmaCompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {f : Fin n → ℝ × ℂ → M} :
    (∃ T : Knot.Tube L, ∀ i, EqOn (T i) (f i) solid) ↔
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (f i) solid) ∧
      (∀ i, ∀ p ∈ solid, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i) solid p)) ∧
      (∀ i j, ∀ p ∈ solid, ∀ q ∈ solid, f i p = f j q ↔
        i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) ∧
      ∀ i t, f i (t, 0) = L i t := by
  have := L.t2Space
  have h0 : ∀ t : ℝ, ((t, 0) : ℝ × ℂ) ∈ solid := fun t => by simp [mem_solid]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨fun i => (T.contMDiff_self i).contMDiffOn.congr fun p hp => (hT i hp).symm,
      fun i p hp => ?_, fun i j p hp q hq => ?_, fun i t => ?_⟩
    · rw [← mfderivWithin_congr (hT i) (hT i hp),
        mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
          (uniqueDiffOn_solid p hp)) ((T.contMDiff_self i).mdifferentiableAt (by simp))]
      exact T.mfderiv_self_injective i p
    · rw [← hT i hp, ← hT j hq]
      exact T.apply_eq_iff
    · rw [← hT i (h0 t), T.core]
  · rintro ⟨hs, hd, hi, hc⟩
    have hper : ∀ (i) (k : ℤ) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        f i (t + k * (2 * Real.pi), w) = f i (t, w) := fun i k t w hw =>
      (hi i i _ (mem_solid.2 hw) _ (mem_solid.2 hw)).2 ⟨rfl, rfl, k, by simp⟩
    have hK : ∀ i, IsCompact (f i '' solid) := fun i => by
      simpa using isCompact_image (hs i).continuousOn (hper i) isClosed_univ
        fun _ _ _ _ => mem_univ _
    -- disjoint neighbourhoods of the solid tori
    have hsep : ∀ i j, i ≠ j → SeparatedNhds (f i '' solid) (f j '' solid) := fun i j hij =>
      SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (disjoint_left.2 (by
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
        exact hij ((hi j i q hq p hp).1 e).1.symm))
    choose! A B hA hB hAi hBj hAB using hsep
    let O : Fin n → Set M := fun i => ⋂ j, ⋂ _ : i ≠ j, A i j ∩ B j i
    have hO : ∀ i, IsOpen (O i) := fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun hij => (hA i j hij).inter (hB j i hij.symm)
    have hfO : ∀ i, MapsTo (f i) solid (O i) := fun i p hp => mem_iInter₂.2 fun j hij =>
      ⟨hAi i j hij ⟨p, hp, rfl⟩, hBj j i hij.symm ⟨p, hp, rfl⟩⟩
    have hOd : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij => (hAB i j hij).mono
      (fun x hx => (mem_iInter₂.1 hx j hij).1) fun x hx => (mem_iInter₂.1 hx i hij.symm).2
    choose F hFs hFp hFd hFi hFO hFf using fun i => exists_extension (hs i)
      (fun t w hw => by simpa using hper i 1 t w hw) (hd i)
      (fun p hp q hq e => ((hi i i p hp q hq).1 e).2) (hO i) (hfO i)
    refine ⟨{
      toFun := F
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hFs i
      periodic' := hFp
      mfderiv_injective' := fun i p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hFd i p
      injective' := fun i j s t w w' e => by
        obtain rfl : i = j := by
          by_contra hij
          exact disjoint_left.1 (hOd i j hij) (hFO i _) (e ▸ hFO j _)
        exact ⟨rfl, hFi i _ _ e⟩
      core' := fun i t => by rw [hFf i (h0 t), hc] }, hFf⟩

end Checks.KnotTube
