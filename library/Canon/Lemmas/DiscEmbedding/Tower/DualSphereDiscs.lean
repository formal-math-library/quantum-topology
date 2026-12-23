/-
Dual discs from thickened dual spheres.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Crossing
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Meridian
import Canon.Lemmas.DiscEmbedding.Grope.SphereDisc
import Canon.Lemmas.DiscEmbedding.Tower.FirstStage

/-!
# Dual discs from thickened dual spheres

A thickened sphere meeting a sheet once, transversely, is brought to the normal form at its
crossing; outside a small disc about the crossing it then is a disc which near its rim is the
outside of a flat disc normal to the sheet, for all small radii.  So the dual spheres of paired
discs, thickened, give dual discs of the thin first stages.

## Main results

* `DiscEmbedding.exists_sheetChart`: a chart in which a closed set is a sheet.
* `DiscEmbedding.hasDualDiscs_of_sphere`: dual discs from a sphere crossing a sheet once.
* `DiscEmbedding.PairedDiscs.eventually_hasDualDiscs`: dual discs of first stages.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

/-- **A chart in which a closed set is a sheet.** -/
theorem exists_sheetChart {C : ℂ × ℂ → M} {y : ℂ}
    (hC : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ C (y, 0)) (hint : C (y, 0) ∈ J.interior M)
    {X S : Set M} (hX : IsClosed X) (hy : C (y, 0) ∉ X)
    (hS : ∀ᶠ q in 𝓝 (y, (0 : ℂ)), C q ∈ S ↔ q.2 = 0) :
    ∃ U, IsSheetChart J (J.interior M \ (X ∪ S)) C U ∧ (y, 0) ∈ U := by
  obtain ⟨φ, hyφ, heq⟩ := id hC
  have hev : ∀ᶠ q in 𝓝 (y, (0 : ℂ)), q ∈ φ.source ∧ C q ∈ J.interior M \ X ∧
      (C q ∈ S ↔ q.2 = 0) :=
    (φ.open_source.eventually_mem hyφ).and ((hC.contMDiffAt.continuousAt.eventually_mem
      (((J.isOpen_interior (n := ∞) (by simp)).sdiff hX).mem_nhds ⟨hint, hy⟩)).and hS)
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.eventually_nhds_iff.1 hev
  exact ⟨U, ⟨hUo, fun q hq => ⟨φ, (hU q hq).1, heq⟩,
    fun q hq q' hq' he => φ.injOn (hU q hq).1 (hU q' hq').1
      (by rwa [← heq (hU q hq).1, ← heq (hU q' hq').1]),
    fun q hq => (hU q hq).2.1.1, fun q hq =>
      ⟨fun h h0 => h.2 (Or.inr ((hU q hq).2.2.2 h0)), fun h0 => ⟨(hU q hq).2.1.1,
        fun h => h.elim (hU q hq).2.1.2 fun h => h0 ((hU q hq).2.2.1 h)⟩⟩⟩, hyU⟩

variable [FiniteDimensional ℝ EM] [T2Space M]

omit [IsManifold J ∞ M] [FiniteDimensional ℝ EM] in
/-- **Dual discs from a sphere crossing a sheet once.**  The sphere is read by `K` about the
crossing and by `K'` about a point off the sheet, with `K' (u, w) = K (u⁻¹, w)`. -/
theorem hasDualDiscs_of_sphere {O : Set M} {C K K' : ℂ × ℂ → M} {U : Set (ℂ × ℂ)} {z : ℂ}
    (h : IsSheetChart J O C U) (hz : (z, (0 : ℂ)) ∈ U)
    (hK : ∀ u, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ K (u, 0))
    (hK' : ∀ u, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ K' (u, 0))
    (hinv : ∀ u w, u ≠ 0 → K' (u, w) = K (u⁻¹, w)) (h0 : K (0, 0) = C (z, 0))
    (hO : ∀ u, u ≠ 0 → K (u, 0) ∈ O) (hO' : K' (0, 0) ∈ O)
    (htr : ∀ u w : ℂ, (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J K (0, 0) (u, 0)) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J C (z, 0) (w, 0) → u = 0) :
    HasDualDiscs J O C z := by
  classical
  -- the sphere in the chart
  set Q : ℂ × ℂ → ℂ × ℂ := fun q => invFunOn C U (K q) with hQdef
  have hQ0 : Q (0, 0) = (z, 0) := by simp [hQdef, h0, h.injOn.leftInvOn_invFunOn hz]
  have hCd := h.isLocalDiffeomorphAt _ hz
  have hQd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Q (0, 0) :=
    IsLocalDiffeomorphAt.comp (f := K) (g := invFunOn C U) _ _ (hK 0) (by
      rw [h0]
      exact Manifold.isLocalDiffeomorphAt_invFunOn h.isOpen h.injOn hz hCd)
  have hev : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℝ ∞ Q q ∧ C (Q q) = K q ∧ Q q ∈ U := by
    obtain ⟨P, hP, hQP⟩ := id hQd
    have h1 : C '' U ∈ 𝓝 (K (0, 0)) := (Manifold.isOpen_image_of_isLocalDiffeomorphAt h.isOpen
      h.isLocalDiffeomorphAt).mem_nhds ⟨_, hz, h0.symm⟩
    filter_upwards [P.open_source.eventually_mem hP,
      (hK 0).contMDiffAt.continuousAt.preimage_mem_nhds h1] with q hq hq'
    have hq2 : ∃ w ∈ U, C w = K q := hq'
    exact ⟨contMDiffAt_iff_contDiffAt.1 (IsLocalDiffeomorphAt.contMDiffAt ⟨P, hq, hQP⟩),
      invFunOn_eq hq2, invFunOn_mem hq2⟩
  obtain ⟨S, hS, hSo, h0S⟩ := _root_.eventually_nhds_iff.1 hev
  have hQdiff : DifferentiableAt ℝ Q (0, 0) := (hS _ h0S).1.differentiableAt (by simp)
  have hQb : Bijective (fderiv ℝ Q (0, 0)) := by
    have h2 := (hQd.mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [← mfderiv_eq_fderiv]
    exact h2
  have hchain : mfderiv 𝓘(ℝ, ℂ × ℂ) J K (0, 0) =
      (mfderiv 𝓘(ℝ, ℂ × ℂ) J C (z, 0)).comp (fderiv ℝ Q (0, 0)) := by
    have h3 : K =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] C ∘ Q :=
      _root_.eventually_nhds_iff.2 ⟨S, fun q hq => ((hS q hq).2.1).symm, hSo, h0S⟩
    rw [h3.mfderiv_eq, mfderiv_comp _ (by rw [hQ0]; exact hCd.mdifferentiableAt (by simp))
      hQdiff.mdifferentiableAt, mfderiv_eq_fderiv, hQ0]
    rfl
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ > (0 : ℝ), ∀ y ∈ ball z ρ, (y, (0 : ℂ)) ∈ U :=
    Metric.mem_nhds_iff.1 ((Continuous.prodMk_left (0 : ℂ)).tendsto' z (z, 0) rfl
      (h.isOpen.mem_nhds hz))
  obtain ⟨Ψ, Θ, Θ', sa, sb, hΨs, hΨ0, hΨb, hΨid, ⟨hΘ, hΘ'⟩, ⟨hkeep, hkeep'⟩, hgerm⟩ :=
    exists_crossingNormalForm (z₁ := z) hSo
      (fun q hq => (hS q hq).1.contDiffWithinAt) h0S hQb hQ0
      (fun u hu => htr u (fderiv ℝ Q (0, 0) (u, 0)).1 (by
        rw [hchain]
        show mfderiv 𝓘(ℝ, ℂ × ℂ) J C (z, 0) (fderiv ℝ Q (0, 0) (u, 0)) = _
        congr 1
        exact Prod.ext rfl hu))
      h.isOpen isOpen_ball isPreconnected_ball hρU (mem_ball_self hρ) (mem_ball_self hρ) one_pos
  obtain ⟨Φ₁, hΦ₁, -, hΦ₁C⟩ := h.exists_move hΘ hkeep
  obtain ⟨Φ₂, hΦ₂, -, hΦ₂C⟩ := h.exists_move hΘ' hkeep'
  -- near the crossing the moved sphere is the flat normal germ
  have hflat : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), Φ₂ (Φ₁ (K (Ψ q))) = C (normalGerm z sa sb q) := by
    have hΨt : Tendsto Ψ (𝓝 0) (𝓝 (0, 0)) := hΨs.continuous.tendsto' _ _ (hΨ0 0)
    filter_upwards [hgerm, hΨt.eventually (hSo.eventually_mem h0S)] with q hq hqS
    obtain ⟨-, hCQ, hQU⟩ := hS _ hqS
    rw [show ((0 : ℂ), (0 : ℂ)) + Ψ q = Ψ q from zero_add _] at hq
    rw [← hCQ, hΦ₁C _ hQU, hΦ₂C _ (hΘ.mapsTo 1 hQU), hq]
  filter_upwards [eventually_small hflat, self_mem_nhdsWithin] with c hsmall (hc : 0 < c)
  set δ₀ : ℂ × ℂ → M := fun p =>
    if p.1 = 0 then K' (0, c • p.2) else K (Ψ (c • p.1⁻¹, c • p.2)) with hδ₀
  have hscale : ∀ q : ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : ℂ × ℂ => (c⁻¹ • p.1, c • p.2)) q := fun q =>
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
        (Units.mk0 _ (inv_ne_zero hc.ne'))).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hc.ne'))).toDiffeomorph.isLocalDiffeomorph q
  have hδd : ∀ y : ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ δ₀ (y, 0) := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (f := fun p : ℂ × ℂ => (c⁻¹ • p.1, c • p.2)) (g := K') _ _
          (hscale _) (by simpa using hK' 0)) ?_
      filter_upwards [((continuous_fst (X := ℂ) (Y := ℂ)).norm.tendsto' ((0 : ℂ), (0 : ℂ)) 0
        (by simp)).eventually_lt_const hc] with p hp
      simp only [hδ₀, comp_apply]
      split_ifs with h1
      · simp [h1]
      · have hu : 1 ≤ ‖c • p.1⁻¹‖ := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, ← div_eq_mul_inv,
            le_div_iff₀ (norm_pos_iff.2 h1), one_mul]
          exact hp.le
        rw [hΨid _ hu, hinv _ _ (smul_ne_zero (inv_ne_zero hc.ne') h1)]
        simp [mul_comm]
    · have hin : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
          (fun p : ℂ × ℂ => (c • p.1⁻¹, c • p.2)) (y, 0) := by
        refine isLocalDiffeomorphAt_of_leftInverse
          (g := fun p : ℂ × ℂ => (c • p.1⁻¹, c⁻¹ • p.2)) ?_ ?_ ?_
        · filter_upwards [continuous_fst.continuousAt.eventually_ne (x := (y, (0 : ℂ))) hy]
            with p hp
          exact ((contDiffAt_fst.inv hp).const_smul c).prodMk (contDiffAt_snd.const_smul c)
        · refine (DifferentiableAt.const_smul (differentiableAt_id.fst.inv ?_) c).prodMk
            (differentiableAt_id.snd.const_smul c⁻¹)
          simp [hc.ne', hy]
        · filter_upwards [continuous_fst.continuousAt.eventually_ne (x := (y, (0 : ℂ))) hy]
            with p hp
          refine Prod.ext ?_ (by simp [hc.ne'])
          simp only [Complex.real_smul, mul_inv, inv_inv, ← mul_assoc]
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne'), one_mul]
      have hΨd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Ψ (c • y⁻¹, (0 : ℂ)) :=
        Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint
          (Eventually.of_forall fun _ => hΨs.contMDiff.contMDiffAt)
          (by rw [mfderiv_eq_fderiv]; exact hΨb _)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (f := fun p : ℂ × ℂ => (c • p.1⁻¹, c • p.2)) (g := K ∘ Ψ) _ _
          hin ?_) ?_
      · rw [smul_zero]
        exact IsLocalDiffeomorphAt.comp (f := Ψ) (g := K) _ _ hΨd (by rw [hΨ0]; exact hK _)
      · filter_upwards [continuous_fst.continuousAt.eventually_ne (x := (y, (0 : ℂ))) hy]
          with p hp
        simp [hδ₀, hp]
  have hrim : IsRimDisc J O (fun p => C (normalGerm z sa sb (c • p.1⁻¹, c • p.2)))
      (fun p => Φ₂ (Φ₁ (δ₀ p))) := by
    refine ⟨fun y _ => ?_, ⟨1 / 2, by norm_num, fun y v hy hv => ?_⟩, fun y _ => ?_⟩
    · exact IsLocalDiffeomorphAt.comp (f := fun p => Φ₁ (δ₀ p)) (g := Φ₂) _ _
        (IsLocalDiffeomorphAt.comp (f := δ₀) (g := Φ₁) _ _ (hδd y) (Φ₁.isLocalDiffeomorph _))
        (Φ₂.isLocalDiffeomorph _)
    · have hy1 : 1 / 2 < ‖y‖ := by linarith [(abs_lt.1 hy).1]
      simp only [hδ₀, if_neg (norm_pos_iff.1 (lt_trans (by norm_num) hy1))]
      refine hsmall _ _ ?_ ?_
      · rw [norm_smul, Real.norm_of_nonneg hc.le]
        nlinarith
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, mul_comm (2 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        rw [inv_le_comm₀ (lt_trans (by norm_num) hy1) two_pos]
        linarith
    · refine hΦ₂ (hΦ₁ ?_)
      simp only [hδ₀, smul_zero]
      split_ifs with h1
      · exact hO'
      · rw [hΨ0]
        exact hO _ (smul_ne_zero hc.ne' (inv_ne_zero h1))
  refine ⟨_, (hrim.comp (Diffeomorph.refl J M ∞) (mapsTo_id O) sa sb).congr
    ⟨1, one_pos, fun y v _ _ => ?_⟩⟩
  simp only [Diffeomorph.coe_refl, id_eq, normalGerm, dualGerm, ← flipCLM_inv, ← map_smul,
    ← flipCLM_apply, flipCLM_flipCLM_apply]

namespace PairedDiscs

variable {ι : Type*} [Finite ι] (P : PairedDiscs J M ι) {X : Set M}

/-- **Thickened dual spheres give dual discs of thin first stages.** -/
theorem eventually_hasDualDiscs (hXc : IsClosed X) (hX : P.AttachedTo X)
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {x : ι → ℂ}
    (hg : ∀ i, P.IsDualSphere X i (g i) (c i) (x i))
    {G : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M}
    (hG : ∀ i, ContMDiff ((𝓡 2).prod (𝓡 2)) J ∞ (G i))
    (hGb : ∀ i a, Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) J (G i) (a, 0)))
    (hGg : ∀ i a, G i (a, 0) = g i a) :
    ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ 16 * ε ≤ P.radius ∧ ∀ i,
      (∀ k ∈ P.couples, k.1.1 = i → ∀ b,
        2 * ε < ‖x i - (k.1.2 + endShift P.halfLength b)‖) ∧
      HasDualDiscs J (J.interior M \ (X ∪ ⋃ j, P.stage ε j)) (P.toFun i) (x i) := by
  filter_upwards [eventually_dualSphere_position hXc hX hg]
    with ε ⟨hε, hεr, _, hkept, hsphere⟩
  refine ⟨hε, hεr, fun i => ⟨hkept i, ?_⟩⟩
  have hdom := P.mk_zero_mem_domain (hg i).norm_lt.le
  obtain ⟨U, hU, hxU⟩ := exists_sheetChart (P.isLocalDiffeomorphAt_toFun i hdom)
    (P.mem_interior i _ hdom) hXc (by rw [(hg i).apply_eq]; exact ((hg i).mem _).2)
    (P.eventually_mem_stages_iff hε hεr (hg i).norm_lt (hkept i))
  obtain ⟨K, K', φ, hφ0, hφinj, ⟨hφs, hφd⟩, hK0, ⟨q, hq, hK'0⟩, hinv, hKd, hK'd⟩ :=
    exists_spherePlanes (hG i) (hGb i) (c i)
  have hoff : ∀ a, a ≠ c i → g i a ∈ J.interior M \ (X ∪ ⋃ j, P.stage ε j) := fun a ha =>
    ⟨((hg i).mem a).1, fun h => h.elim ((hg i).mem a).2 fun h => ha (hsphere i a h)⟩
  refine hasDualDiscs_of_sphere hU hxU hKd hK'd hinv
    (by rw [hK0, hφ0, hGg, (hg i).apply_eq])
    (fun u hu => by rw [hK0, hGg]; exact hoff _ fun he => hu (hφinj (he.trans hφ0.symm)))
    (by rw [hK'0, hGg]; exact hoff _ hq) fun u w he => ?_
  have hline : (fun t : ℂ => K (t, 0)) = g i ∘ φ := funext fun t => by rw [hK0, hGg, comp_apply]
  have hd : (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J K (0, 0) (u, 0)) =
      mfderiv (𝓡 2) J (g i) (c i) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ 0 u) := by
    have h1 : MDifferentiableAt (𝓡 2) J (g i) (φ 0) :=
      (hg i).contMDiff.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) φ 0 := hφs.mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J K ((0 : ℂ), (0 : ℂ)) :=
      (hKd 0).mdifferentiableAt (by simp)
    have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun t : ℂ => (t, (0 : ℂ))) 0 :=
      (differentiableAt_id.prodMk (differentiableAt_const _)).mdifferentiableAt
    have h5 : mfderiv 𝓘(ℝ, ℂ) J (K ∘ fun t : ℂ => (t, (0 : ℂ))) 0 =
        mfderiv 𝓘(ℝ, ℂ) J (g i ∘ φ) 0 := by
      rw [show (K ∘ fun t : ℂ => (t, (0 : ℂ))) = g i ∘ φ from hline]
    rw [mfderiv_comp (0 : ℂ) (f := fun t : ℂ => (t, (0 : ℂ))) h3 h4,
      mfderiv_comp (0 : ℂ) h1 h2] at h5
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℂ) (0 : ℂ)).fderiv, hφ0] at h5
    exact congrArg (fun A : ℂ →L[ℝ] EM => A u) h5
  have hv := (hg i).transverse w _ (he.symm.trans hd)
  exact hφd (hv.trans (map_zero _).symm)

end PairedDiscs

end DiscEmbedding
