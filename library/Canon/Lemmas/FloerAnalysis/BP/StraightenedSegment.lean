/-
A disc about a segment in which the circles crossing the segment are vertical lines.
-/
import Canon.Lemmas.FloerAnalysis.BP.SegmentTube

/-!
# Straightened segments

Where a circle crosses the real axis of a disc transversely it is, near the crossing, the graph of
a function of the height.  When finitely many disjoint circles cross a segment of the axis
transversely, interpolation of these functions shears a thin rectangle about the segment along the
axis, so that the circles become verticals, without moving the segment or the imaginary axis.

## Main results

* `FloerAnalysis.BP.IsDisc.exists_graph`: a transverse crossing is a graph.
* `FloerAnalysis.BP.IsDisc.exists_straightened`: the rectangle with vertical circles.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Where an embedded circle crosses the axis of a disc transversely it is the graph of a smooth
function of the imaginary part. -/
theorem IsDisc.exists_graph {Φ : ℂ → S} {O : Set ℂ} (hΦ : IsDisc Φ O) {x₀ : ℝ}
    (hx : (x₀ : ℂ) ∈ O) {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hci : Injective c)
    {u : Circle} (hu : c u = Φ x₀)
    (htr : signedArea (HeegaardFloer.velocity c u)
      (curveVelocity (fun t : ℝ => Φ t) x₀) ≠ 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ G 0 = x₀ ∧
      ∀ᶠ z in 𝓝 (x₀ : ℂ), Φ z ∈ range c ↔ z.re = G z.im := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u
  obtain ⟨q, hqd, hqe, hqv⟩ := hΦ.exists_lift hc
  set W₀ : Set ℝ := {θ | c (Circle.exp θ) ∈ Φ '' O} with hW₀
  have hW₀o : IsOpen W₀ := (hΦ.isOpen_image hΦ.isOpen subset_rfl).preimage
    (hc.continuous.comp Circle.exp.continuous)
  have hθ₀ : θ₀ ∈ W₀ := ⟨x₀, hx, hu.symm⟩
  have hq₀ : q θ₀ = x₀ := hqe θ₀ x₀ hx hu
  set f : ℝ → ℝ := fun θ => (q θ).im with hf
  have hfd : ∀ θ ∈ W₀, ContDiffAt ℝ ∞ f θ := fun θ hθ =>
    Complex.imCLM.contDiff.contDiffAt.comp θ (hqd θ hθ)
  have him : (deriv q θ₀).im ≠ 0 := by
    have h1 := (hqv θ₀ hθ₀ (g := fun t : ℝ => (t : ℂ)) (hasDerivAt_id x₀).ofReal_comp hq₀.symm).1
      (by simpa [Function.comp_def] using htr)
    simpa [signedArea] using h1
  have hf' : HasDerivAt f (deriv q θ₀).im θ₀ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ₀
    ((hqd θ₀ hθ₀).differentiableAt (by simp)).hasDerivAt
  obtain ⟨e, he₀, hee⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f θ₀ := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hW₀o.mem_nhds hθ₀] with θ hθ using (hfd θ hθ).contMDiffAt
    · rw [mfderiv_eq_fderiv, hf'.hasFDerivAt.fderiv]
      show Bijective fun a : ℝ => (ContinuousLinearMap.toSpanSingleton ℝ (deriv q θ₀).im) a
      exact ⟨fun a b hab => mul_right_cancel₀ him (by simpa using hab),
        fun b => ⟨b / (deriv q θ₀).im, by simp [div_mul_cancel₀ _ him]⟩⟩
  have hef : ∀ θ ∈ e.source, e.toPartialEquiv θ = f θ := fun θ hθ => (hee hθ).symm
  have hf₀ : f θ₀ = 0 := by simp [hf, hq₀]
  have h0t : (0 : ℝ) ∈ e.target := by
    have := e.toPartialEquiv.map_source he₀
    rwa [hef θ₀ he₀, hf₀] at this
  have hsymm₀ : e.toPartialEquiv.symm 0 = θ₀ := by
    have := e.toPartialEquiv.left_inv he₀
    rwa [hef θ₀ he₀, hf₀] at this
  set G₀ : ℝ → ℝ := fun t => (q (e.toPartialEquiv.symm t)).re with hG₀
  set T : Set ℝ := e.target ∩ e.toPartialEquiv.symm ⁻¹' W₀ with hT
  have hTo : IsOpen T :=
    (e.contMDiffOn_invFun.continuousOn).isOpen_inter_preimage e.open_target hW₀o
  have h0T : (0 : ℝ) ∈ T := ⟨h0t, show e.toPartialEquiv.symm 0 ∈ W₀ by rwa [hsymm₀]⟩
  have hGd : ∀ t ∈ T, ContDiffAt ℝ ∞ G₀ t := fun t ht =>
    Complex.reCLM.contDiff.contDiffAt.comp t ((hqd _ ht.2).comp t
      (contMDiffAt_iff_contDiffAt.1
        (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds ht.1))))
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hTo 0 h0T
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 3, r / 2, by linarith, by linarith⟩
  refine ⟨fun t => φ t • G₀ t, contDiff_iff_contDiffAt.2 fun t => ?_, ?_, ?_⟩
  · by_cases ht : t ∈ tsupport φ
    · refine φ.contDiff.contDiffAt.smul (hGd t (hrT ?_))
      rw [φ.tsupport_eq] at ht
      exact Metric.closedBall_subset_ball (by linarith : r / 2 < r) ht
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 ht] with s hs
      simp [hs]
  · show φ 0 • G₀ 0 = x₀
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le), one_smul]
    simp [hG₀, hsymm₀, hq₀]
  set K : Set S := c '' (Circle.exp '' (e.source ∩ W₀))ᶜ with hK
  have hKc : IsClosed K :=
    (((isLocalHomeomorph_circleExp.isOpenMap _ (e.open_source.inter hW₀o)).isClosed_compl).isCompact
      |>.image hc.continuous).isClosed
  have hpK : Φ x₀ ∉ K := by
    rintro ⟨v, hv, hvs⟩
    exact hv ⟨θ₀, ⟨he₀, hθ₀⟩, (hci (hvs.trans hu.symm)).symm⟩
  have hball : ∀ᶠ z in 𝓝 (x₀ : ℂ), z.im ∈ Metric.closedBall (0 : ℝ) (r / 3) :=
    (Complex.continuous_im.tendsto' (x₀ : ℂ) 0 (by simp)).eventually
      (Metric.closedBall_mem_nhds 0 (by linarith))
  filter_upwards [hball, hΦ.isOpen.mem_nhds hx,
    (hΦ.contMDiffOn.continuousOn.continuousAt (hΦ.isOpen.mem_nhds hx)).eventually
      (hKc.isOpen_compl.mem_nhds hpK)] with z hzb hzO hzK
  have hzT : z.im ∈ T := hrT (Metric.closedBall_subset_ball (by linarith : r / 3 < r) hzb)
  rw [φ.one_of_mem_closedBall hzb, one_smul]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨θ, hθ, rfl⟩ : v ∈ Circle.exp '' (e.source ∩ W₀) := by
      by_contra hvU
      exact hzK ⟨v, hvU, hv⟩
    have hq : q θ = z := hqe θ z hzO hv
    have ht : e.toPartialEquiv.symm z.im = θ := by
      have h1 := e.toPartialEquiv.left_inv hθ.1
      rwa [hef θ hθ.1, show f θ = z.im by simp [hf, hq]] at h1
    simp only [hG₀, ht, hq]
  · intro hre
    set θ := e.toPartialEquiv.symm z.im with hθ
    have h1 : f θ = z.im := by
      rw [← hef θ (e.toPartialEquiv.map_target hzT.1), hθ, e.toPartialEquiv.right_inv hzT.1]
    obtain ⟨w, hw, hwc⟩ := hzT.2
    have h2 : z = w := by
      rw [← hqe θ w hw hwc.symm]
      exact Complex.ext hre h1.symm
    exact ⟨Circle.exp θ, h2 ▸ hwc.symm⟩

/-- **A straightened segment.**  Let disjoint circles cross the segment `[a, b]` of the axis of a
disc transversely, at none of the points of `[a, 0]` and not at `b`.  A thin rectangle is mapped
into the domain fixing the segment and the sides of the imaginary axis so that, read there, the
circles are the verticals at the levels in a finite set. -/
theorem IsDisc.exists_straightened {Φ : ℂ → S} {O : Set ℂ} (hΦ : IsDisc Φ O) {a b : ℝ} (ha : a < 0)
    (hb : 0 < b) (hseg : ∀ x ∈ Icc a b, (x : ℂ) ∈ O) {ι : Type*} [Finite ι] {c : ι → Circle → S}
    (hc : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l))
    (hdis : Pairwise fun l l' => Disjoint (range (c l)) (range (c l')))
    (htr : ∀ l s, ∀ x ∈ Icc a b, c l s = Φ x → signedArea (HeegaardFloer.velocity (c l) s)
      (curveVelocity (fun t : ℝ => Φ t) x) ≠ 0)
    (hleft : ∀ x ∈ Icc a 0, Φ x ∉ ⋃ l, range (c l)) (hright : Φ b ∉ ⋃ l, range (c l)) :
    ∃ (L : Finset ℝ) (δ : ℝ) (T : ℂ → ℂ), 0 < δ ∧ (L : Set ℝ) ⊆ Ioo 0 b ∧
      IsDisc (Φ ∘ T) (Ioo a b ×ℂ Ioo (-δ) δ) ∧ MapsTo T (Ioo a b ×ℂ Ioo (-δ) δ) O ∧
      (∀ z ∈ Ioo a b ×ℂ Ioo (-δ) δ, Φ (T z) ∈ ⋃ l, range (c l) ↔ z.re ∈ L) ∧
      (∀ x ∈ Ioo a b, T x = x) ∧
      ∀ z ∈ Ioo a b ×ℂ Ioo (-δ) δ, ((T z).re = 0 ↔ z.re = 0) ∧ (0 < (T z).re ↔ 0 < z.re) := by
  classical
  set U : Set S := ⋃ l, range (c l) with hU
  have hUc : IsClosed U :=
    isClosed_iUnion_of_finite fun l => (isCompact_range (hc l).isEmbedding.continuous).isClosed
  have hcΦ : ∀ x ∈ Icc a b, ContinuousAt Φ (x : ℂ) := fun x hx =>
    hΦ.contMDiffOn.continuousOn.continuousAt (hΦ.isOpen.mem_nhds (hseg x hx))
  -- near each point the circles are a graph or absent
  have hlocal : ∀ x : ℝ, ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ G 0 = x ∧
      (x ∈ Icc a b → ∀ᶠ z in 𝓝 (x : ℂ), Φ z ∈ U ↔ Φ x ∈ U ∧ z.re = G z.im) := by
    intro x
    by_cases h : x ∈ Icc a b ∧ Φ x ∈ U
    · obtain ⟨hx, l, s, hls⟩ : x ∈ Icc a b ∧ ∃ l s, c l s = Φ x :=
        ⟨h.1, by simpa [hU] using h.2⟩
      obtain ⟨G, hG, hG0, hev⟩ := hΦ.exists_graph (hseg x hx) (hc l).contMDiff
        (hc l).isEmbedding.injective hls (htr l s x hx hls)
      have hothers : (⋃ l' ∈ ({l}ᶜ : Set ι), range (c l'))ᶜ ∈ 𝓝 (Φ x) := by
        refine ((Set.toFinite _).isClosed_biUnion fun l' _ =>
          (isCompact_range (hc l').isEmbedding.continuous).isClosed).isOpen_compl.mem_nhds ?_
        intro hm
        obtain ⟨l', hl', hm⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (hdis hl') hm ⟨s, hls⟩
      refine ⟨G, hG, hG0, fun _ => ?_⟩
      filter_upwards [hev, (hcΦ x hx).eventually hothers] with z hz hzo
      rw [← hz]
      refine ⟨fun hzU => ⟨h.2, ?_⟩, fun hzU => mem_iUnion.2 ⟨l, hzU.2⟩⟩
      obtain ⟨l', hl'⟩ := mem_iUnion.1 hzU
      by_contra hne
      exact hzo (mem_biUnion (show l' ∈ ({l}ᶜ : Set ι) from fun e => hne (e ▸ hl')) hl')
    · refine ⟨fun _ => x, contDiff_const, rfl, fun hx => ?_⟩
      filter_upwards [(hcΦ x hx).eventually
        (hUc.isOpen_compl.mem_nhds fun hU' => h ⟨hx, hU'⟩)] with z hz
      exact iff_of_false hz fun hz' => h ⟨hx, hz'.1⟩
  choose G hG hG0 hev using hlocal
  -- the levels
  have hfin : {x | x ∈ Icc a b ∧ Φ x ∈ U}.Finite := by
    have hreal : ∀ x ∈ Icc a b, ∀ᶠ t : ℝ in 𝓝 x, Φ t ∈ U → t = x := fun x hx => by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (hev x hx)] with t ht htU
      simpa [hG0] using (ht.1 htU).2
    obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover _ hreal
    refine s.finite_toSet.subset fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx.1)
    exact hxy hx.2 ▸ hy
  set L : Finset ℝ := hfin.toFinset
  have hmem : ∀ {x}, x ∈ L ↔ x ∈ Icc a b ∧ Φ x ∈ U := hfin.mem_toFinset
  have hLpos : ∀ x ∈ L, x ∈ Ioo 0 b := fun x hx => by
    obtain ⟨hxI, hxU⟩ := hmem.1 hx
    exact ⟨not_le.1 fun h => hleft x ⟨hxI.1, h⟩ hxU,
      lt_of_le_of_ne hxI.2 fun e => hright (e ▸ hxU)⟩
  -- interpolation at the levels, zero at the imaginary axis
  set P : ℝ → ℝ → ℝ := fun k x => ∏ j ∈ (insert 0 L).erase k, (x - j) / (k - j) with hP
  have hPs : ∀ k, ContDiff ℝ ∞ (P k) := fun k =>
    contDiff_prod fun j _ => (contDiff_id.sub contDiff_const).div_const _
  have hPk : ∀ k, P k k = 1 := fun k => Finset.prod_eq_one fun j hj =>
    div_self (sub_ne_zero.2 (Finset.ne_of_mem_erase hj).symm)
  have hPne : ∀ k, ∀ j ∈ insert 0 L, j ≠ k → P k j = 0 := fun k j hj hjk =>
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjk, hj⟩) (by simp)
  set F : ℂ → ℝ := fun z => z.re + ∑ k ∈ L, P k z.re * (G k z.im - k) with hF
  set T : ℂ → ℂ := fun z => F z • (1 : ℂ) + z.im • Complex.I with hTdef
  have hTre : ∀ z, (T z).re = F z := fun z => by simp [hTdef]
  have hTim : ∀ z, (T z).im = z.im := fun z => by simp [hTdef]
  have hTx : ∀ x : ℝ, T x = x := fun x => Complex.ext (by simp [hTre, hF, hG0]) (by simp [hTim])
  have hF0 : ∀ y : ℝ, F ⟨0, y⟩ = 0 := fun y => by
    simp only [hF, zero_add]
    exact Finset.sum_eq_zero fun k hk => by
      rw [hPne k 0 (Finset.mem_insert_self 0 L) (hLpos k hk).1.ne, zero_mul]
  have hFk : ∀ k ∈ L, ∀ y : ℝ, F ⟨k, y⟩ = G k y := fun k hk y => by
    simp only [hF]
    rw [Finset.sum_eq_single k (fun j _ hjk => by
      rw [hPne j k (Finset.mem_insert_of_mem hk) hjk.symm, zero_mul]) (fun h => absurd hk h), hPk,
      one_mul]
    ring
  set J : ℂ → ℝ := fun z => 1 + ∑ k ∈ L, deriv (P k) z.re * (G k z.im - k) with hJ
  have hJc : Continuous J := continuous_const.add (continuous_finsetSum _ fun k _ =>
    (((hPs k).continuous_deriv (by simp)).comp Complex.continuous_re).mul
      (((hG k).continuous.comp Complex.continuous_im).sub continuous_const))
  have hsum : ∀ y x : ℝ, HasDerivAt (fun t => F ⟨t, y⟩) (J ⟨x, y⟩) x := fun y x => by
    simp only [hF, hJ]
    exact (hasDerivAt_id x).add (HasDerivAt.fun_sum fun k _ =>
      (((hPs k).differentiable (by simp)) x).hasDerivAt.mul_const _)
  have hFs : ContDiff ℝ ∞ F := Complex.reCLM.contDiff.add (ContDiff.sum fun k _ =>
    ((hPs k).comp Complex.reCLM.contDiff).mul
      (((hG k).comp Complex.imCLM.contDiff).sub contDiff_const))
  have hTs : ContDiff ℝ ∞ T :=
    (hFs.smul contDiff_const).add (Complex.imCLM.contDiff.smul contDiff_const)
  have hT0 : ∀ x : ℝ, Tendsto T (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := fun x =>
    hTs.continuous.tendsto' _ _ (hTx x)
  -- the thin rectangle
  obtain ⟨δ, hδ, htube⟩ := hΦ.exists_tube (C := univ) (ha.trans hb).le hseg
    (p := fun z => T z ∈ O ∧ 0 < J z ∧ (Φ (T z) ∈ U → ∃ k ∈ L, (T z).re = F ⟨k, z.im⟩) ∧
      ∀ k ∈ L, z.re = k → Φ (T z) ∈ U)
    fun x hx => by
      have hJ0 : J x = 1 := by simp [hJ, hG0]
      have hre : ∀ᶠ z in 𝓝 (x : ℂ), ∀ k ∈ L, k ≠ x → z.re ≠ k := by
        refine (Filter.eventually_all_finset _).2 fun k _ => ?_
        by_cases hk : k = x
        · exact Eventually.of_forall fun z h => absurd hk h
        · filter_upwards [Complex.continuous_re.continuousAt.eventually
            (isOpen_compl_singleton.mem_nhds (show ((x : ℂ)).re ∈ ({k}ᶜ : Set ℝ) by
              simpa using Ne.symm hk))] with z hz _ using hz
      filter_upwards [(hT0 x).eventually (hΦ.isOpen.mem_nhds (hseg x hx)),
        hJc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < J x by rw [hJ0]; exact one_pos)),
        (hT0 x).eventually (hev x hx), hre] with z hzO hzJ hzU hzk _
      refine ⟨hzO, hzJ, fun h => ?_, fun k hk hzre => ?_⟩
      · obtain ⟨hxU, hzG⟩ := hzU.1 h
        refine ⟨x, hmem.2 ⟨hx, hxU⟩, ?_⟩
        rw [hzG, hTim, hFk x (hmem.2 ⟨hx, hxU⟩)]
      · obtain rfl : k = x := by_contra fun hne => hzk k hk hne hzre
        refine hzU.2 ⟨(hmem.1 hk).2, ?_⟩
        rw [hTre, hTim, ← hFk k hk z.im, ← hzre]
  set R : Set ℂ := Ioo a b ×ℂ Ioo (-δ) δ with hR
  have hRt : ∀ z ∈ R, ∀ x ∈ Icc a b,
      T ⟨x, z.im⟩ ∈ O ∧ 0 < J ⟨x, z.im⟩ ∧
        (Φ (T ⟨x, z.im⟩) ∈ U → ∃ k ∈ L, (T ⟨x, z.im⟩).re = F ⟨k, z.im⟩) ∧
        ∀ k ∈ L, x = k → Φ (T ⟨x, z.im⟩) ∈ U := fun z hz x hx =>
    (htube ⟨x, z.im⟩ ⟨(sub_le_self a hδ.le).trans hx.1, hx.2.trans (le_add_of_nonneg_right hδ.le)⟩
      (abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩)).2 (mem_univ _)
  have hmono : ∀ z ∈ R, StrictMonoOn (fun t => F ⟨t, z.im⟩) (Icc a b) := fun z hz =>
    strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t _ => (hsum z.im t).continuousAt.continuousWithinAt) fun t ht => by
        rw [(hsum z.im t).deriv]
        exact (hRt z hz t (interior_subset ht)).2.1
  have hIcc : ∀ z ∈ R, z.re ∈ Icc a b := fun z hz => Ioo_subset_Icc_self hz.1
  have hmaps : MapsTo T R O := fun z hz => (hRt z hz z.re (hIcc z hz)).1
  refine ⟨L, δ, T, hδ, hLpos, ⟨isOpen_Ioo.reProdIm isOpen_Ioo,
    hΦ.contMDiffOn.comp hTs.contMDiff.contMDiffOn hmaps, fun z hz w hw h => ?_, fun z hz => ?_⟩,
    hmaps, fun z hz => ⟨fun h => ?_, fun h => (hRt z hz z.re (hIcc z hz)).2.2.2 z.re h rfl⟩,
    fun x _ => hTx x, fun z hz => ?_⟩
  · have h' := hΦ.injOn (hmaps hz) (hmaps hw) h
    have hi : z.im = w.im := by rw [← hTim z, h', hTim]
    refine Complex.ext ((hmono z hz).injOn (hIcc z hz) (hIcc w hw) ?_) hi
    show F ⟨z.re, z.im⟩ = F ⟨w.re, z.im⟩
    rw [hi, ← hTre, ← hTre]
    conv_lhs => rw [← hi]
    exact congrArg Complex.re h'
  · have hd := ((hTs.differentiable (by simp)) z).hasFDerivAt
    refine det_mfderiv_comp_pos hd.differentiableAt.mdifferentiableAt
      (hΦ.mdifferentiableAt (hmaps hz)) ?_ (hΦ.det_pos _ (hmaps hz))
    have hF' := ((hFs.differentiable (by simp)) z).hasFDerivAt
    have hd' : HasFDerivAt T ((fderiv ℝ F z).smulRight (1 : ℂ) +
        Complex.imCLM.smulRight Complex.I) z :=
      (hF'.smul_const (1 : ℂ)).add (Complex.imCLM.hasFDerivAt.smul_const Complex.I)
    suffices hdet : 0 < ((fderiv ℝ F z).smulRight (1 : ℂ) +
        Complex.imCLM.smulRight Complex.I : ℂ →L[ℝ] ℂ).det from
      lt_of_lt_of_eq hdet (congrArg ContinuousLinearMap.det
        (mfderiv_eq_fderiv.trans hd'.fderiv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T z = _)).symm
    have hone : fderiv ℝ F z 1 = J z := by
      have h1 : HasDerivAt (fun t : ℝ => F (z + t • (1 : ℂ))) (fderiv ℝ F z 1) 0 :=
        hF'.hasLineDerivAt (1 : ℂ)
      have h2 : HasDerivAt (fun t : ℝ => F (z + t • (1 : ℂ))) (J z) 0 := by
        have h3 : HasDerivAt (fun t => F ⟨t, z.im⟩) (J z) (z.re + 0) := by
          simpa using hsum z.im z.re
        refine (HasDerivAt.comp_const_add z.re 0 h3).congr_of_eventuallyEq
          (Eventually.of_forall fun t => congrArg F (Complex.ext (by simp) (by simp)))
      exact h1.unique h2
    rw [det_eq_im_conj_mul]
    simp [hone]
    exact (hRt z hz z.re (hIcc z hz)).2.1
  · obtain ⟨k, hk, hzk⟩ := (hRt z hz z.re (hIcc z hz)).2.2.1 h
    have : z.re = k :=
      (hmono z hz).injOn (hIcc z hz) (hmem.1 hk).1 ((hTre _).symm.trans hzk)
    exact this.symm ▸ hk
  · have h0 : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
    have hz' : (T z).re = F ⟨z.re, z.im⟩ := hTre z
    refine ⟨⟨fun h => (hmono z hz).injOn (hIcc z hz) h0 ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
    · show F ⟨z.re, z.im⟩ = F ⟨0, z.im⟩
      rw [hF0, ← hz', h]
    · rw [hz', h, hF0]
    · rw [hz', ← hF0 z.im] at h
      exact ((hmono z hz).lt_iff_lt h0 (hIcc z hz)).1 h
    · rw [hz', ← hF0 z.im]
      exact hmono z hz h0 (hIcc z hz) h

end FloerAnalysis.BP

end
