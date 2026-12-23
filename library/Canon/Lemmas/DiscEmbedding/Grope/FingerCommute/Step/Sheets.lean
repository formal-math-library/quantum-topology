/-
The sheets of plumbed discs read in a chart.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Sheets in a chart

In a chart meeting plumbed discs in simple points the thickened discs have differentials whose
determinants all have one sign, when the thickenings preserve orientation.  A plane in the chart
covered by the discs lies in one disc, whose coordinates have one orientation over the plane.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_det_reading_pos`: the differentials.
* `DiscEmbedding.PlumbedDiscs.exists_sheet_index`: the disc over a plane of the chart.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M] {ι : Type*}
  {D : PlumbedDiscs J M ι} {W T : Set M} {e : ℂ × ℂ → M}

omit [FiniteDimensional ℝ EM] [IsManifold J 1 M] in
/-- A thickened disc read in a chart is smooth, with bijective differential. -/
theorem reading_deriv (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ e) (hinj : Function.Injective e)
    {i : ι} {p q : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius)
    (hpq : D.toFun i p = e q) :
    ContDiffAt ℝ ∞ (fun x => Function.invFunOn e univ (D.toFun i x)) p ∧
      Function.Bijective (fderiv ℝ (fun x => Function.invFunOn e univ (D.toFun i x)) p) ∧
      ∀ᶠ x in 𝓝 p, D.toFun i x = e (Function.invFunOn e univ (D.toFun i x)) := by
  set g := Function.invFunOn e univ
  have hgl := Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ q) (he q)
  have hnhd := (isOpen_ball.prod isOpen_ball).mem_nhds hp
  have hk := (D.contMDiffOn i).contMDiffAt hnhd
  have hg : ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ g (D.toFun i p) := hpq ▸ hgl.contMDiffAt
  refine ⟨contMDiffAt_iff_contDiffAt.1 (hg.comp p hk), ?_, ?_⟩
  · have h := (hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hk.mdifferentiableAt (by simp)).hasMFDerivAt
    show Function.Bijective (fderiv ℝ (g ∘ D.toFun i) p)
    rw [← mfderiv_eq_fderiv, h.mfderiv, hpq]
    exact (hgl.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (D.bijective_mfderiv i p hp)
  · filter_upwards [hk.continuousAt.preimage_mem_nhds
      (he.isOpen_range.mem_nhds ⟨q, hpq.symm⟩)] with x hx
    exact (Function.invFunOn_eq ⟨hx.choose, mem_univ _, hx.choose_spec⟩).symm

/-- **One sign.** The differentials of orientation preserving thickenings, read in a chart, have
determinants of one sign. -/
theorem exists_det_reading_pos {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
    {o : Manifold.Orientation J M} (hD : D.PreservesOrientation ν o)
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ e) (hinj : Function.Injective e) :
    ∃ t : ℝ, ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius, ∀ q, D.toFun i p = e q →
      0 < t * (fderiv ℝ (fun x => Function.invFunOn e univ (D.toFun i x)) p).det := by
  set g := Function.invFunOn e univ
  let F : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℂ)
  have hFF : ∀ v, F (F v) = v := fun v => Prod.ext (Complex.conj_conj v.1) rfl
  have hFdet : F.det = -1 := by
    show LinearMap.det (LinearMap.prodMap ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) = -1
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    exact Complex.det_conjLIE
  have heb : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J e q) := fun q =>
    ((he q).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hed : ∀ q, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J e q := fun q =>
    (he q).contMDiffAt.mdifferentiableAt (by simp)
  -- the differential of a thickened disc in the chart
  have hkey : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius, ∀ q, D.toFun i p = e q →
      ∀ v, (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) p v) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) J e q (fderiv ℝ (fun x => g (D.toFun i x)) p v) :=
    fun i p hp q hpq v => by
    obtain ⟨hd, -, hev⟩ := reading_deriv he hinj hp hpq
    have hgq : g (D.toFun i p) = q := by
      rw [hpq]
      exact hinj.injOn.leftInvOn_invFunOn (mem_univ q)
    rw [(show D.toFun i =ᶠ[𝓝 p] e ∘ fun x => g (D.toFun i x) from hev).mfderiv_eq]
    show (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (e ∘ fun x => g (D.toFun i x)) p v) = _
    obtain rfl := hgq
    have h := mfderiv_comp (f := fun x => g (D.toFun i x)) p (hed _)
      (hd.differentiableAt (by simp)).mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun L : ℂ × ℂ →L[ℝ] EM => L v) h
  have hconst : ∀ o' : Manifold.Orientation J M,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o' e 0 →
      ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o' e q := fun o' h q =>
    h.of_isPreconnected isPreconnected_univ
      (fun x _ => (he x).contMDiffAt.of_le (by simp)) (fun x _ => heb x) (mem_univ 0) (mem_univ q)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν) o
      (heb 0) with h | h
  · exact ⟨1, fun i p hp q hpq => by
      rw [one_mul]
      exact det_pos_of_preservesAt (hconst o h q) (hD i p hp) hpq.symm (hkey i p hp q hpq)⟩
  · refine ⟨-1, fun i p hp q hpq => ?_⟩
    have hF : fderiv ℝ F (F q) = F := F.fderiv
    have hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (e ∘ F) (F q) :=
      preservesAt_comp_of_det_neg (by rw [hFF]; exact hconst (-o) h q)
        (by rw [hF]; show F.det < 0; rw [hFdet]; norm_num) F.differentiableAt (hed _)
    have h0 := det_pos_of_preservesAt hpos (hD i p hp)
      (show (e ∘ F) (F q) = D.toFun i p by rw [Function.comp_apply, hFF, hpq])
      (A := (F.comp (fderiv ℝ (fun x => g (D.toFun i x)) p) : ℂ × ℂ →L[ℝ] ℂ × ℂ)) fun v => by
        rw [hkey i p hp q hpq v, mfderiv_comp_of_eq (hed q) F.differentiableAt.mdifferentiableAt
          (hFF q), mfderiv_eq_fderiv, hF, hFF]
        show mfderiv 𝓘(ℝ, ℂ × ℂ) J e q (fderiv ℝ (fun x => g (D.toFun i x)) p v) =
          mfderiv 𝓘(ℝ, ℂ × ℂ) J e q (F (F (fderiv ℝ (fun x => g (D.toFun i x)) p v)))
        rw [hFF]
    rwa [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      show LinearMap.det (F : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = -1 from hFdet] at h0

omit [FiniteDimensional ℝ EM] [IsManifold J 1 M] in
/-- The coordinates of a disc over a plane of the chart are regular, and the disc covers the plane
near the point. -/
theorem sheet_local (he : D.IsChartMissing W T e) {P : ℂ → ℂ × ℂ} (hP : Differentiable ℝ P)
    (π : ℂ × ℂ →L[ℝ] ℂ) (hπ : ∀ p, π (P p) = p) {i : ι} {x p : ℂ} (hx : ‖x‖ ≤ 1)
    (hxp : D.toFun i (x, 0) = e (P p))
    (hnear : ∀ᶠ q in 𝓝 (P p), e q ∈ D.support → q ∈ range P) :
    let φ := fun y : ℂ => π (Function.invFunOn e univ (D.toFun i (y, 0)))
    (∀ᶠ y in 𝓝 x, ‖y‖ ≤ 1 ∧ D.toFun i (y, 0) = e (P (φ y))) ∧ φ x = p ∧
      ContDiffAt ℝ ∞ φ x ∧ HasFDerivAt φ (fderiv ℝ φ x) x ∧ (fderiv ℝ φ x).det ≠ 0 ∧
      map φ (𝓝 x) = 𝓝 p := by
  intro φ
  set g := Function.invFunOn e univ
  have hg : ∀ q, g (e q) = q := fun q => he.injective.injOn.leftInvOn_invFunOn (mem_univ q)
  have hdom : (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self D.radius_pos⟩
  obtain ⟨hk, hkb, hev⟩ := reading_deriv he.isLocalDiffeomorph he.injective hdom hxp
  have hlt : ‖x‖ < 1 := (he.isSimple i x (mem_closedBall_zero_iff.2 hx) ⟨_, hxp.symm⟩).1
  have hin : Tendsto (fun y : ℂ => (y, (0 : ℂ))) (𝓝 x) (𝓝 (x, 0)) :=
    (Continuous.tendsto (by fun_prop) x)
  have hcore : ContDiffAt ℝ ∞ (fun y : ℂ => g (D.toFun i (y, 0))) x :=
    hk.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hφ : ContDiffAt ℝ ∞ φ x := π.contDiff.contDiffAt.comp x hcore
  have hx0 : g (D.toFun i (x, 0)) = P p := by rw [hxp, hg]
  have hφx : φ x = p := (congrArg π hx0).trans (hπ p)
  have hline : ∀ᶠ y in 𝓝 x, ‖y‖ ≤ 1 ∧ D.toFun i (y, 0) = e (P (φ y)) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt, hin.eventually hev,
      (hcore.continuousAt.tendsto.eventually (hx0.symm ▸ hnear))] with y hy hye hyr
    obtain ⟨q, hq⟩ := hyr (hye ▸ mem_iUnion.2 ⟨i, y, mem_closedBall_zero_iff.2 hy.le, rfl⟩)
    refine ⟨hy.le, hye.trans (congrArg e ?_)⟩
    show g (D.toFun i (y, 0)) = P (π (g (D.toFun i (y, 0))))
    rw [← hq, hπ]
  have hd : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ φ x) := by
    have h1 : HasFDerivAt (fun y : ℂ => g (D.toFun i (y, 0)))
        ((fderiv ℝ (fun q => g (D.toFun i q)) (x, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) x :=
      (hk.differentiableAt (by simp)).hasFDerivAt.comp x
        (f := fun y : ℂ => (y, (0 : ℂ))) (hasFDerivAt_prodMk_left x 0)
    have h2 := ((hP (φ x)).hasFDerivAt.comp x hd).congr_of_eventuallyEq
      (f₁ := fun y : ℂ => g (D.toFun i (y, 0)))
      (hline.mono fun y hy => by simp only [Function.comp_apply, hy.2, hg])
    intro u v huv
    have h3 : (fderiv ℝ (fun q => g (D.toFun i q)) (x, 0)) (u, 0) =
        (fderiv ℝ (fun q => g (D.toFun i q)) (x, 0)) (v, 0) := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => (L u, L v)) (h1.unique h2)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, huv,
        Prod.mk.injEq] at this
      exact this.1.trans this.2.symm
    exact congrArg Prod.fst (hkb.1 h3)
  refine ⟨hline, hφx, hφ, hd, ?_, ?_⟩
  · intro h0
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0) (LinearMap.ker_eq_bot.2 hinj)
  · let L : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ φ x : ℂ →ₗ[ℝ] ℂ) hinj).toContinuousLinearEquiv
    have h : HasStrictFDerivAt φ (L : ℂ →L[ℝ] ℂ) x :=
      (hφ.hasStrictFDerivAt (by simp)).congr_fderiv (by ext v; simp [L])
    rw [← hφx]
    exact h.map_nhds_eq_of_equiv

omit [FiniteDimensional ℝ EM] [IsManifold J 1 M] in
/-- A point of the chart has at most one preimage. -/
theorem IsChartMissing.preimage_unique (he : D.IsChartMissing W T e) {i j : ι} {x y : ℂ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {q : ℂ × ℂ} (hxq : D.toFun i (x, 0) = e q)
    (hyq : D.toFun j (y, 0) = e q) : (j, y) = (i, x) :=
  Prod.ext_iff.2 ((he.isSimple i x (mem_closedBall_zero_iff.2 hx) ⟨q, hxq.symm⟩).eq_of_toFun_eq
    (mem_closedBall_zero_iff.2 hy) (hyq.trans hxq.symm))

/-- **The disc over a plane.** A plane of the chart in the discs lies in one of them, whose
coordinates have one orientation over it. -/
theorem exists_sheet_index (he : D.IsChartMissing W T e) {P : ℂ → ℂ × ℂ} (hP : Differentiable ℝ P)
    (π : ℂ × ℂ →L[ℝ] ℂ) (hπ : ∀ p, π (P p) = p) (hsupp : ∀ p, e (P p) ∈ D.support)
    (hnear : ∀ p, ∀ᶠ q in 𝓝 (P p), e q ∈ D.support → q ∈ range P) :
    ∃ i₀, ∃ t : ℝ, ∀ i x p, ‖x‖ ≤ 1 → D.toFun i (x, 0) = e (P p) → i = i₀ ∧
      0 < t * (fderiv ℝ (fun y : ℂ => π (Function.invFunOn e univ (D.toFun i (y, 0)))) x).det := by
  classical
  choose i x hx hix using fun p => mem_iUnion.1 (hsupp p)
  have hx' : ∀ p, ‖x p‖ ≤ 1 := fun p => mem_closedBall_zero_iff.1 (hx p)
  let φ : ι → ℂ → ℂ := fun k y => π (Function.invFunOn e univ (D.toFun k (y, 0)))
  let f : ℂ → ι × Bool := fun p => (i p, decide (0 < (fderiv ℝ (φ (i p)) (x p)).det))
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun p => ?_
    obtain ⟨hline, -, hφ, -, hne, hmap⟩ := sheet_local he hP π hπ (hx' p) (hix p) (hnear p)
    have hdet : ∀ᶠ y in 𝓝 (x p), (0 < (fderiv ℝ (φ (i p)) y).det ↔
        0 < (fderiv ℝ (φ (i p)) (x p)).det) := by
      have hc : ContinuousAt (fun y => (fderiv ℝ (φ (i p)) y).det) (x p) :=
        ContinuousLinearMap.continuous_det.continuousAt.comp (hφ.continuousAt_fderiv (by simp))
      rcases hne.lt_or_gt with h | h
      · exact (hc.eventually (gt_mem_nhds h)).mono fun y hy => iff_of_false hy.not_gt h.not_gt
      · exact (hc.eventually (lt_mem_nhds h)).mono fun y hy => iff_of_true hy h
    rw [← hmap, eventually_map]
    filter_upwards [hline, hdet] with y hy hy'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (he.preimage_unique hy.1 (hx' _) hy.2 (hix (φ (i p) y)))
    show (i (φ (i p) y), decide (0 < (fderiv ℝ (φ (i (φ (i p) y))) (x (φ (i p) y))).det)) = _
    rw [show i (φ (i p) y) = i p from h1, show x (φ (i p) y) = y from h2]
    simp only [f, hy']
  refine ⟨i 0, if (f 0).2 then 1 else -1, fun k y p hy hyp => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (he.preimage_unique hy (hx' p) hyp (hix p))
  have hfp : f p = f 0 := hf.apply_eq_of_preconnectedSpace p 0
  have hk : k = i p := h1.symm
  have hy' : y = x p := h2.symm
  refine ⟨hk.trans (congrArg Prod.fst hfp :), ?_⟩
  obtain ⟨-, -, -, -, hne, -⟩ := sheet_local he hP π hπ hy hyp (hnear p)
  rw [← hfp]
  subst hk hy'
  by_cases h : 0 < (fderiv ℝ (φ (i p)) (x p)).det
  · simpa [f, φ, h] using h
  · simpa [f, φ, h] using lt_of_le_of_ne (not_lt.1 h) hne

end DiscEmbedding.PlumbedDiscs
