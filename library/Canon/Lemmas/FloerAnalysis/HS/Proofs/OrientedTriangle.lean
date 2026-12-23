/-
A positively embedded closed disc with three marked boundary points as a triangular region.
-/
import Canon.Lemmas.FloerAnalysis.HS.BoundaryTurn
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.FloerAnalysis.HS.TriangleDiscChart
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ConformalChart
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique

/-!
# An oriented closed disc as a triangle

A homeomorphism of the closed disc with positive determinant at one inner point turns the circle
once forwards (`FloerAnalysis.exists_increasing_boundary`).  So a closed disc embedded in a
Riemann surface, positively at one inner point,
with three marked points of its circle is a triangular region with the vertices in the same
cyclic order.

## Main results

* `FloerAnalysis.exists_isTriangleRegion_of_positive`: the triangular region.
-/

noncomputable section

open Set Metric Complex Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Real

namespace FloerAnalysis

open NICE

/-- The determinant of a linear map of the plane is the area of the images of `1` and `i`. -/
theorem det_eq_signedArea (L : ℂ →L[ℝ] ℂ) : L.det = signedArea (L 1) (L I) := by
  rw [clm_det]
  simp [clmHol, clmAnti, signedArea, normSq_apply]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The coordinate of a disc chart, read in a chart of the surface at an inner point, has a
non-zero complex derivative. -/
theorem exists_hasDerivAt_coord (C : DiscChart S) {x : S} (hx : x ∈ C.param '' ball 0 1) :
    ∃ k : ℂ, k ≠ 0 ∧ HasDerivAt (C.coord ∘ (chartAt ℂ x).symm) k (chartAt ℂ x x) := by
  set φ := chartAt ℂ x
  have hxs : x ∈ φ.source := mem_chart_source ℂ x
  obtain ⟨c, hc, rfl⟩ := hx
  have hcc := C.coord_param c (ball_subset_closedBall hc)
  have hd1 : DifferentiableAt ℂ (C.coord ∘ φ.symm) (φ (C.param c)) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _ ?_
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) (φ.map_source hxs)))
    rw [φ.left_inv hxs]
    exact (C.mdifferentiableOn_coord _ ⟨c, hc, rfl⟩).mdifferentiableAt
      (C.isOpen_image.mem_nhds ⟨c, hc, rfl⟩)
  have hd2 : DifferentiableAt ℂ (φ ∘ C.param) c :=
    mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hxs)
      ((C.mdifferentiableOn_param c hc).mdifferentiableAt (isOpen_ball.mem_nhds hc)))
  refine ⟨_, fun h0 => ?_, hd1.hasDerivAt⟩
  have hev : C.coord ∘ φ.symm ∘ φ ∘ C.param =ᶠ[𝓝 c] id := by
    filter_upwards [isOpen_ball.mem_nhds hc, C.continuous_param.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hxs)] with z hz hzs
    simp only [Function.comp_apply, φ.left_inv hzs, id_eq]
    exact C.coord_param z (ball_subset_closedBall hz)
  have hcomp : HasDerivAt ((C.coord ∘ φ.symm) ∘ φ ∘ C.param)
      (deriv (C.coord ∘ φ.symm) (φ (C.param c)) * deriv (φ ∘ C.param) c) c :=
    hd1.hasDerivAt.comp c hd2.hasDerivAt
  have := hcomp.unique ((hasDerivAt_id c).congr_of_eventuallyEq hev)
  rw [h0, zero_mul] at this
  exact zero_ne_one this

variable [PreconnectedSpace S]

/-- **A positively embedded closed disc with three marked points is a triangular region.**  The
vertices keep the cyclic order and the three sides are the three arcs. -/
theorem exists_isTriangleRegion_of_positive {e : ℂ → S} (he : ContinuousOn e (closedBall 0 1))
    (hinj : InjOn e (closedBall 0 1)) (ho : IsOpen (e '' ball 0 1))
    (hne : e '' closedBall 0 1 ≠ univ) {a : ℂ} (ha : ‖a‖ < 1) {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt (chartAt ℂ (e a) ∘ e) L a) (hpos : 0 < signedArea (L 1) (L I))
    {θ₁ θ₂ : ℝ} (h01 : -(π / 2) < θ₁) (h12 : θ₁ < θ₂) (h20 : θ₂ < 3 * π / 2) {A B : Set S}
    (hA : e '' closedBall 0 1 ∩ A ⊆ e '' arc (-(π / 2)) θ₁)
    (hB : e '' closedBall 0 1 ∩ B ⊆ e '' arc θ₁ (3 * π / 2)) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S), IsTriangleRegion (e '' closedBall 0 1) A B Φ Ψ ∧
      Ψ (-I) = e (-I) ∧ Ψ I = e (circlePoint θ₁) ∧ Ψ (-1) = e (circlePoint θ₂) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ e '' arc (-(π / 2)) θ₁) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ e '' arc θ₁ θ₂) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ e '' arc θ₂ (3 * π / 2) := by
  obtain ⟨C, hC, hCb, hCs⟩ := exists_discChart he hinj ho hne
  have hp : IsParametrisationOf C e := ⟨he, hinj, hC.image_eq, hCs.image_eq⟩
  set h : ℂ → ℂ := C.coord ∘ e
  have hhc : ContinuousOn h (closedBall 0 1) := hp.continuousOn_coord
  have hhb : MapsTo h (ball 0 1) (ball 0 1) := fun z hz => by
    obtain ⟨c, hc, hce⟩ := hp.image_ball.symm ▸ mem_image_of_mem e hz
    show C.coord (e z) ∈ ball 0 1
    rwa [← hce, C.coord_param c (ball_subset_closedBall hc)]
  -- the derivative at the inner point
  have hab : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  obtain ⟨k, hk, hkd⟩ := exists_hasDerivAt_coord C (hp.image_ball.symm ▸ mem_image_of_mem e hab)
  have hd : HasFDerivAt h (k • L) a := by
    have h1 := (hkd.hasFDerivAt.restrictScalars ℝ).comp a hL
    refine (h1.congr_fderiv (by ext v; simp [mul_comm])).congr_of_eventuallyEq ?_
    filter_upwards [(he.continuousAt (closedBall_mem_nhds_of_mem hab)).preimage_mem_nhds
      ((chartAt ℂ (e a)).open_source.mem_nhds (mem_chart_source ℂ _))] with z hz
    simp only [h, Function.comp_apply, (chartAt ℂ (e a)).left_inv hz]
  obtain ⟨ψ, hψ, hmono, hend⟩ := exists_increasing_boundary hhc hp.injOn_coord hp.mapsTo_sphere
    hhb ha hd (by rw [clm_det_smul, det_eq_signedArea]
                  exact mul_pos (normSq_pos.2 hk) hpos)
  have hsub : ∀ {s t : ℝ}, -(π / 2) ≤ s → t ≤ 3 * π / 2 →
      Icc s t ⊆ Icc (-(π / 2)) (3 * π / 2) := fun h1 h2 => Icc_subset_Icc h1 h2
  have hπ := Real.pi_pos
  have hm0 : -(π / 2) ∈ Icc (-(π / 2)) (3 * π / 2) := left_mem_Icc.2 (by linarith)
  have hm3 : 3 * π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) := right_mem_Icc.2 (by linarith)
  have hm1 : θ₁ ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨h01.le, (h12.trans h20).le⟩
  have hm2 : θ₂ ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨(h01.trans h12).le, h20.le⟩
  have l01 := hmono hm0 hm1 h01
  have l12 := hmono hm1 hm2 h12
  have l23 := hmono hm2 hm3 h20
  have himg : ∀ {s t : ℝ}, -(π / 2) ≤ s → s ≤ t → t ≤ 3 * π / 2 → ψ t < ψ s + 2 * π →
      C.param '' arc (ψ s) (ψ t) = e '' arc s t := by
    intro s t h1 hst h2 hlt
    rw [← image_arc_of_mono (hhc.mono sphere_subset_closedBall) (fun u hu => hψ u (hsub h1 h2 hu))
      (hmono.monotoneOn.mono (hsub h1 h2)) hst hlt, image_image]
    exact image_congr fun z hz =>
      (hp.param_coord (mem_closedBall_zero_iff.2 (norm_of_mem_arc hz).le)).2
  have hpt : ∀ t ∈ Icc (-(π / 2)) (3 * π / 2), C.param (circlePoint (ψ t)) = e (circlePoint t) :=
    fun t ht => by
      rw [hψ t ht]
      exact (hp.param_coord (by simp [norm_circlePoint])).2
  have h20' : ψ θ₂ < ψ (-(π / 2)) + 2 * π := by linarith
  have hfull : C.param '' closedBall 0 1 = e '' closedBall 0 1 := hC.image_eq
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, s0, s1, s2⟩ := exists_isTriangleRegion C l01 l12 h20'
    ((interior_image C).le) (A := A) (B := B)
    (by rw [hfull, himg le_rfl h01.le hm1.2 (by linarith)]; exact hA)
    (by rw [hfull, ← hend, himg h01.le (h12.trans h20).le le_rfl (by linarith)]; exact hB)
  refine ⟨Φ, Ψ, hfull ▸ hR, ?_, by rw [v1, hpt θ₁ hm1], by rw [v2, hpt θ₂ hm2], fun z hz hre => ?_,
    fun z hz hre him => ?_, fun z hz hre him => ?_⟩
  · rw [v0, hpt _ hm0]
    exact congrArg e exp_neg_pi_div_two_mul_I
  · exact (himg le_rfl h01.le hm1.2 (by linarith)).le (s0 z hz hre)
  · exact (himg h01.le h12.le hm2.2 (by linarith)).le (s1 z hz hre him)
  · have := s2 z hz hre him
    rw [← hend] at this
    exact (himg hm2.1 h20.le le_rfl (by linarith)).le this

end FloerAnalysis
