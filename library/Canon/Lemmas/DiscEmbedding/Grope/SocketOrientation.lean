/-
The orientation of discs which leave sockets.
-/
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Grope.Storey
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The orientation of the children of a stage

A torus of tubed discs has near its point `0` the orientation of the discs, hence has it
everywhere. Both kinds of sockets keep it, and a collar along a framed circle exchanges the height
with the first normal coordinate. So discs with collars along sockets have, all of them, the
orientation opposite to that of their parents.

## Main results

* `DiscEmbedding.TubedDiscs.preservesAt_torus`: the tori have the orientation of the discs.
* `DiscEmbedding.TubedDiscs.preservesAt_socket`: collar coordinates about sockets have the other
  orientation.
* `DiscEmbedding.TubedDiscs.preservesOrientation_of_socket`: discs on sockets have the other one.
-/

open Set Metric Function Filter Complex Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The rim coordinates about `1`: the circle, then the height of the collar. -/
private def collarWrap (p : ℂ × ℂ) : ℂ × ℂ :=
  (((1 - p.1.im : ℝ) : ℂ) * exp ((2 * Real.pi * p.1.re : ℝ) * I), p.2)

/-- The socket coordinates of a collar, read in the torus. -/
private def socketColl (c a u : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (c + a * ((p.1.re : ℂ) + (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) p.2.re : ℂ) * I),
    u * ⟨p.1.im, p.2.im⟩)

/-- The derivative at `0` of the radial map of the line onto an interval is positive. -/
private theorem hasDerivAt_univBall_zero :
    HasDerivAt (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) (1 / 4 : ℝ) 0 := by
  have hfun : (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) : ℝ → ℝ) =
      fun t => 1 / 4 * (√(1 + t ^ 2))⁻¹ * t := by
    funext t
    simp [OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.unitBallBall,
      OpenPartialHomeomorph.univUnitBall, mul_assoc]
  rw [hfun]
  have hd : DifferentiableAt ℝ (fun t : ℝ => 1 / 4 * (√(1 + t ^ 2))⁻¹) 0 := by
    refine DifferentiableAt.const_mul (DifferentiableAt.inv ?_ (by simp)) _
    exact DifferentiableAt.sqrt (by fun_prop) (by simp)
  refine (hd.hasDerivAt.mul (hasDerivAt_id (0 : ℝ))).congr_deriv ?_
  simp

/-- The exchange of the second coordinate of the first plane with the first of the second. -/
private def heightSwap : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ :=
  LinearMap.transvection (reLm ∘ₗ LinearMap.snd ℝ ℂ ℂ - imLm ∘ₗ LinearMap.fst ℝ ℂ ℂ) (I, -1)

private theorem heightSwap_apply (v : ℂ × ℂ) :
    heightSwap v = (⟨v.1.re, v.2.re⟩, ⟨v.1.im, v.2.im⟩) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [heightSwap, LinearMap.transvection]

/-- The socket coordinates reverse the orientation. -/
private theorem socketColl_reverses (c : ℂ) (s : Bool) :
    DifferentiableAt ℝ (socketColl c (if s then 1 else I) (if s then 1 else -1)) 0 ∧
      LinearMap.det (fderiv ℝ (socketColl c (if s then 1 else I) (if s then 1 else -1)) 0 :
        ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) < 0 := by
  set a : ℂ := if s then 1 else I
  set u : ℂ := if s then 1 else -1
  set L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (a • (ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
      (((1 / 4 : ℝ) • reCLM).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight I)).prod
      (u • (ofRealCLM.comp (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
        (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight I)) with hL
  have hd : HasFDerivAt (socketColl c a u) L 0 := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => ((q.1.re : ℝ) : ℂ))
        (ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) 0 :=
      (ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).hasFDerivAt
    have h0 : HasDerivAt (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) (1 / 4 : ℝ)
        ((reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (0 : ℂ × ℂ)) := by
      simpa using hasDerivAt_univBall_zero
    have h2 := (ofRealCLM.hasFDerivAt.comp (0 : ℂ × ℂ) (h0.hasFDerivAt.comp (0 : ℂ × ℂ)
      (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt)).mul_const I
    have h3 : HasFDerivAt (fun q : ℂ × ℂ => (⟨q.1.im, q.2.im⟩ : ℂ))
        (ofRealCLM.comp (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
          (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight I) 0 :=
      (ofRealCLM.comp (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
          (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight I).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun q => Complex.ext (by simp) (by simp))
    refine (((h1.add h2).const_mul a).const_add c).prodMk (h3.const_mul u) |>.congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [hL, mul_comm, mul_left_comm]
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  set A : ℂ →ₗ[ℝ] ℂ := LinearMap.mul ℝ ℂ a ∘ₗ
    (ofRealCLM.comp reCLM + ((1 / 4 : ℝ) • imCLM).smulRight I : ℂ →L[ℝ] ℂ)
  set B : ℂ →ₗ[ℝ] ℂ := LinearMap.mul ℝ ℂ u
  have hcomp : (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = LinearMap.prodMap A B ∘ₗ heightSwap := by
    refine LinearMap.ext fun v => ?_
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [hL, A, B, heightSwap_apply] <;> ring
  have hA : 0 < LinearMap.det A := by
    rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    cases s <;> simp [A, a, LinearMap.toMatrix_apply]
  have hB : LinearMap.det B = 1 := by
    rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    cases s <;> simp [B, u, LinearMap.toMatrix_apply]
  rw [hcomp, LinearMap.det_comp, LinearMap.det_prodMap, hB, mul_one, heightSwap,
    LinearMap.transvection.det]
  norm_num
  linarith

/-- The rim coordinates keep the orientation. -/
private theorem collarWrap_keeps :
    DifferentiableAt ℝ collarWrap 0 ∧ 0 < (fderiv ℝ collarWrap 0).det := by
  set T : ℂ →L[ℝ] ℂ := imCLM.smulRight (-1 : ℂ) + reCLM.smulRight ((2 * Real.pi : ℝ) * I)
  have h1 : HasFDerivAt (fun z : ℂ => ((1 - z.im : ℝ) : ℂ) * exp ((2 * Real.pi * z.re : ℝ) * I))
      T 0 := by
    have ha : HasFDerivAt (fun z : ℂ => ((1 - z.im : ℝ) : ℂ)) (ofRealCLM.comp (-imCLM)) 0 :=
      ofRealCLM.hasFDerivAt.comp (0 : ℂ) ((imCLM.hasFDerivAt).const_sub 1)
    have hb := ((ofRealCLM.hasFDerivAt.comp (0 : ℂ)
      ((reCLM.hasFDerivAt).const_mul (2 * Real.pi))).mul_const I).cexp
    refine (ha.mul hb).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Complex.ext ?_ ?_ <;> simp [T, mul_comm]
  have h : HasFDerivAt collarWrap (T.prodMap (ContinuousLinearMap.id ℝ ℂ)) 0 :=
    HasFDerivAt.prodMap (0 : ℂ × ℂ) h1 (hasFDerivAt_id _)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  show 0 < LinearMap.det (LinearMap.prodMap (T : ℂ →ₗ[ℝ] ℂ) (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one, ← LinearMap.det_toMatrix basisOneI,
    Matrix.det_fin_two]
  simp [T, LinearMap.toMatrix_apply, Real.pi_pos]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M]
  {ι : Type*} {T : TubedDiscs J M ι}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

namespace TubedDiscs

/-- **The tori of tubed discs have the orientation of the discs.** -/
theorem preservesAt_torus (hT : T.PreservesOrientation ν o) {pq : (ι × ℂ) × (ι × ℂ)}
    (hpq : pq ∈ T.pairs) (p : ℂ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (T.torus pq) p := by
  have hR := T.isTube_torus pq hpq
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun q _ => (hR.contMDiff q).of_le (by simp)) (fun q _ => hR.bijective_mfderiv q)
    (mem_univ (0 : ℂ × ℂ)) ?_ (mem_univ p)
  set e : ℂ × ℂ := (pq.1.2, (T.height : ℂ))
  have hmem : e ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius := by
    refine T.mk_mem_domain (mem_closedBall_zero_iff.2 ?_) ?_
    · linarith [(T.norm_pairs pq hpq).1, T.radius_pos]
    · rw [norm_real, Real.norm_of_nonneg T.height_pos.1.le]
      exact T.height_pos.2
  have hs : HasFDerivAt (fun q : ℂ × ℂ => e + q) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) 0 :=
    (hasFDerivAt_id _).const_add e
  have hcomp := Manifold.Orientation.PreservesAt.comp (x := (0 : ℂ × ℂ))
    (g := T.toFun pq.1.1) (f := fun q : ℂ × ℂ => e + q) (o'' := o)
    (by simpa using hT pq.1.1 e hmem)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos ν (by
      rw [hs.fderiv]
      simp [ContinuousLinearMap.det]))
    (((T.contMDiffOn pq.1.1).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      (by simpa using hmem))).mdifferentiableAt (by simp))
    hs.differentiableAt.mdifferentiableAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds (0 : ℂ × ℂ) T.tubeRadius_pos.1] with q hq
  rw [mem_closedBall_zero_iff] at hq
  exact (T.torus_eq pq hpq q.1 q.2 ((norm_fst_le q).trans hq) ((norm_snd_le q).trans hq)).symm

/-- Collar coordinates about a socket reverse the orientation of the discs. -/
theorem preservesAt_socket [FiniteDimensional ℝ EM] (hT : T.PreservesOrientation ν o) (s : Bool)
    (pq : {pq // pq ∈ T.pairs}) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) (-ν)).PreservesAt o
      (fun p : ℂ × ℂ => T.socket s pq (⟨p.1.re, p.2.re⟩, ⟨p.1.im, p.2.im⟩)) 0 := by
  have hR := T.isTube_torus pq.1 pq.2
  set ψ := socketColl ((1 + I) / 2) (if s then 1 else I) (if s then 1 else -1)
  obtain ⟨hψd, hψdet⟩ := socketColl_reverses ((1 + I) / 2) s
  have h1 := preservesAt_comp_of_det_neg (o := o) (ν := -ν) (G := T.torus pq.1)
    (by
      obtain ⟨B, hB, hBo⟩ := preservesAt_torus hT pq.2 (ψ 0)
      exact ⟨B, hB, (Manifold.Orientation.PreservesAt.reindex_map_neg_eq_iff B B.finrank_eq _ _).2
        (hBo.trans (neg_neg (o.toFun (T.torus pq.1 (ψ 0)))).symm)⟩)
    hψdet hψd ((hR.contMDiff (ψ 0)).mdifferentiableAt (by simp))
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  cases s <;> simp [socket, gridCircle, socketColl]

/-- **Discs on sockets reverse the orientation of their parents**, whatever the kind of socket. -/
theorem preservesOrientation_of_socket [FiniteDimensional ℝ EM]
    (hT : T.PreservesOrientation ν o) {κ : Type*} {D : PlumbedDiscs J M κ} {s : Bool}
    {f : κ → {pq // pq ∈ T.pairs}} (hC : ∀ k, D.HasCollar k (T.socket s (f k))) :
    D.PreservesOrientation (-ν) o := by
  intro k p hp
  have h1 := preservesAt_socket hT s (f k)
  obtain ⟨δ, hδ, hcol⟩ := hC k
  have heq : D.toFun k ∘ collarWrap =ᶠ[𝓝 0]
      fun p : ℂ × ℂ => T.socket s (f k) (⟨p.1.re, p.2.re⟩, ⟨p.1.im, p.2.im⟩) := by
    filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) hδ] with q hq
    rw [mem_ball_zero_iff] at hq
    have hρ : |q.1.im| < δ := ((abs_im_le_norm _).trans (norm_fst_le q)).trans_lt hq
    exact hcol q.1.re q.1.im q.2 hρ ((norm_snd_le q).trans_lt hq)
  have h0 : collarWrap 0 = (1, 0) := by simp [collarWrap]
  have hdom : ((1 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    ⟨mem_ball_zero_iff.2 (by norm_num), mem_ball_self D.radius_pos⟩
  have h2 := Manifold.Orientation.PreservesAt.of_comp_right (w := (0 : ℂ × ℂ))
    (ψ := D.toFun k) (j := collarWrap) (o'' := o)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos (-ν) collarWrap_keeps.2)
    (h1.congr_of_eventuallyEq heq.symm)
    (by rw [h0]; exact ((D.contMDiffOn k).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hdom)).mdifferentiableAt (by simp))
    collarWrap_keeps.1.mdifferentiableAt
  rw [h0] at h2
  refine Manifold.Orientation.PreservesAt.of_isPreconnected
    ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
    (fun q hq => ((D.contMDiffOn k).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
    (D.bijective_mfderiv k) hdom h2 hp

end TubedDiscs

end DiscEmbedding
