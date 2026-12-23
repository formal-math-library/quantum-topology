/-
The orientation of the circles of the corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Circles
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Plumbing.Straighten
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink

/-!
# The circles of the corners preserve the orientation

Read in the coordinates of a collar, the circle of a corner at its crossing is the disc in positive
coordinates: the exchange of the height with a normal coordinate reverses the sign, and so does the
conjugation of the normal coordinate.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.preservesAt_circle`: the sign.
-/

open Set Metric Function Filter Complex Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- The exchange of the height of a collar with the first normal coordinate reverses the sign. -/
theorem det_collarCoord : LinearMap.det (collarSwap : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = -1 := by
  set b := Complex.basisOneI.prod Complex.basisOneI
  rw [← LinearMap.det_toMatrix b,
    ← Matrix.det_reindex_self (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)]
  simp [b, Matrix.det_succ_row_zero, Fin.sum_univ_succ, LinearMap.toMatrix_apply,
    finSumFinEquiv, Fin.addCases, Matrix.submatrix, Fin.succAbove]

/-- The differential of the squeeze at the origin. -/
theorem hasFDerivAt_univBall_origin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) :
    HasFDerivAt (OpenPartialHomeomorph.univBall (0 : E) r) (r • ContinuousLinearMap.id ℝ E) 0 :=
  (HandleCalculus.Wall.hasFDerivAt_squash_zero r).congr_of_eventuallyEq
    (.of_forall (HandleCalculus.Wall.univBall_eq_squash hr))

namespace PlumbedDiscs.CornerPlan

variable {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- **The sign of the circle of a corner** in the coordinates of a collar at its crossing. -/
theorem preservesAt_circle [IsManifold J ∞ M]
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}
    (hC : C.PreservesOrientation ν o) (h : pq ∈ C.pairs) {η : ℝ} (hη : 0 < η)
    (hηt : η ≤ P.scale) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      (P.circle η pq ∘ collarSwap) 0 := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  set u : ℝ → ℝ := fun x => OpenPartialHomeomorph.univBall (0 : ℝ) η x with hu
  set v : ℂ → ℂ := fun x => OpenPartialHomeomorph.univBall (0 : ℂ) η x with hv
  set Ψ : ℂ × ℂ → ℂ × ℂ := fun p =>
    (pq.1.2 + (((P.scale * (2 + 4 * p.1.re) : ℝ) : ℂ) + (u p.2.re : ℂ) * I),
      (starRingEnd ℂ) ((starRingEnd ℂ) cornerPhase * v (collarSwap p).2)) with hΨ
  set A : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => ((4 * P.scale * z.re : ℝ) : ℂ) + ((η * z.im : ℝ) : ℂ) * I
      map_add' := fun a b => by simp; ring
      map_smul' := fun c a => by simp; ring } with hA
  set B : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => (η : ℂ) * (cornerPhase * (starRingEnd ℂ) z)
      map_add' := fun a b => by simp; ring
      map_smul' := fun c a => by simp; ring } with hB
  have hu0 : HasFDerivAt u (η • ContinuousLinearMap.id ℝ ℝ) 0 := hasFDerivAt_univBall_origin hη
  have hv0 : HasFDerivAt v (η • ContinuousLinearMap.id ℝ ℂ) 0 := hasFDerivAt_univBall_origin hη
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1.re)
      (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 :=
    (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => u p.2.re)
      ((η • ContinuousLinearMap.id ℝ ℝ).comp (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) 0 :=
    HasFDerivAt.comp (g := u) (f := fun p : ℂ × ℂ => p.2.re) 0 (by simpa using hu0)
      (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have h3 : HasFDerivAt (fun p : ℂ × ℂ => v (collarSwap p).2)
      ((η • ContinuousLinearMap.id ℝ ℂ).comp
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (collarSwap : ℂ × ℂ →L[ℝ] ℂ × ℂ))) 0 :=
    HasFDerivAt.comp (g := v) (f := fun p : ℂ × ℂ => (collarSwap p).2) 0
      (by rw [map_zero]; exact hv0)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (collarSwap : ℂ × ℂ →L[ℝ] ℂ × ℂ)).hasFDerivAt
  have hall := ((((ofRealCLM.hasFDerivAt.comp 0 (((h1.const_mul 4).const_add 2).const_mul
      P.scale)).add ((ofRealCLM.hasFDerivAt.comp 0 h2).mul_const I)).const_add pq.1.2).prodMk
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp 0
      (h3.const_mul ((starRingEnd ℂ) cornerPhase))))
  have hL : HasFDerivAt Ψ ((LinearMap.toContinuousLinearMap (A.prodMap B)).comp
      (collarSwap : ℂ × ℂ →L[ℝ] ℂ × ℂ)) 0 := by
    refine (hall.congr_of_eventuallyEq (.of_forall fun p => by simp [hΨ])).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => Prod.ext ?_ ?_
    · simp [hA]
      ring
    · simp [hB]
      ring
  have hdet : 0 < (fderiv ℝ Ψ 0).det := by
    rw [hL.fderiv]
    show 0 < LinearMap.det ((A.prodMap B) ∘ₗ (collarSwap : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))
    rw [LinearMap.det_comp, det_collarCoord, LinearMap.det_prodMap,
      ← LinearMap.det_toMatrix Complex.basisOneI A, ← LinearMap.det_toMatrix Complex.basisOneI B,
      Matrix.det_fin_two, Matrix.det_fin_two]
    have hn := conj_cornerPhase_mul
    rw [mul_comm, mul_conj, ← ofReal_one, ofReal_inj, normSq_apply] at hn
    simp [LinearMap.toMatrix_apply, hA, hB, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ht) hη) (mul_pos hη hη)
    nlinarith
  have hΨ0 : Ψ 0 = ((pq.1.2, 0) + (((2 * P.scale : ℝ) : ℂ), (0 : ℂ))) := by
    simp [hΨ, hu, hv, OpenPartialHomeomorph.univBall_apply_zero, -collarCoord_apply]
    ring
  have hmem : Ψ 0 ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) C.radius := by
    rw [hΨ0, Prod.mk_add_mk, add_zero]
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_self C.radius_pos⟩
    refine (mem_closedBall_zero_iff.1 (add_mem_closedBall_fst h ?_)).trans_lt one_lt_two
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ((hC pq.1.1 _ hmem).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos ν hdet)
    (((C.contMDiffOn pq.1.1).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)
      ).mdifferentiableAt (by simp)) hL.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
  have hd : ∀ᶠ p : ℂ × ℂ in 𝓝 0, |p.1.re| < 1 / 16 :=
    ((continuous_abs.comp (continuous_re.comp continuous_fst)).tendsto' _ (0 : ℝ) (by simp)
      ).eventually_lt_const (by norm_num)
  refine EventuallyEq.symm ?_
  filter_upwards [hd] with p hp
  obtain ⟨hp1, hp2⟩ := abs_lt.1 hp
  have hb : |u p.2.re| < P.scale :=
    (show |u p.2.re| < η by simpa [hu] using univBall_mem_ball (0 : ℝ) hη p.2.re).trans_le hηt
  simp only [comp_apply, circle, PairTube.bandCircle, collarCoord_apply]
  rw [P.loop_eq_row h (n := 0) (by constructor <;> simp <;> linarith) (by simpa [hu] using hb),
    rowParam, stripPos_of_le _ _ (by simp; linarith)]
  simp only [hΨ, hu, hv, collarCoord_apply]
  rw [P.move_fst pq h]
  · simp
  · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, Int.cast_zero, sub_zero]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_real, norm_mul (_ : ℂ) I, norm_I, norm_real, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (by linarith))]
    have : P.scale * (2 + 4 * p.1.re) ≤ P.scale * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) ht.le
    linarith

end PlumbedDiscs.CornerPlan

end DiscEmbedding
