/-
The framed great circle of the 3-sphere.
-/
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Orientation
import Canon.Lemmas.Knot.SphereCable
import Canon.Manifold.FramedSphere
import Canon.Manifold.Surgery

/-!
# The framed great circle

The great circle of the 3-sphere with the standard disc bundle is a framed circle: an embedding
of `S¹ × D²` that reverses orientation, the disc being conjugated.

## Main definitions

* `FloerAnalysis.UnknotTrace.frame`: the framed circle.

## Main results

* `FloerAnalysis.UnknotTrace.preservesAt_neg_frameFun`: it reverses orientation.
* `FloerAnalysis.UnknotTrace.coe_tube_zero`: the standard tube in coordinates.
* `FloerAnalysis.UnknotTrace.exists_frame_eq`: the points that it reaches.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Module Set Filter
open Manifold (halfLineCoord halfLineMk)
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

/-- The framed circle, extended to the whole plane. -/
def frameFun (q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2)) : S3 :=
  ⟨tubeVec q.1.1 q.2, tubeVec_mem (norm_eq_of_mem_sphere q.1) q.2⟩

/-- The coordinates of a point of the framed circle. -/
def frameInv (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (cx.symm (‖zCoord x‖⁻¹ • zCoord x), cx.symm (conj (‖zCoord x‖⁻¹ • wCoord x)))

theorem norm_zCoord_tubeVec {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : ‖zCoord (tubeVec u v)‖ = (√(1 + ‖v‖ ^ 2))⁻¹ := by
  rw [tubeVec, zCoord_smul, norm_smul, zCoord_handleVec, LinearIsometryEquiv.norm_map, hu, mul_one,
    norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem frameInv_tubeVec {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : frameInv (tubeVec u v) = (u, v) := by
  have hp : √(1 + ‖v‖ ^ 2) ≠ 0 := by positivity
  rw [frameInv, norm_zCoord_tubeVec hu, inv_inv, tubeVec, zCoord_smul, wCoord_smul,
    zCoord_handleVec, wCoord_handleVec, smul_smul, smul_smul, mul_inv_cancel₀ hp, one_smul,
    one_smul, Complex.conj_conj, cx.symm_apply_apply, cx.symm_apply_apply]

theorem injective_frameFun : Function.Injective frameFun := fun q q' h => by
  have e := congrArg (fun x : S3 => frameInv x.1) h
  simp only [frameFun, frameInv_tubeVec (norm_eq_of_mem_sphere _)] at e
  exact Prod.ext (Subtype.ext (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

theorem contMDiff_frameFun : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ frameFun := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  have hg : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      (√(1 + ‖q.2‖ ^ 2))⁻¹ • handleVec q :=
    (((contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).sqrt
      (fun q => ne_of_gt (show (0 : ℝ) < 1 + ‖q.2‖ ^ 2 by positivity))).inv
      (fun q => ne_of_gt (show (0 : ℝ) < √(1 + ‖q.2‖ ^ 2) by positivity))).smul handleVec.contDiff
  exact ContMDiff.codRestrict_sphere (n := 3)
    (hg.contMDiff.comp (((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst).prodMk_space
      contMDiff_snd)) fun q => tubeVec_mem (norm_eq_of_mem_sphere q.1) q.2

theorem bijective_mfderiv_frameFun (q) :
    Function.Bijective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) frameFun q) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  have hz : zCoord (frameFun q).1 ≠ 0 := fun h => by
    have h' := norm_zCoord_tubeVec (norm_eq_of_mem_sphere q.1) q.2
    rw [show zCoord (tubeVec q.1.1 q.2) = 0 from h, norm_zero] at h'
    have : 0 < (√(1 + ‖q.2‖ ^ 2))⁻¹ := by positivity
    linarith
  have hL : DifferentiableAt ℝ frameInv (frameFun q).1 := by
    have hn : DifferentiableAt ℝ (fun x => ‖zCoord x‖⁻¹) (frameFun q).1 :=
      ((contDiff_zCoord.differentiable (by simp) _).norm ℝ hz).inv (norm_ne_zero_iff.2 hz)
    exact (cx.symm.toContinuousLinearEquiv.differentiableAt.comp _
      (hn.smul (contDiff_zCoord.differentiable (by simp) _))).prodMk
        (cx.symm.toContinuousLinearEquiv.differentiableAt.comp _
          (Complex.conjCLE.differentiableAt.comp _
            (hn.smul (contDiff_wCoord.differentiable (by simp) _))))
  have hi := injective_mfderiv_of_leftInverse
    ((contMDiff_frameFun q).mdifferentiableAt (by simp))
    (hL.mdifferentiableAt.comp _ (Manifold.mdifferentiableAt_coe_sphere (n := 3) _))
    (ι := fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) =>
      (p.1.1, p.2))
    (Eventually.of_forall fun p => frameInv_tubeVec (norm_eq_of_mem_sphere p.1) p.2)
    (injective_mfderiv_prodVec (g := fun w : EuclideanSpace ℝ (Fin 2) => w)
      (Manifold.mdifferentiableAt_coe_sphere (n := 1) q.1)
      (Manifold.injective_mfderiv_coe_sphere (m := 1) q.1) mdifferentiableAt_id
      (by
        show Function.Injective (mfderiv (𝓡 2) (𝓡 2) id q.2)
        rw [mfderiv_id]
        exact fun v w h => h))
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) frameFun q).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hi⟩

/-- The framed circle reverses orientation. -/
theorem preservesAt_neg_frameFun (q) :
    ((Manifold.sphereOrientation 1).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (-Manifold.sphereOrientation 3) frameFun q := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let q₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) := (u₀, 0)
  suffices h : ¬ ((Manifold.sphereOrientation 1).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (Manifold.sphereOrientation 3) frameFun q₀ from
    ((Manifold.Orientation.preservesAt_or_neg _ _ (bijective_mfderiv_frameFun q₀)).resolve_left
      h).of_isPreconnected isPreconnected_univ
        (fun x _ => (contMDiff_frameFun x).of_le (by simp))
        (fun x _ => bijective_mfderiv_frameFun x) (mem_univ q₀) (mem_univ q)
  intro hpos
  have hE₁ : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hE₂ : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3 := by simp
  have : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨by omega⟩
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) u₀) :=
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1))).adjustToOrientation
      ((Manifold.sphereOrientation 1).toFun u₀)
  have hb : b.orientation = (Manifold.sphereOrientation 1).toFun u₀ :=
    Basis.orientation_adjustToOrientation _ _
  let w : EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 1) (𝓡 2) (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => x.1) u₀
      (b (Fin.cast hE₁.symm 0))
  have hw : 0 < w 1 := by
    have h := (Manifold.basis_orientation_eq_sphereOrientation_iff 1 u₀ b).1 hb
    rw [Basis.det_apply, Matrix.det_fin_two] at h
    simp [Basis.toMatrix_apply, u₀] at h
    exact h
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr hE₂.symm)
  have he : e.orientation = (Manifold.Orientation.euclidean 2).toFun (0 : EuclideanSpace ℝ (Fin 2)) :=
    Basis.orientation_reindex _ _
  obtain ⟨B, hB, hBl, hBr⟩ := Manifold.Orientation.exists_basis_prod (Manifold.sphereOrientation 1)
    (Manifold.Orientation.euclidean 2) u₀ (0 : EuclideanSpace ℝ (Fin 2)) b hb e he
  have hd := (Manifold.Orientation.preservesAt_sphere_iff_det_pos hE
    ((contMDiff_frameFun q₀).mdifferentiableAt (by simp)) B hB).1 hpos
  let a₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (u₀.1, 0)
  have hg : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      (√(1 + ‖p.2‖ ^ 2))⁻¹ • handleVec p) handleVec a₀ := by
    have h0 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        1 + ‖p.2‖ ^ 2) (0 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ)
        a₀ :=
      ((HasFDerivAt.comp (g := fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) a₀
        (hasStrictFDerivAt_norm_sq a₀.2).hasFDerivAt
        (hasFDerivAt_snd (𝕜 := ℝ) (p := a₀))).const_add (1 : ℝ)).congr_fderiv
          (by simp [a₀])
    have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        (√(1 + ‖p.2‖ ^ 2))⁻¹) (0 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ)
        a₀ :=
      ((hasDerivAt_inv (by simp : √(1 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≠ 0)).comp_hasFDerivAt
        a₀ (h0.sqrt (by simp [a₀]))).congr_fderiv (by simp)
    exact (h1.smul handleVec.hasFDerivAt).congr_fderiv (by simp [a₀])
  have hι : HasMFDerivAt ((𝓡 1).prod (𝓡 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) => (p.1.1, p.2))
      q₀ _ :=
    ⟨((Manifold.mdifferentiableAt_coe_sphere (n := 1) u₀).hasMFDerivAt.comp q₀
        (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓡 2) (x := q₀))).1.prodMk (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓡 2) (x := q₀)).1,
      ((Manifold.mdifferentiableAt_coe_sphere (n := 1) u₀).hasMFDerivAt.comp q₀
        (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓡 2) (x := q₀))).2.prodMk (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓡 2) (x := q₀)).2⟩
  have hF := (hg.hasMFDerivAt.comp q₀ hι).mfderiv
  have hv : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2),
      (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 4) (fun p => (frameFun p).1) q₀ v :
        EuclideanSpace ℝ (Fin 4)) =
      handleVec ((show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => x.1) u₀ v.1),
          v.2) := fun v => (congrArg (fun L => L v) hF).trans rfl
  have hx : (frameFun q₀).1 = handleVec (u₀.1, 0) := by
    simp [frameFun, q₀, tubeVec]
  have hcols : (Fin.cons (frameFun q₀).1 fun j : Fin 3 =>
      (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 4) (fun p => (frameFun p).1) q₀ (B (Fin.cast hE.symm j)) :
        EuclideanSpace ℝ (Fin 4)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![handleVec (u₀.1, 0), handleVec (w, 0), handleVec (0, EuclideanSpace.single 0 1),
        handleVec (0, EuclideanSpace.single 1 1)] := by
    funext j
    fin_cases j
    · exact hx
    · refine (congrArg _ (hBl (Fin.cast hE₁.symm 0) (Fin.cast hE.symm 0) rfl)).trans
        ((hv (b (Fin.cast hE₁.symm 0), 0)).trans rfl)
    · refine (congrArg _ (hBr (Fin.cast hE₂.symm 0) (Fin.cast hE.symm 1) (by simp [hE₁]))).trans
        ((hv (0, e (Fin.cast hE₂.symm 0))).trans ?_)
      simp [e]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => handleVec (x, EuclideanSpace.single 0 1))
        (map_zero (mfderiv (𝓡 1) (𝓡 2)
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => x.1) u₀))
    · refine (congrArg _ (hBr (Fin.cast hE₂.symm 1) (Fin.cast hE.symm 2) (by simp [hE₁]))).trans
        ((hv (0, e (Fin.cast hE₂.symm 1))).trans ?_)
      simp [e]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => handleVec (x, EuclideanSpace.single 1 1))
        (map_zero (mfderiv (𝓡 1) (𝓡 2)
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => x.1) u₀))
  rw [hcols, Basis.det_apply, Matrix.det_succ_row_zero] at hd
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Basis.toMatrix_apply, Fin.succAbove, handleVec,
    pair, cx_eq, u₀] at hd
  linarith

/-- The framed great circle. -/
def frame : Manifold.FramedSphere.Embedding (Manifold.sphereOrientation 3) 1 2 where
  toFun p := frameFun (p.1, p.2.1)
  injective' p p' h := Prod.ext (Prod.ext_iff.1 (injective_frameFun h)).1
    (Subtype.ext (Prod.ext_iff.1 (injective_frameFun h)).2)
  exists_extension' :=
    ⟨frameFun, contMDiff_frameFun, fun _ => rfl, fun p => preservesAt_neg_frameFun (p.1, p.2.1)⟩

/-- A point of the 3-sphere nearer the great circle than the opposite one lies in the framed
circle. -/
theorem exists_frame_eq {x : S3} (hx : ‖wCoord x.1‖ ≤ ‖zCoord x.1‖) :
    ∃ p, frame.toFun p = x ∧
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = ‖wCoord x.1‖ / ‖zCoord x.1‖ := by
  have hs := norm_sq_eq x.1
  rw [norm_eq_of_mem_sphere, one_pow] at hs
  have hz : 0 < ‖zCoord x.1‖ := by
    rcases (norm_nonneg (zCoord x.1)).lt_or_eq with h | h
    · exact h
    · nlinarith [norm_nonneg (wCoord x.1), h.symm]
  let u : EuclideanSpace ℝ (Fin 2) := cx.symm (‖zCoord x.1‖⁻¹ • zCoord x.1)
  let v : EuclideanSpace ℝ (Fin 2) := cx.symm (conj (‖zCoord x.1‖⁻¹ • wCoord x.1))
  have hu : ‖u‖ = 1 := by
    simp only [u, LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hz.ne']
  have hv : ‖v‖ = ‖wCoord x.1‖ / ‖zCoord x.1‖ := by
    simp only [v, LinearIsometryEquiv.norm_map, RCLike.norm_conj, norm_smul, norm_inv, norm_norm,
      inv_mul_eq_div]
  refine ⟨(⟨u, mem_sphere_zero_iff_norm.2 hu⟩, ⟨v, mem_closedBall_zero_iff.2 (hv.le.trans
    ((div_le_one hz).2 hx))⟩), Subtype.ext ?_, hv⟩
  have hroot : √(1 + ‖v‖ ^ 2) = ‖zCoord x.1‖⁻¹ := by
    rw [hv, show 1 + (‖wCoord x.1‖ / ‖zCoord x.1‖) ^ 2 = (‖zCoord x.1‖⁻¹) ^ 2 by
      field_simp; linarith, Real.sqrt_sq (inv_nonneg.2 hz.le)]
  show tubeVec u v = x.1
  rw [tubeVec, hroot, inv_inv, show handleVec (u, v) = ‖zCoord x.1‖⁻¹ • x.1 by
    simp only [handleVec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, u,
      v, LinearIsometryEquiv.apply_symm_apply, Complex.conj_conj, pair_smul, pair_zCoord_wCoord],
    smul_smul, mul_inv_cancel₀ hz.ne', one_smul]

theorem core_frame : frame.coreᶜ = {x : S3 | wCoord x.1 ≠ 0} := by
  ext x
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_iff_not]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨u, rfl⟩
    show wCoord (tubeVec u.1 0) = 0
    rw [tubeVec, wCoord_smul, wCoord_handleVec, map_zero, map_zero, smul_zero]
  · obtain ⟨⟨u, v⟩, hp, hv⟩ := exists_frame_eq (x := x) (by rw [h, norm_zero]; exact norm_nonneg _)
    rw [h, norm_zero, zero_div, norm_eq_zero] at hv
    obtain rfl : v = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hv
    exact ⟨u, hp⟩

/-- A point of the standard tube of the great circle. -/
theorem coe_tube_zero (s : ℝ) (z : ℂ) :
    (Knot.SphereTube.tube 0 0 (s, z) : EuclideanSpace ℝ (Fin 4)) =
      (√(1 + ‖z‖ ^ 2))⁻¹ • pair (Complex.exp (s * Complex.I)) z := by
  show Knot.SphereTube.tubeFun 0 (s, z) = _
  simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist, pair,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end FloerAnalysis.UnknotTrace
