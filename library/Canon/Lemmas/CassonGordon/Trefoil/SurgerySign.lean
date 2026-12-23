/-
The map of the surgery keeps the standard orientation of the torus bundle.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.CassonGordon.Trefoil.BundleOrientation
import Canon.Lemmas.CassonGordon.Trefoil.SurgeryModel
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The orientation of the surgery

At a point of the bundle over a zero of `℘` the frame of the projection to the sphere is
triangular with complex blocks, so its determinant is positive.  This point lies outside the
squeezed tube, so the map of the surgery carries the lifted orientation to the standard one.

## Main results

* `Knot.CassonGordon.Hex.preservesAt_coverProj_coverPoint`: at the point.
* `Knot.CassonGordon.Hex.exists_surgeryModel`: the surgery with the standard orientation and
  the values on its meridian.
-/

open Set Filter Topology Metric
open SingularHomology (integralH1)
open Knot.IsZeroSurgeryOfLift
open scoped Manifold ContDiff Real PeriodPair
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- A point of space over a zero of `℘` on the torus. -/
def signPoint : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(toComplex.symm (fixedLift 1 / (1 - omega))) 0,
    (toComplex.symm (fixedLift 1 / (1 - omega))) 1, 0]

theorem torusCoord_signPoint : torusCoord signPoint = fixedLift 1 := by
  have h : pick 0 1 signPoint = toComplex.symm (fixedLift 1 / (1 - omega)) := by
    ext i
    fin_cases i <;> rfl
  rw [torusCoord, h, ContinuousLinearEquiv.apply_symm_apply,
    mul_div_cancel₀ _ one_sub_omega_ne_zero]

theorem signPoint_notMem : fixedLift 1 ∉ hexLattice := fun h => by
  have : fixedPoint 1 = 0 := by
    rw [fixedPoint, classOf, proj_eq_zero_iff, ContinuousLinearEquiv.apply_symm_apply]
    exact h
  rw [fixedPoint_eq] at this
  exact cusp_ne_zero this

theorem weierstrassP_signPoint : ℘[periods] (fixedLift 1) = 0 := by
  have := wp_cusp
  rwa [← classOf_two_add_omega_div, classOf, wp_proj,
    ContinuousLinearEquiv.apply_symm_apply] at this

theorem derivWeierstrassP_signPoint : periods.derivWeierstrassP (fixedLift 1) ≠ 0 := fun h => by
  have h' := deriv_sq signPoint_notMem
  rw [h, weierstrassP_signPoint] at h'
  exact g₃_ne_zero (by simpa using h'.symm)

theorem torusPoint_signPoint : torusPoint (proj signPoint) ≠ 0 := by
  rw [torusPoint_proj, torusCoord_signPoint]
  exact proj_toComplex_symm_notMem signPoint_notMem

/-- The first coordinate of the triple in space. -/
def tripleZLift (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  rotation (2 * π * x 2) ^ 3 * coefZ * periods.derivWeierstrassP (torusCoord x)

/-- The second coordinate of the triple in space. -/
def tripleWLift (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  rotation (2 * π * x 2) ^ 2 * coefW * ℘[periods] (torusCoord x)

theorem tripleZ_proj (x : EuclideanSpace ℝ (Fin 3)) : tripleZ (proj x) = tripleZLift x := by
  simp only [tripleZ, tripleZLift, torusPoint_proj, wpd_proj,
    ContinuousLinearEquiv.apply_symm_apply, timePoint_proj, rotation]

theorem tripleW_proj (x : EuclideanSpace ℝ (Fin 3)) : tripleW (proj x) = tripleWLift x := by
  simp only [tripleW, tripleWLift, torusPoint_proj, wp_proj,
    ContinuousLinearEquiv.apply_symm_apply, timePoint_proj, rotation]

/-- **At the point the projection of the identification keeps the standard orientation.** -/
theorem preservesAt_coverProj_coverPoint :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      (fun x => coverProj (coverPoint (toBundle (proj x)))) signPoint := by
  set x₀ := signPoint
  set c := fixedLift 1
  have hev : ∀ᶠ x in 𝓝 x₀, torusPoint (proj x) ≠ 0 :=
    (isOpen_ne.preimage continuous_torusPoint_proj).mem_nhds torusPoint_signPoint
  set f : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => coverProj (coverPoint (toBundle (proj x)))
  set U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun x => unitPoint (tripleZLift x) (tripleWLift x)
  have hfU : (fun x => (f x : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 x₀] U :=
    hev.mono fun x hx => by
      show (coverLift (proj x) : EuclideanSpace ℝ (Fin 4) × ℂ).1 = _
      rw [coe_coverLift hx]
      simp only [coverVal, tripleZ_proj, tripleW_proj, U]
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x₀ :=
    ((cutOut.contMDiff_proj 2).mdifferentiableAt (by simp)).comp x₀
      ((isLocalDiffeomorphAt_coverChart torusPoint_signPoint).contMDiffAt.mdifferentiableAt
        (by simp))
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hf, hfU.fderiv_eq,
    show (f x₀ : EuclideanSpace ℝ (Fin 4)) = U x₀ from hfU.self_of_nhds]
  have hne : tripleZLift x₀ ≠ 0 ∨ tripleWLift x₀ ≠ 0 := by
    rw [← tripleZ_proj, ← tripleW_proj]
    exact triple_ne_zero torusPoint_signPoint
  have hUd : DifferentiableAt ℝ U x₀ :=
    ((contDiffAt_coverVal torusPoint_signPoint).fst.congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp only [coverVal, tripleZ_proj, tripleW_proj, U]
        )).differentiableAt (by simp)
  set z₀ := coefZ * periods.derivWeierstrassP c with hz₀
  have hZ : tripleZLift x₀ = z₀ := by
    have h2 : x₀ 2 = 0 := by simp [x₀, signPoint]
    simp only [tripleZLift, h2, torusCoord_signPoint, x₀, c, z₀]
    simp [rotation]
  have hW : tripleWLift x₀ = 0 := by
    simp [tripleWLift, x₀, torusCoord_signPoint, weierstrassP_signPoint]
  have hz0 : z₀ ≠ 0 := mul_ne_zero coefZ_ne_zero derivWeierstrassP_signPoint
  set μ := scale z₀ 0
  have hμ : 0 < μ := scale_pos (.inl hz0)
  set β₀ := coefW * periods.derivWeierstrassP c * (1 - omega) with hβ₀
  have hβ : β₀ ≠ 0 := mul_ne_zero (mul_ne_zero coefW_ne_zero derivWeierstrassP_signPoint)
    one_sub_omega_ne_zero
  -- along a line
  have hline : ∀ v : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun s : ℝ => x₀ + s • v) v 0 := fun v =>
    by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hcurve : ∀ (v : EuclideanSpace ℝ (Fin 3)) (D : EuclideanSpace ℝ (Fin 4)),
      HasDerivAt (fun s : ℝ => U (x₀ + s • v)) D 0 → fderiv ℝ U x₀ v = D := fun v D h =>
    (hUd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline v) (by simp)).unique h
  -- the time
  have h2 : fderiv ℝ U x₀ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      point ((μ : ℂ) ^ 3 * z₀ * ((6 * π : ℝ) * Complex.I)) 0 := by
    refine hcurve _ _ ?_
    have hr : HasDerivAt (fun s : ℝ => rotation (2 * π * s)) ((2 * π : ℝ) * Complex.I) 0 := by
      simpa [rotation] using
        ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)).ofReal_comp).mul_const Complex.I).cexp
    have hd : HasDerivAt (fun s : ℝ => point ((μ : ℂ) ^ 3 * (rotation (2 * π * s) ^ 3 * z₀)) 0)
        (point ((μ : ℂ) ^ 3 * z₀ * ((6 * π : ℝ) * Complex.I)) 0) 0 := by
      refine hasDerivAt_point ?_ (hasDerivAt_const _ _)
      exact (((hr.fun_pow 3).mul_const z₀).const_mul _).congr_deriv
        (by simp [rotation]; ring)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    have ht : torusCoord (x₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = c := by
      rw [show c = torusCoord x₀ from torusCoord_signPoint.symm]
      simp [torusCoord, pick, x₀, toComplex_apply]
    have hs2 : (x₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = s := by
      simp [x₀, signPoint]
    have hn : Complex.normSq (rotation (2 * π * s) ^ 3 * z₀) = Complex.normSq z₀ := by
      simp [Complex.normSq_eq_norm_sq (rotation _), norm_rotation]
    simp only [U, unitPoint, tripleZLift, tripleWLift, ht, hs2, show ℘[periods] c = 0 from
      weierstrassP_signPoint, mul_zero]
    rw [mul_assoc (rotation (2 * π * s) ^ 3), ← hz₀]
    simp only [scale, hn, μ]
  -- the torus
  have hT : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → ∃ α : ℂ,
      fderiv ℝ U x₀ v = point α ((μ : ℂ) ^ 2 * (β₀ * toComplex (pick 0 1 v))) := by
    intro v hv
    set d := (1 - omega) * toComplex (pick 0 1 v)
    have ht : ∀ s : ℝ, torusCoord (x₀ + s • v) = c + (s : ℂ) * d := fun s => by
      rw [show c = torusCoord x₀ from torusCoord_signPoint.symm]
      simp [torusCoord, pick, x₀, toComplex_apply, d]
      ring
    have hs2 : ∀ s : ℝ, (x₀ + s • v) 2 = 0 := fun s => by simp [x₀, signPoint, hv]
    have hc : HasDerivAt (fun s : ℝ => c + (s : ℂ) * d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const d).const_add c
    have hP : HasDerivAt (fun s : ℝ => coefW * ℘[periods] (c + (s : ℂ) * d))
        (β₀ * toComplex (pick 0 1 v)) 0 := by
      refine (((hasDerivAt signPoint_notMem).comp_of_eq (0 : ℝ) hc (by simp [c])).const_mul
        coefW).congr_deriv ?_
      simp only [β₀, d, c]
      ring
    have hQ : HasDerivAt (fun s : ℝ => coefZ * periods.derivWeierstrassP (c + (s : ℂ) * d))
        (coefZ * (deriv periods.derivWeierstrassP c * d)) 0 :=
      ((differentiableAt_deriv signPoint_notMem).hasDerivAt.comp_of_eq (0 : ℝ) hc
        (by simp [c])).const_mul coefZ
    have hS : DifferentiableAt ℝ (fun s : ℝ => scale (coefZ * periods.derivWeierstrassP
        (c + (s : ℂ) * d)) (coefW * ℘[periods] (c + (s : ℂ) * d))) 0 := by
      refine DifferentiableAt.comp (g := fun q : ℂ × ℂ => scale q.1 q.2) (0 : ℝ) ?_
        (hQ.differentiableAt.prodMk hP.differentiableAt)
      refine (contDiffAt_scale (z := _) (w := _) ?_).differentiableAt (by simp)
      left
      simpa [c] using mul_ne_zero coefZ_ne_zero derivWeierstrassP_signPoint
    have hS' := hS.hasDerivAt.ofReal_comp
    have hd := hasDerivAt_point ((hS'.fun_pow 3).fun_mul hQ) ((hS'.fun_pow 2).fun_mul hP)
    have hU : fderiv ℝ U x₀ v = _ := hcurve v _ (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        simp [U, unitPoint, tripleZLift, tripleWLift, ht, hs2, rotation]))
    refine ⟨_, hU.trans (congrArg (point _) ?_)⟩
    simp [c, weierstrassP_signPoint, μ, z₀]
  obtain ⟨α₀, h0⟩ := hT (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)
  obtain ⟨α₁, h1⟩ := hT (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (by simp)
  have hU0 : U x₀ = point ((μ : ℂ) ^ 3 * z₀) 0 := by
    simp [U, unitPoint, hZ, hW, μ]
  have hp0 : toComplex (pick 0 1 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) = 1 := by
    simp [pick, toComplex_apply]
  have hp1 : toComplex (pick 0 1 (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = omega := by
    simp [pick, toComplex_apply]
  rw [hp0, mul_one] at h0
  rw [hp1] at h1
  have hfam : (Fin.cons (U x₀) fun j : Fin 3 => fderiv ℝ U x₀ (EuclideanSpace.single j (1 : ℝ)) :
      Fin 4 → EuclideanSpace ℝ (Fin 4)) = ![point ((μ : ℂ) ^ 3 * z₀) 0,
      point α₀ ((μ : ℂ) ^ 2 * β₀), point α₁ ((μ : ℂ) ^ 2 * (β₀ * omega)),
      point ((μ : ℂ) ^ 3 * z₀ * ((6 * π : ℝ) * Complex.I)) 0] := by
    funext i
    fin_cases i
    · exact hU0
    · exact h0
    · exact h1
    · exact h2
  rw [hfam]
  set Z := (μ : ℂ) ^ 3 * z₀
  set B := (μ : ℂ) ^ 2 * β₀
  have hB : (μ : ℂ) ^ 2 * (β₀ * omega) = B * omega := by simp only [B]; ring
  rw [hB]
  have hZ0 : Z ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hμ.ne')) hz0
  have hB0 : B ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hμ.ne')) hβ
  have hdet : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![point Z 0, point α₀ B,
      point α₁ (B * omega), point (Z * ((6 * π : ℝ) * Complex.I)) 0] =
        6 * π * Complex.normSq Z * (Complex.normSq B * omega.im) := by
    rw [Module.Basis.det_apply, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, Module.Basis.toMatrix_apply,
      point, Complex.normSq_apply]
    ring
  rw [hdet]
  exact mul_pos (mul_pos (by positivity) (Complex.normSq_pos.2 hZ0))
    (mul_pos (Complex.normSq_pos.2 hB0) omega_im_pos)

theorem toBundle_signPoint_notMem_core : toBundle (proj signPoint) ∉ core :=
  fun h => torusPoint_signPoint (toBundle_mem_core.1 h)

theorem coverPoint_signPoint_notMem_tube :
    coverPoint (toBundle (proj signPoint)) ∉
      liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1) := by
  rintro ⟨q, ⟨-, hq⟩, he⟩
  have hq2 : ‖q.2‖ < 2 := (mem_closedBall_zero_iff.1 hq).trans_lt one_lt_two
  have h := congrArg (fun x : Cover => sndC (x : EuclideanSpace ℝ (Fin 4) × ℂ).1) he
  rw [coverPoint_toBundle] at h
  simp only [coe_liftPoint hq2, coe_coverLift torusPoint_signPoint, liftVal, coverVal, unitPoint,
    sndC_point, tripleW_proj, tripleWLift, torusCoord_signPoint, weierstrassP_signPoint,
    mul_zero] at h
  have hw : liftW ((q.1 : ℂ), q.2) ≠ 0 := liftW_ne_zero (Circle.coe_ne_zero _)
    (liftEta_mem (Circle.norm_coe _) hq2)
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (scale_pos (.inr hw)).ne')) hw h

theorem isConnected_preimage_carrier_compl :
    IsConnected ((coverProj ⁻¹' knot.carrier)ᶜ : Set Cover) :=
  cutOut.isConnected_preimage_compl 2

/-- **The map of the surgery carries the lifted orientation to the standard one.** -/
theorem preservesAt_surgeryMap {o : Manifold.Orientation (𝓡 3) Cover}
    (h : IsSmoothCyclicBranchedCover 2 knot o coverProj)
    {oN : Manifold.Orientation (𝓡 3) Bundle}
    (hN : (Manifold.FlatTorus.orientation 3).Preserves oN toBundle) :
    ∀ x ∈ surgeryMap.source, o.PreservesAt oN surgeryMap x := by
  set y₀ := toBundle (proj signPoint)
  have hy : y₀ ∉ core := toBundle_signPoint_notMem_core
  have hK := coverPoint_signPoint_notMem_tube
  have hproj := Manifold.FlatTorus.preserves_proj 3 signPoint
  have hprojd : MDifferentiableAt (𝓡 3) (𝓡 3) (proj : _ → FlatTorus 3) signPoint :=
    (Manifold.FlatTorus.contMDiff_proj (1 : WithTop ℕ∞)).mdifferentiableAt (by simp)
  have hj : (Manifold.Orientation.euclidean 3).PreservesAt oN (toBundle ∘ proj) signPoint :=
    (hN _).comp hproj (contMDiff_toBundle.mdifferentiableAt (by simp)) hprojd
  have hcd : MDifferentiableAt (𝓡 3) (𝓡 3) coverPoint y₀ :=
    (isLocalDiffeomorphAt_coverPoint hy).contMDiffAt.mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt (𝓡 3) (𝓡 3) coverProj (coverPoint y₀) :=
    (cutOut.contMDiff_proj 2).mdifferentiableAt (by simp)
  have hg : oN.PreservesAt (Manifold.sphereOrientation 3) (coverProj ∘ coverPoint) y₀ :=
    Manifold.Orientation.PreservesAt.of_comp_right (j := toBundle ∘ proj) (w := signPoint)
      (ψ := coverProj ∘ coverPoint) hj preservesAt_coverProj_coverPoint
      (hpd.comp y₀ hcd) ((contMDiff_toBundle.mdifferentiableAt (by simp)).comp signPoint hprojd)
  have hmem : coverPoint y₀ ∈ surgeryMap.source := by
    rw [surgeryMap_source, mem_preimage_carrier_compl]
    exact coverPoint_snd_ne_zero hy
  have hoff : coverProj (coverPoint y₀) ∉ knot.carrier := by
    intro h'
    exact coverPoint_snd_ne_zero hy ((cutOut.proj_mem_carrier_iff 2 _).1 h')
  have hc : oN.PreservesAt o coverPoint y₀ :=
    Manifold.Orientation.PreservesAt.of_comp_left (h.2.2.2 _ hoff) hg hpd hcd
  have hclosed : IsClosed (liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)) := by
    refine ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn ?_).isClosed
    rw [← coe_liftTube]
    exact liftTube.contMDiffOn_toFun.continuousOn.mono fun q hq =>
      mem_liftTube_source ((mem_closedBall_zero_iff.1 hq.2).trans_lt one_lt_two)
  have hid : (id : Bundle → Bundle) =ᶠ[𝓝 y₀] surgeryMap ∘ coverPoint := by
    filter_upwards [isClosed_core.isOpen_compl.mem_nhds hy,
      hcd.continuousAt.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hK)] with y h1 h2
    exact (surgeryMap_coverPoint h1 h2).symm
  have hψ : o.PreservesAt oN surgeryMap (coverPoint y₀) :=
    Manifold.Orientation.PreservesAt.of_comp_right hc
      ((Manifold.Orientation.preservesAt_id oN y₀).congr_of_eventuallyEq hid)
      (surgeryMap.mdifferentiableAt (by simp) hmem) hcd
  intro x hx
  exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected surgeryMap.open_source
    (surgeryMap_source.symm ▸ isConnected_preimage_carrier_compl.isPreconnected)
    (surgeryMap.contMDiffOn_toFun.of_le (by simp))
    (fun x hx => (surgeryMap.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx).bijective_mfderiv (by simp))
    hmem hψ hx

/-- **The bundle with its standard orientation is the zero surgery along the lift.** -/
theorem exists_surgeryModel {o : Manifold.Orientation (𝓡 3) Cover}
    (h : IsSmoothCyclicBranchedCover 2 knot o coverProj)
    {oN : Manifold.Orientation (𝓡 3) Bundle}
    (hN : (Manifold.FlatTorus.orientation 3).Preserves oN toBundle) :
    ∃ (μ : integralH1 Bundle) (e : ℤ),
      IsLiftMeridian knot o coverProj oN surgeryInclusion μ ∧ e * e = 1 ∧
        bundleCharacter μ = 0 ∧ bundleDegree μ = e :=
  exists_isLiftMeridian_surgery h (preservesAt_surgeryMap h hN)

end Knot.CassonGordon.Hex

end
