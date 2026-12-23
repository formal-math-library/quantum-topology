/-
Bounds on the potential of the representative of a section at the three ends of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndWeight
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIndex

/-!
# The potential of a representative at the ends

Late at an end of the triangle the potential of the representative of a section, at the middle
corner read in the coordinates there, differs from that of the zero section by the value of the
section and its derivative in the coordinates of that end: the coefficients have derivatives in
the value that are bounded uniformly in the point.

## Main results

* `FarFloer.Signs.exists_norm_potential_sub_le`: the two ends of the strip.
* `FarFloer.Signs.exists_norm_cornerRep_potential_sub_le`: the middle corner.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric HeegaardFloer FloerAnalysis Complex
open FarFloer.ContactIndependence (frameStructure cornerRep cornerPoint cornerDerivative scaleBy)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {ρ R : ℝ}

/-- The norm of the factor `Re κ - Im κ a`. -/
theorem norm_cornerFactor_le (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (κ : ℂ) :
    ‖Punctured.cornerFactor a κ‖ ≤ ‖κ‖ * (1 + ‖a‖) := by
  rw [Punctured.cornerFactor, mul_add, mul_one]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (abs_re_le_norm κ)
  · exact mul_le_mul_of_nonneg_right (abs_im_le_norm κ) (norm_nonneg a)

/-- Late at an end of the strip the cutoff away from the origin is one. -/
theorem mainCut_eq_one_of_one_le {p : ℝ × ℝ} (hp : 1 ≤ |p.2|) :
    FloerAnalysis.mainCut Punctured.hole ({0} : Finset ℝ) p = 1 := by
  refine Punctured.mainCut_eq_one (by norm_num) (by norm_num) fun c hc => ?_
  rw [Finset.mem_singleton.1 hc, cornerSize_zero]
  have h1 : Real.exp (-(π * |p.2|)) ≤ 1 / 2 := by
    have h := Real.exp_le_exp.2 (show -(π * |p.2|) ≤ -(1 : ℝ) by nlinarith [Real.pi_gt_three])
    have h2 := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg 1, inv_eq_one_div] at h
    exact h.trans (one_div_le_one_div_of_le two_pos (by linarith))
  have h2 : 2 ≤ Real.exp (π * |p.2|) := by
    have := Real.add_one_le_exp (π * |p.2|)
    nlinarith [Real.pi_gt_three]
  have hn := ContactIndependence.norm_halfPlanePoint p
  have key : (1 : ℝ) / 2 ≤ ‖ContactIndependence.halfPlanePoint p - 1‖ := by
    rcases le_or_gt 0 p.2 with h | h
    · have := norm_sub_norm_le (1 : ℂ) (ContactIndependence.halfPlanePoint p)
      rw [norm_one, hn, norm_sub_rev] at this
      rw [abs_of_nonneg h] at h1
      linarith
    · have := norm_sub_norm_le (ContactIndependence.halfPlanePoint p) 1
      rw [norm_one, hn] at this
      rw [abs_of_neg h] at h2
      rw [mul_neg] at h2
      linarith
  nlinarith [norm_nonneg (ContactIndependence.halfPlanePoint p - 1)]

/-- The quotient of the two derivatives of changes of coordinates at the middle corner. -/
def cornerRatio (q : ℝ × ℝ) : ℂ :=
  ContactIndependence.halfPlanePoint q / (ContactIndependence.halfPlanePoint q + 1)

/-- **The derivative of the coordinates of the middle corner** is the inverse of that of the
coordinate at the puncture times the quotient. -/
theorem cornerDerivative_eq {q : ℝ × ℝ} (hq : q.2 < 0) :
    cornerDerivative q = cornerRatio q *
      (cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q)))⁻¹ := by
  rw [cornerDeriv, cornerExp_zero, ContactIndependence.halfPlanePoint_cornerPoint hq, cornerRatio,
    cornerDerivative]
  have h1 := ContactIndependence.add_one_ne_zero hq
  have h2 := ContactIndependence.sub_one_ne_zero hq
  have h3 : ContactIndependence.halfPlanePoint q ^ 2 - 1 ≠ 0 := by
    rw [show ContactIndependence.halfPlanePoint q ^ 2 - 1 =
      (ContactIndependence.halfPlanePoint q - 1) * (ContactIndependence.halfPlanePoint q + 1)
      by ring]
    exact mul_ne_zero h2 h1
  field_simp
  ring

/-- Early at the middle corner the quotient lies between a half and two. -/
theorem norm_cornerRatio_le {q : ℝ × ℝ} (hq : q.2 ≤ -1) :
    1 / 2 ≤ ‖cornerRatio q‖ ∧ ‖cornerRatio q‖ ≤ 2 := by
  have hn := ContactIndependence.norm_halfPlanePoint q
  have h2 : 2 ≤ ‖ContactIndependence.halfPlanePoint q‖ := by
    rw [hn]
    have := Real.add_one_le_exp (-(π * q.2))
    nlinarith [Real.pi_gt_three]
  set w := ContactIndependence.halfPlanePoint q
  have hlo := norm_sub_norm_le w (-1)
  have hup := norm_add_le w 1
  simp only [sub_neg_eq_add, norm_neg, norm_one] at hlo hup
  rw [cornerRatio, norm_div, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> linarith

/-- A map with derivatives in the value bounded uniformly in the point: bounds on a smaller ball
for the values, the derivative and the variation of both. -/
theorem exists_fibre_bounds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) → G}
    (h : Punctured.HasFibreBounds ({0} : Finset ℝ) univ ρ f)
    (hf : ∀ x ∈ FloerAnalysis.triangleStrip, ContDiffOn ℝ ∞ (f x) (univ ×ˢ ball 0 ρ)) {r : ℝ}
    (hr : r < ρ) : ∃ B, 0 ≤ B ∧ ∀ x ∈ FloerAnalysis.triangleStrip, ∀ v, ‖v‖ ≤ r →
      DifferentiableAt ℝ (fun w => f x (0, w)) v ∧ ‖f x (0, v)‖ ≤ B ∧
      ‖fderiv ℝ (fun w => f x (0, w)) v‖ ≤ B ∧ ∀ v', ‖v'‖ ≤ r →
        ‖f x (0, v) - f x (0, v')‖ ≤ B * ‖v - v'‖ ∧
        ‖fderiv ℝ (fun w => f x (0, w)) v - fderiv ℝ (fun w => f x (0, w)) v'‖ ≤
          B * ‖v - v'‖ := by
  obtain ⟨B₀, hB₀⟩ := h {0} (subset_univ _) isCompact_singleton r hr 0
  obtain ⟨B₁, hB₁⟩ := h {0} (subset_univ _) isCompact_singleton r hr 1
  obtain ⟨B₂, hB₂⟩ := h {0} (subset_univ _) isCompact_singleton r hr 2
  set B := max (max |B₀| |B₁|) |B₂|
  refine ⟨B, le_max_of_le_right (abs_nonneg _), fun x hx => ?_⟩
  set F := f x
  set ι := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (Fin d → ℂ)
  have hι : ‖ι‖ ≤ 1 := ι.opNorm_le_bound zero_le_one fun w => by simp [ι]
  have hx' : x ∈ Punctured.puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero.symm ▸ hx
  have hU : IsOpen ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ ball (0 : Fin d → ℂ) ρ) :=
    isOpen_univ.prod isOpen_ball
  have hmem : ∀ w : Fin d → ℂ, ‖w‖ ≤ r →
      ((0 : EuclideanSpace ℝ (Fin 0)), w) ∈ univ ×ˢ ball (0 : Fin d → ℂ) ρ :=
    fun w hw => ⟨mem_univ _, mem_ball_zero_iff.2 (hw.trans_lt hr)⟩
  have hat : ∀ w, ‖w‖ ≤ r → ContDiffAt ℝ ∞ F (0, w) := fun w hw =>
    (hf x hx).contDiffAt (hU.mem_nhds (hmem w hw))
  have hd : ∀ w, ‖w‖ ≤ r → HasFDerivAt (fun w => F (0, w)) ((fderiv ℝ F (0, w)).comp ι) w :=
    fun w hw => ((hat w hw).differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right 0 w)
  have hbd : ∀ {b : ℝ} {n : ℕ}, (∀ z ∈ ({(0 : EuclideanSpace ℝ (Fin 0))} : Set _) ×ˢ
      closedBall (0 : Fin d → ℂ) r, ‖iteratedFDeriv ℝ n F z‖ ≤ b) → ∀ w, ‖w‖ ≤ r →
        ‖iteratedFDeriv ℝ n F (0, w)‖ ≤ |b| := fun hb w hw =>
    (hb _ ⟨mem_singleton _, mem_closedBall_zero_iff.2 hw⟩).trans (le_abs_self _)
  have b₁ : ∀ w, ‖w‖ ≤ r → ‖fderiv ℝ F (0, w)‖ ≤ B := fun w hw => by
    rw [← norm_iteratedFDeriv_one]
    exact (hbd (hB₁ x hx') w hw).trans (le_max_of_le_left (le_max_right _ _))
  have b₂ : ∀ w, ‖w‖ ≤ r → ‖fderiv ℝ (fderiv ℝ F) (0, w)‖ ≤ B := fun w hw => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hbd (hB₂ x hx') w hw).trans (le_max_right _ _)
  have hconv : Convex ℝ (closedBall (0 : Fin d → ℂ) r) := convex_closedBall 0 r
  intro v hv
  refine ⟨(hd v hv).differentiableAt, ?_, ?_, fun v' hv' => ⟨?_, ?_⟩⟩
  · exact (le_of_eq norm_iteratedFDeriv_zero.symm).trans
      ((hbd (hB₀ x hx') v hv).trans (le_max_of_le_left (le_max_left _ _)))
  · rw [(hd v hv).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hι).trans (b₁ v hv))
  · refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hd w (mem_closedBall_zero_iff.1 hw)).hasFDerivWithinAt) (fun w hw => ?_)
      (mem_closedBall_zero_iff.2 hv') (mem_closedBall_zero_iff.2 hv)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hι).trans (b₁ w (mem_closedBall_zero_iff.1 hw)))
  · rw [(hd v hv).fderiv, (hd v' hv').fderiv, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hι).trans ?_)
    refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => fderiv ℝ F (0, w)) (f' := fun w => (fderiv ℝ (fderiv ℝ F) (0, w)).comp ι)
      (fun w hw => ?_) (fun w hw => ?_) (mem_closedBall_zero_iff.2 hv')
      (mem_closedBall_zero_iff.2 hv)
    · have h2 : ContDiffAt ℝ 1 (fderiv ℝ F) (0, w) :=
        (hat w (mem_closedBall_zero_iff.1 hw)).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
      exact ((h2.differentiableAt (by norm_num)).hasFDerivAt.comp w
        (hasFDerivAt_prodMk_right 0 w)).hasFDerivWithinAt
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hι).trans (b₂ w (mem_closedBall_zero_iff.1 hw)))

/-- The quotient carried through the potential at the middle corner, for the transform `Z` of the
term of order zero by the factor `κ`. -/
theorem norm_cornerFactor_potential_sub_le {A A₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {DA : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {DB DB₀ DZ DZ₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b w : Fin d → ℂ} {μ κ : ℂ} {M e δ : ℝ}
    (hsq : ∀ η, A (A η) = -η) (hsq₀ : ∀ η, A₀ (A₀ η) = -η) (hM : 1 ≤ M) (he : 0 ≤ e)
    (hμ : ‖μ‖ ≤ 2) (hA : ‖A‖ ≤ M) (hA₀ : ‖A - A₀‖ ≤ M * e) (hDA : ‖DA‖ ≤ M)
    (hb : ‖κ‖ * ‖b‖ ≤ M * e) (hw : ‖κ‖ * ‖w‖ ≤ δ) (hDZ₀ : ‖DZ₀‖ ≤ M) (hDZ : ‖DZ - DZ₀‖ ≤ M * e)
    (hZ : ∀ η, Punctured.cornerFactor A κ (DB η) = DZ η + κ.im • DA η b)
    (hZ₀ : ∀ η, Punctured.cornerFactor A₀ κ (DB₀ η) = DZ₀ η) (η : Fin d → ℂ) :
    ‖Punctured.cornerFactor A (μ * κ) (DA η w + DB η) -
        Punctured.cornerFactor A₀ (μ * κ) (DB₀ η)‖ ≤ 16 * M ^ 3 * (e + δ) * ‖η‖ := by
  have hd : 0 ≤ δ := (by positivity : (0 : ℝ) ≤ ‖κ‖ * ‖w‖).trans hw
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hMe : 0 ≤ M * e := mul_nonneg hM0 he
  rw [← Punctured.cornerFactor_cornerFactor hsq, ← Punctured.cornerFactor_cornerFactor hsq₀,
    map_add (Punctured.cornerFactor A κ), hZ, hZ₀]
  set x := Punctured.cornerFactor A κ (DA η w) + (DZ η + κ.im • DA η b)
  have hx : ‖x - DZ₀ η‖ ≤ 2 * M ^ 2 * (e + δ) * ‖η‖ := by
    rw [show x - DZ₀ η = Punctured.cornerFactor A κ (DA η w) +
      ((DZ - DZ₀) η + κ.im • DA η b) by simp only [x, sub_apply]; abel]
    have t1 : ‖Punctured.cornerFactor A κ (DA η w)‖ ≤ 2 * M * M * δ * ‖η‖ := by
      calc ‖Punctured.cornerFactor A κ (DA η w)‖
          ≤ ‖κ‖ * (2 * M) * (‖DA‖ * ‖η‖ * ‖w‖) :=
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
              ((norm_cornerFactor_le A κ).trans (by gcongr; linarith)) (DA.le_opNorm₂ η w)
              (norm_nonneg _) (by positivity)))
        _ = 2 * M * ‖DA‖ * (‖κ‖ * ‖w‖) * ‖η‖ := by ring
        _ ≤ 2 * M * M * δ * ‖η‖ := by gcongr
    have t2 : ‖(DZ - DZ₀) η‖ ≤ M * e * ‖η‖ := ((DZ - DZ₀).le_opNorm η).trans (by gcongr)
    have t3 : ‖κ.im • DA η b‖ ≤ M * (M * e) * ‖η‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |κ.im| * ‖DA η b‖ ≤ ‖κ‖ * (‖DA‖ * ‖η‖ * ‖b‖) :=
            mul_le_mul (abs_im_le_norm κ) (DA.le_opNorm₂ η b) (norm_nonneg _) (norm_nonneg _)
        _ = ‖DA‖ * (‖κ‖ * ‖b‖) * ‖η‖ := by ring
        _ ≤ M * (M * e) * ‖η‖ := by gcongr
    have t4 : M * e * ‖η‖ ≤ M * (M * e) * ‖η‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hMe hM) (norm_nonneg η)
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans ?_
    nlinarith [t1, t2, t3, t4]
  rw [show Punctured.cornerFactor A μ x - Punctured.cornerFactor A₀ μ (DZ₀ η) =
      Punctured.cornerFactor A μ (x - DZ₀ η) + (-μ.im) • (A - A₀) (DZ₀ η) by
    simp only [Punctured.cornerFactor_apply, map_sub, sub_apply]; module]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖Punctured.cornerFactor A μ (x - DZ₀ η)‖ ≤
      2 * (2 * M) * (2 * M ^ 2 * (e + δ) * ‖η‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((norm_cornerFactor_le A μ).trans (by gcongr; linarith)) hx (norm_nonneg _) (by positivity))
  have h2 : ‖(-μ.im) • (A - A₀) (DZ₀ η)‖ ≤ 2 * (M * e * (M * ‖η‖)) := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_mul ((abs_im_le_norm μ).trans hμ)
      (((A - A₀).le_opNorm _).trans (mul_le_mul hA₀
        ((DZ₀.le_opNorm η).trans (mul_le_mul_of_nonneg_right hDZ₀ (norm_nonneg _)))
        (norm_nonneg _) hMe))
      (norm_nonneg _) zero_le_two
  refine (add_le_add h1 h2).trans ?_
  calc 2 * (2 * M) * (2 * M ^ 2 * (e + δ) * ‖η‖) + 2 * (M * e * (M * ‖η‖))
      = 8 * M ^ 3 * (e + δ) * ‖η‖ + 2 * M ^ 2 * e * ‖η‖ := by ring
    _ ≤ 8 * M ^ 3 * (e + δ) * ‖η‖ + 8 * M ^ 3 * (e + δ) * ‖η‖ := by
        gcongr
        · norm_num
        · norm_num
        · linarith
    _ = _ := by ring

/-- Deep at the middle corner the coordinate at the puncture is small and the cutoff there is
one. -/
theorem corner_deep {q : ℝ × ℝ} (hq : q.2 ≤ -|R| - 3) :
    cornerSize 0 (equivRealProdCLM.symm (cornerPoint q)) ≤ Real.exp (-(2 * π * R)) ∧
      punctureCut Punctured.hole 0 (cornerPoint q) = 1 := by
  have hq0 : q.2 < 0 := by linarith [abs_nonneg R]
  have e : cornerSize 0 (equivRealProdCLM.symm (cornerPoint q)) =
      (2 / ‖ContactIndependence.halfPlanePoint q + 1‖) ^ 2 := by
    rw [cornerSize_zero, ContactIndependence.halfPlanePoint_cornerPoint hq0,
      div_sub_one (ContactIndependence.add_one_ne_zero hq0), norm_div,
      show ContactIndependence.halfPlanePoint q - 1 - (ContactIndependence.halfPlanePoint q + 1) =
        -2 by ring]
    simp
  have hE : Real.exp (-(π * q.2)) ≤ 1 + ‖ContactIndependence.halfPlanePoint q + 1‖ := by
    have := norm_sub_norm_le (ContactIndependence.halfPlanePoint q) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, ContactIndependence.norm_halfPlanePoint] at this
    linarith
  have h4 : 4 ≤ Real.exp π := by
    have := Real.add_one_le_exp π
    linarith [Real.pi_gt_three]
  have h : Real.exp (π * |R|) * (Real.exp π * Real.exp π * Real.exp π) ≤
      Real.exp (-(π * q.2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h64 : (64 : ℝ) ≤ Real.exp π * Real.exp π * Real.exp π :=
    le_trans (by norm_num) (mul_le_mul (mul_le_mul h4 h4 (by norm_num) (Real.exp_pos π).le) h4
      (by norm_num) (by positivity))
  have h1 := Real.one_le_exp (show 0 ≤ π * |R| by positivity)
  have hN : 63 * Real.exp (π * |R|) ≤ ‖ContactIndependence.halfPlanePoint q + 1‖ := by
    nlinarith [mul_le_mul_of_nonneg_left h64 (Real.exp_pos (π * |R|)).le]
  have hs : cornerSize 0 (equivRealProdCLM.symm (cornerPoint q)) ≤
      (2 / (63 * Real.exp (π * |R|))) ^ 2 := by
    rw [e]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left zero_le_two (by positivity) hN) 2
  refine ⟨hs.trans ?_, profile_of_le (by norm_num) (hs.trans ?_)⟩
  · refine le_trans ?_ (Real.exp_le_exp.2 (show -(2 * π * |R|) ≤ -(2 * π * R) by
      nlinarith [Real.pi_pos, le_abs_self R]))
    rw [show -(2 * π * |R|) = -(π * |R|) + -(π * |R|) by ring, Real.exp_add, Real.exp_neg,
      ← pow_two, ← one_div]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith [Real.exp_pos (π * |R|)]
  · refine (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left zero_le_two (by norm_num : (0 : ℝ) < 63)
        (le_mul_of_one_le_right (by norm_num) h1)) 2).trans (by norm_num)

/-- The derivative in time at a point of the middle corner is at most that in the coordinates
there divided by the derivative of the change of coordinates. -/
theorem norm_cornerDerivative_mul_le {f : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (hq0 : q.2 < 0)
    (hdf : DifferentiableWithinAt ℝ f HeegaardFloer.strip (cornerPoint q)) :
    ‖cornerDerivative q‖ * ‖fderivWithin ℝ f HeegaardFloer.strip (cornerPoint q) (0, 1)‖ ≤
      ‖fderivWithin ℝ (f ∘ cornerPoint) HeegaardFloer.strip q‖ := by
  set k := cornerDerivative q
  have hkn : 0 < ‖k‖ := norm_pos_iff.2 (cornerDerivative_ne_zero hq0)
  have h := fderivWithin_comp_cornerPoint hq hq0 hdf (k.im / ‖k‖, k.re / ‖k‖)
  have e : k.re * (k.re / ‖k‖) + k.im * (k.im / ‖k‖) = ‖k‖ := by
    field_simp
    rw [Complex.sq_norm k, Complex.normSq_apply]
    ring
  rw [show k.re * (k.im / ‖k‖) - k.im * (k.re / ‖k‖) = 0 by ring, zero_smul, zero_add, e] at h
  rw [← norm_norm k, ← norm_smul, ← h]
  refine (fderivWithin ℝ (f ∘ cornerPoint) HeegaardFloer.strip q).unit_le_opNorm _ ?_
  simp only [Prod.norm_def, norm_div, Real.norm_eq_abs, abs_norm, max_le_iff]
  exact ⟨(div_le_one hkn).2 (abs_im_le_norm k), (div_le_one hkn).2 (abs_re_le_norm k)⟩

section Coefficients

variable {a : TR.LeadCoeff d (EuclideanSpace ℝ (Fin 0))}
  {b : TR.ZeroCoeff d (EuclideanSpace ℝ (Fin 0))}
  (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R a b)
include hab

/-- The coefficients are smooth in the value. -/
theorem contDiffOn_coeff_fibre {x : ℝ × ℝ} (hx : x ∈ FloerAnalysis.triangleStrip) :
    ContDiffOn ℝ ∞ (a x) (univ ×ˢ ball 0 ρ) ∧ ContDiffOn ℝ ∞ (b x) (univ ×ˢ ball 0 ρ) := by
  have hx' : x ∈ Punctured.puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero.symm ▸ hx
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) => (x, z) :=
    contDiff_const.prodMk contDiff_id
  exact ⟨hab.contDiffOn_lead.comp h1.contDiffOn fun z hz => ⟨hx', hz⟩,
    hab.contDiffOn_zero.comp h1.contDiffOn fun z hz => ⟨hx', hz⟩⟩

omit hab in
/-- The derivative of the term of order zero through that of its transform. -/
theorem cornerFactor_fderiv_eq {x : ℝ × ℝ} {v : Fin d → ℂ}
    (had : DifferentiableAt ℝ (fun w => a x (0, w)) v)
    (hbd : DifferentiableAt ℝ (fun w => b x (0, w)) v) (η : Fin d → ℂ) :
    Punctured.cornerFactor (a x (0, v)) (cornerDeriv 0 (equivRealProdCLM.symm x))⁻¹
        (fderiv ℝ (fun w => b x (0, w)) v η) =
      fderiv ℝ (fun w => Punctured.cornerZero a b 0 x (0, w)) v η +
        ((cornerDeriv 0 (equivRealProdCLM.symm x))⁻¹).im •
          fderiv ℝ (fun w => a x (0, w)) v η (b x (0, v)) := by
  set κ := (cornerDeriv 0 (equivRealProdCLM.symm x))⁻¹
  have h : HasFDerivAt (fun w => Punctured.cornerZero a b 0 x (0, w))
      (κ.re • fderiv ℝ (fun w => b x (0, w)) v - κ.im •
        ((a x (0, v)).comp (fderiv ℝ (fun w => b x (0, w)) v) +
          (fderiv ℝ (fun w => a x (0, w)) v).flip (b x (0, v)))) v :=
    ((hbd.hasFDerivAt.const_smul κ.re).sub
      ((had.hasFDerivAt.clm_apply hbd.hasFDerivAt).const_smul κ.im)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => Punctured.cornerFactor_apply _ _ _)
  rw [h.fderiv]
  simp only [Punctured.cornerFactor_apply, sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  module

/-- **The term at the middle corner**: the transformed derivative of the equation at a small value
differs from that at zero by the value and the scaled derivative in time. -/
theorem exists_norm_corner_sub_le {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ρ) :
    ∃ B τ₀, 0 ≤ B ∧ ∀ q ∈ HeegaardFloer.strip, q.2 ≤ τ₀ → ∀ v, ‖v‖ ≤ r →
      ‖a (cornerPoint q) (0, v) - a (cornerPoint q) (0, 0)‖ ≤ B * ‖v‖ ∧
        ∀ w η : Fin d → ℂ,
          ‖Punctured.cornerFactor (a (cornerPoint q) (0, v)) (cornerDerivative q)
              (fderiv ℝ (fun u => a (cornerPoint q) (0, u)) v η w +
                fderiv ℝ (fun u => b (cornerPoint q) (0, u)) v η) -
            Punctured.cornerFactor (a (cornerPoint q) (0, 0)) (cornerDerivative q)
              (fderiv ℝ (fun u => b (cornerPoint q) (0, u)) 0 η)‖ ≤
            B * (‖v‖ + ‖cornerDerivative q‖ * ‖w‖) * ‖η‖ := by
  have h0c : (0 : ℝ) ∈ ({0} : Finset ℝ) := Finset.mem_singleton_self 0
  obtain ⟨BA, hBA0, hA⟩ := exists_fibre_bounds hab.bounded_lead
    (fun x hx => (contDiffOn_coeff_fibre hab hx).1) hr
  obtain ⟨BZ, hBZ0, hZb⟩ := exists_fibre_bounds (hab.bounded_corner 0 h0c)
    (fun x hx => ((((contDiffOn_coeff_fibre hab hx).2.const_smul
        ((cornerDeriv 0 (equivRealProdCLM.symm x))⁻¹).re).sub
      (((contDiffOn_coeff_fibre hab hx).1.clm_apply
        (contDiffOn_coeff_fibre hab hx).2).const_smul
          ((cornerDeriv 0 (equivRealProdCLM.symm x))⁻¹).im)).congr
      fun z _ => Punctured.cornerFactor_apply _ _ _).const_smul
        (punctureCut Punctured.hole 0 x)) hr
  set M := 1 + BA + BZ + (1 + BA) * BZ with hMdef
  have hP : 0 ≤ (1 + BA) * BZ := by positivity
  refine ⟨BA + 16 * M ^ 3 * 2, -|R| - 3, by positivity, fun q hq hqτ v hvr => ?_⟩
  have hq3 : q.2 ≤ -3 := by linarith [abs_nonneg R]
  have hq0 : q.2 < 0 := by linarith
  obtain ⟨hsize, hcut⟩ := corner_deep (R := R) hqτ
  set p := cornerPoint q with hp
  have hpT : p ∈ FloerAnalysis.triangleStrip := (cornerPoint_mem hq hq0).1
  have hx' : p ∈ Punctured.puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero.symm ▸ hpT
  have h0r : ‖(0 : Fin d → ℂ)‖ ≤ r := by rwa [norm_zero]
  have hbz : b p (0, 0) = 0 := hab.corner_zero 0 h0c p hx' hsize 0 (mem_univ _)
  obtain ⟨hAd, hAv, hA1, hA2⟩ := hA p hpT v hvr
  obtain ⟨hA2a, -⟩ := hA2 0 h0r
  obtain ⟨-, -, hZ1₀, -⟩ := hZb p hpT 0 h0r
  obtain ⟨-, -, -, hZ2⟩ := hZb p hpT v hvr
  obtain ⟨hZl, hZl'⟩ := hZ2 0 h0r
  simp only [hcut, one_smul] at hZ1₀ hZl hZl'
  rw [sub_zero] at hA2a hZl'
  rw [show Punctured.cornerZero a b 0 p (0, 0) = 0 by rw [Punctured.cornerZero, hbz, map_zero],
    sub_zero, sub_zero] at hZl
  refine ⟨hA2a.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (norm_nonneg _)), fun w η => ?_⟩
  have hmem : ∀ u : Fin d → ℂ, ‖u‖ ≤ r →
      ((0 : EuclideanSpace ℝ (Fin 0)), u) ∈ univ ×ˢ ball (0 : Fin d → ℂ) ρ :=
    fun u hu => ⟨mem_univ _, mem_ball_zero_iff.2 (hu.trans_lt hr)⟩
  have hbd : ∀ u : Fin d → ℂ, ‖u‖ ≤ r → DifferentiableAt ℝ (fun u => b p (0, u)) u := fun u hu =>
    (((contDiffOn_coeff_fibre hab hpT).2.contDiffAt ((isOpen_univ.prod
      isOpen_ball).mem_nhds (hmem u hu))).differentiableAt (by simp)).comp u
        ((differentiableAt_const _).prodMk differentiableAt_id)
  set κ := (cornerDeriv 0 (equivRealProdCLM.symm p))⁻¹ with hκ
  have hμ := norm_cornerRatio_le (q := q) (by linarith)
  have hk := cornerDerivative_eq hq0
  rw [← hp, ← hκ] at hk
  have hκ0 : κ ≠ 0 := fun h => cornerDerivative_ne_zero hq0 (by rw [hk, h, mul_zero])
  have hb : ‖κ‖ * ‖b p (0, v)‖ ≤ M * ‖v‖ := by
    rw [← hab.cornerFactor_cornerZero h0c hx' (hmem v hvr)]
    calc ‖κ‖ * ‖Punctured.cornerFactor (a p (0, v))
            (cornerDeriv 0 (equivRealProdCLM.symm p)) (Punctured.cornerZero a b 0 p (0, v))‖
        ≤ ‖κ‖ * (‖cornerDeriv 0 (equivRealProdCLM.symm p)‖ * (1 + BA) * (BZ * ‖v‖)) := by
          refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul ((norm_cornerFactor_le _ _).trans (by gcongr)) hZl (norm_nonneg _)
              (by positivity))) (norm_nonneg _)
      _ = (1 + BA) * BZ * ‖v‖ := by
          rw [hκ, norm_inv]
          have : ‖cornerDeriv 0 (equivRealProdCLM.symm p)‖ ≠ 0 := fun h => hκ0 (by
            rw [hκ, norm_eq_zero.1 h, inv_zero])
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hw : ‖κ‖ * ‖w‖ ≤ 2 * (‖cornerDerivative q‖ * ‖w‖) := by
    rw [hk, norm_mul, ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hμ.1, norm_nonneg κ]) (norm_nonneg w)
  rw [hk]
  refine (norm_cornerFactor_potential_sub_le (hab.sq_lead p hx' _ (hmem v hvr))
    (hab.sq_lead p hx' _ (hmem 0 h0r)) (by linarith) (norm_nonneg v) hμ.2
    (hAv.trans (by linarith)) (hA2a.trans (mul_le_mul_of_nonneg_right (by linarith)
      (norm_nonneg v)))
    (hA1.trans (by linarith)) hb hw (hZ1₀.trans (by linarith))
    (hZl'.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)))
    (cornerFactor_fderiv_eq hAd (hbd v hvr)) (fun ξ => ?_) η).trans ?_
  · rw [cornerFactor_fderiv_eq (hA p hpT 0 h0r).1 (hbd 0 h0r), hbz, map_zero, smul_zero,
      add_zero]
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg η)
    rw [← hk]
    have h1 : 0 ≤ BA * (‖v‖ + ‖cornerDerivative q‖ * ‖w‖) := by positivity
    have h2 : 0 ≤ 16 * M ^ 3 * ‖v‖ := by positivity
    linarith

end Coefficients

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R
    (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))

/-- The potential of the representative through the coefficients. -/
theorem potential_triangleRep_apply (f : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) (η : Fin d → ℂ) :
    (triangleRep Φ K f).potential p η =
      fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w)) (f p) η
          (fderivWithin ℝ f HeegaardFloer.strip p (0, 1)) +
        fderiv ℝ (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w))
          (f p) η := by
  rw [potential_triangleRep]
  simp only [Transverse.chartPotential, triangleLead, triangleZero, trianglePoint,
    ← Orientation.stripPoint_eq_stripMap, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

include hab in
/-- **The potential at the ends of the strip.** -/
theorem exists_norm_potential_sub_le {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ρ) :
    ∃ B, 0 ≤ B ∧ ∀ (f : ℝ × ℝ → Fin d → ℂ), ∀ p ∈ HeegaardFloer.strip, 1 ≤ |p.2| → ‖f p‖ ≤ r →
      ‖frameStructure (triangleRep Φ K f) K p - frameStructure (triangleRep Φ K fun _ => 0) K p‖ ≤
          B * ‖f p‖ ∧
        ‖(triangleRep Φ K f).potential p - (triangleRep Φ K fun _ => 0).potential p‖ ≤
          B * (‖f p‖ + ‖fderivWithin ℝ f HeegaardFloer.strip p‖) := by
  obtain ⟨BA, hBA0, hA⟩ := exists_fibre_bounds hab.bounded_lead
    (fun x hx => (contDiffOn_coeff_fibre hab hx).1) hr
  obtain ⟨BB, hBB0, hB⟩ := exists_fibre_bounds hab.bounded_main
    (fun x hx => (contDiffOn_coeff_fibre hab hx).2.const_smul
      (FloerAnalysis.mainCut Punctured.hole ({0} : Finset ℝ) x)) hr
  refine ⟨BA + BB, by positivity, fun f p hp hpt hfr => ?_⟩
  have hpT : p ∈ FloerAnalysis.triangleStrip := ⟨hp, fun h0 => by
    rw [mem_singleton_iff.1 h0] at hpt
    norm_num at hpt⟩
  have h0r : ‖(0 : Fin d → ℂ)‖ ≤ r := by rwa [norm_zero]
  obtain ⟨-, -, hA1, hA2⟩ := hA p hpT (f p) hfr
  obtain ⟨hA2a, -⟩ := hA2 0 h0r
  obtain ⟨-, -, -, hB2⟩ := hB p hpT (f p) hfr
  have hBd := (hB2 0 h0r).2
  simp only [mainCut_eq_one_of_one_le hpt, one_smul] at hBd
  refine ⟨?_, ?_⟩
  · rw [frameStructure_triangleRep, frameStructure_triangleRep]
    refine hA2a.trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
    rw [sub_apply, potential_triangleRep_apply, potential_triangleRep_apply]
    have h0 : fderivWithin ℝ (fun _ : ℝ × ℝ => (0 : Fin d → ℂ)) HeegaardFloer.strip p (0, 1) =
        0 := by simp
    rw [h0, map_zero, zero_add, add_sub_assoc, ← sub_apply]
    refine (norm_add_le _ _).trans ?_
    rw [mul_add, add_mul, add_comm ((BA + BB) * ‖f p‖ * ‖η‖)]
    refine add_le_add ?_ ?_
    · refine ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right hA1 (norm_nonneg η))
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
          (by simp))) (norm_nonneg _) (by positivity))).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (norm_nonneg _)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hBd.trans ?_) (norm_nonneg _))
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

include hab in
/-- **The potential at the middle corner.** -/
theorem exists_norm_cornerRep_potential_sub_le {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ρ) :
    ∃ B τ₀, 0 ≤ B ∧ ∀ (f : ℝ × ℝ → Fin d → ℂ), ∀ q ∈ HeegaardFloer.strip, q.2 ≤ τ₀ →
      ‖f (cornerPoint q)‖ ≤ r →
      DifferentiableWithinAt ℝ f HeegaardFloer.strip (cornerPoint q) →
      ‖frameStructure (triangleRep Φ K f) K (cornerPoint q) -
          frameStructure (triangleRep Φ K fun _ => 0) K (cornerPoint q)‖ ≤
          B * ‖f (cornerPoint q)‖ ∧
        ‖(cornerRep (triangleRep Φ K f) K).potential q -
            (cornerRep (triangleRep Φ K fun _ => 0) K).potential q‖ ≤
          B * (‖f (cornerPoint q)‖ +
            ‖fderivWithin ℝ (f ∘ cornerPoint) HeegaardFloer.strip q‖) := by
  obtain ⟨B, τ₀, hB, h⟩ := exists_norm_corner_sub_le hab hr₀ hr
  refine ⟨B, min τ₀ (-1), hB, fun f q hq hqτ hfr hdf => ?_⟩
  have hq0 : q.2 < 0 := (hqτ.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨hA, hP⟩ := h q hq (hqτ.trans (min_le_left _ _)) (f (cornerPoint q)) hfr
  refine ⟨?_, ?_⟩
  · rw [frameStructure_triangleRep, frameStructure_triangleRep]
    exact hA
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
    have h00 : fderivWithin ℝ (fun _ : ℝ × ℝ => (0 : Fin d → ℂ)) HeegaardFloer.strip
        (cornerPoint q) (0, 1) = 0 := by simp
    have e : ∀ g : ℝ × ℝ → Fin d → ℂ, (cornerRep (triangleRep Φ K g) K).potential q η =
        Punctured.cornerFactor
          (triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) (cornerPoint q)
            (0, g (cornerPoint q))) (cornerDerivative q)
          ((triangleRep Φ K g).potential (cornerPoint q) η) := fun g => by
      show scaleBy _ (frameStructure _ K (cornerPoint q)) ((triangleRep Φ K g).potential
        (cornerPoint q) η) = _
      rw [scaleBy_conj, frameStructure_triangleRep]
    rw [sub_apply, e, e, potential_triangleRep_apply, potential_triangleRep_apply, h00,
      map_zero, zero_add]
    exact (hP _ η).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (norm_cornerDerivative_mul_le hq hq0 hdf) _) hB) (norm_nonneg η))

end FarFloer.Signs

end
