/-
The legs of the model as legs of a piece.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Retraction

/-!
# The piece of the model

The square of the model is spread; with the legs of the model it is a piece.  Along a leg both
coordinates of the quarter are positive and the depth falls, since the radius and the turn of
the plane grow away from the coupon.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.leg_isPieceLeg`: the legs of the model are legs of its square.
-/

open Set Filter RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The angle of the model is a quarter turn at most. -/
theorem angle_mem (z : ℝ) : angle z ∈ Icc (-(Real.pi / 2)) 0 := by
  have a₀ := Real.smoothTransition.nonneg (10 * z + 2)
  have a₁ := Real.smoothTransition.le_one (10 * z + 2)
  have b₀ := Real.smoothTransition.nonneg (10 * z - 1)
  have b₁ := Real.smoothTransition.le_one (10 * z - 1)
  have := Real.pi_pos
  rw [angle]
  constructor <;> nlinarith

/-- The angle of the model falls with the height. -/
theorem antitone_angle : Antitone angle := fun x y h => by
  have a := Real.smoothTransition.monotone (show 10 * x + 2 ≤ 10 * y + 2 by linarith)
  have b := Real.smoothTransition.monotone (show 10 * x - 1 ≤ 10 * y - 1 by linarith)
  have := Real.pi_pos
  rw [angle, angle]
  nlinarith

/-- The signs of the cosine and the sine of the angle. -/
theorem cos_sin_angle (z : ℝ) : 0 ≤ Real.cos (angle z) ∧ Real.sin (angle z) ≤ 0 := by
  obtain ⟨h0, h1⟩ := angle_mem z
  have := Real.pi_pos
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨h0, by linarith⟩,
    Real.sin_nonpos_of_nonpos_of_neg_pi_le h1 (by linarith)⟩

/-- The radius grows away from the middle, on both sides alike. -/
theorem monotoneOn_radius : MonotoneOn radius (Ici 0) ∧ ∀ z, radius (-z) = radius z := by
  refine ⟨fun x hx y hy h => ?_, fun z => ?_⟩
  · have hr : ∀ w : ℝ, 0 ≤ w →
        radius w = 1 / 10 + Real.smoothTransition (20 * w - 4) * (w - 1 / 10) := fun w hw => by
      rw [radius, Real.smoothTransition.zero_of_nonpos (show -20 * w - 4 ≤ 0 by linarith)]
      ring
    rcases le_or_gt x (1 / 5) with h' | h'
    · rw [radius_eq_tenth (abs_le.2 ⟨by linarith [mem_Ici.1 hx], h'⟩)]
      exact (tenth_le_radius y).1
    · rw [hr x hx, hr y hy]
      have hS := Real.smoothTransition.monotone (show 20 * x - 4 ≤ 20 * y - 4 by linarith)
      have := mul_le_mul hS (show x - 1 / 10 ≤ y - 1 / 10 by linarith) (by linarith)
        (Real.smoothTransition.nonneg _)
      linarith
  · simp only [radius, neg_mul, mul_neg, neg_neg, sub_eq_add_neg]
    ring

/-- The part of the turn of the plane that the depth of the leg `j` sees. -/
def depthTurn (j : Fin 4) (z : ℝ) : ℝ :=
  if isUpper j then -Real.sin (angle z) else Real.cos (angle z)

/-- The part of the front that the depth of the leg `j` sees. -/
def frontDepth (j : Fin 4) (z : ℝ) : ℝ :=
  if isUpper j then Real.cos (angle z) else -Real.sin (angle z)

/-- The leg of the model in coordinates along it, from its start on. -/
theorem legCoord_leg_eq (j : Fin 4) (u : ℝ) : legCoord j (leg j u) =
    (radius (height j u) * (Real.cos (angle (height j u)) - Real.sin (angle (height j u))),
      1 / 20 + 17 / 60 * u,
      (1 - (1 / 20 + 17 / 60 * u)) / 4 -
        radius (height j u) * depthTurn j (height j u) / 2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
    simp [legCoord, bary, leg, turn, height, depthTurn, side, isUpper, outward] <;> ring

/-- The front of the plane at a height, in coordinates along a leg. -/
theorem legVector_symm_front (j : Fin 4) (z : ℝ) : (legVector j).symm (front z) =
    (side j * (Real.cos (angle z) + Real.sin (angle z)), 0,
      faceSide j * frontDepth j z / 2) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, legVector_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
    simp [front, frontDepth, side, faceSide, isUpper, outward] <;> ring

/-- Along a leg of the model the depth falls. -/
theorem deriv_depth_leg_neg (j : Fin 4) {u : ℝ} (hu : 0 ≤ u) :
    deriv (fun v => (legCoord j (leg j v)).2.2) u < 0 := by
  set g : ℝ → ℝ := fun v => radius (height j v) * depthTurn j (height j v) with hgdef
  have hc : ContDiff ℝ ∞ g := by
    have hz := contDiff_height j
    refine (contDiff_radius.comp hz).mul ?_
    unfold depthTurn
    cases isUpper j
    · exact (contDiff_angle.comp hz).cos
    · exact (contDiff_angle.comp hz).sin.neg
  have hg : MonotoneOn g (Ici 0) := by
    intro x hx y hy h
    obtain ⟨hm, hev⟩ := monotoneOn_radius
    have hab : 0 ≤ 1 / 20 + 17 / 60 * x := by linarith [mem_Ici.1 hx]
    have hxy : 1 / 20 + 17 / 60 * x ≤ 1 / 20 + 17 / 60 * y := by linarith
    have hrad : ∀ t, radius (height j t) = radius (1 / 20 + 17 / 60 * t) := fun t => by
      rw [height]
      cases isUpper j
      · rw [show outward false = -1 by simp [outward], neg_one_mul, hev]
      · rw [show outward true = 1 by simp [outward], one_mul]
    have hr : radius (height j x) ≤ radius (height j y) := by
      rw [hrad, hrad]
      exact hm hab (hab.trans hxy) hxy
    have hk : depthTurn j (height j x) ≤ depthTurn j (height j y) ∧
        0 ≤ depthTurn j (height j x) := by
      have hp := Real.pi_pos
      cases hj : isUpper j
      · simp only [depthTurn, hj, Bool.false_eq_true, if_false]
        have ha : angle (height j x) ≤ angle (height j y) :=
          antitone_angle (by simp [height, hj, outward]; linarith)
        rw [← Real.cos_neg (angle (height j x)), ← Real.cos_neg (angle (height j y))]
        exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.2 (angle_mem _).2)
          (by linarith [(angle_mem (height j x)).1]) (neg_le_neg ha),
          (Real.cos_neg _).symm ▸ (cos_sin_angle _).1⟩
      · simp only [depthTurn, hj, if_true]
        have ha : angle (height j y) ≤ angle (height j x) :=
          antitone_angle (by simp [height, hj, outward]; linarith)
        have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (angle_mem (height j y)).1
          (by linarith [(angle_mem (height j x)).2]) ha
        exact ⟨by linarith, by linarith [(cos_sin_angle (height j x)).2]⟩
    exact mul_le_mul hr hk.1 hk.2 (radius_pos _).le
  have hd : HasDerivAt (fun v => (legCoord j (leg j v)).2.2)
      (-(17 / 60) / 4 - deriv g u / 2) u := by
    simp only [legCoord_leg_eq]
    exact ((((hasDerivAt_id u).const_mul (17 / 60 : ℝ)).const_add (1 / 20)).const_sub 1
      |>.div_const 4 |>.sub ((hc.differentiable (by simp) u).hasDerivAt.div_const 2)).congr_deriv
        (by simp [hgdef])
  have h0 : 0 ≤ deriv g u := by
    rw [← (hc.differentiable (by simp) u).derivWithin (uniqueDiffOn_Ici 0 u hu)]
    exact hg.derivWithin_nonneg
  rw [hd.deriv]
  linarith

/-- The framing of the model never points against that at the face. -/
theorem linearIndependent_front_faceFraming (j : Fin 4) {v : ℝ × ℝ × ℝ} (hb : v.2.1 = 17 / 60)
    (hτ : v.2.2 < 0) (z : ℝ) {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h : c₁ + c₂ = 1) :
    LinearIndependent ℝ ![v, c₁ • (legVector j).symm (front z) + c₂ • faceFraming j] := by
  rw [LinearIndependent.pair_iff' fun e => by simp [e] at hτ]
  intro l hl
  rw [legVector_symm_front] at hl
  obtain ⟨hc, hs⟩ := cos_sin_angle z
  have hsq := Real.sin_sq_add_cos_sq (angle z)
  set C := Real.cos (angle z)
  set S := Real.sin (angle z)
  obtain ⟨e1, e2, e3⟩ : l * v.1 = c₁ * (side j * (C + S)) + c₂ * (faceFraming j).1 ∧
      l * v.2.1 = c₂ * (faceFraming j).2.1 ∧
      l * v.2.2 = c₁ * (faceSide j * frontDepth j z / 2) + c₂ * (faceFraming j).2.2 := by
    simpa [Prod.ext_iff] using hl
  rw [hb] at e2
  fin_cases j <;> simp [faceFraming, side, faceSide, frontDepth, isUpper] at e1 e2 e3
  all_goals
    have hl0 : l = 0 := by
      rcases lt_trichotomy l 0 with hl | hl | hl
      · nlinarith [mul_pos_of_neg_of_neg hl hτ]
      · exact hl
      · nlinarith [mul_neg_of_pos_of_neg hl hτ]
    subst hl0
    simp only [zero_mul] at e1 e2 e3
    have := mul_nonneg h₁ hc
    have := mul_nonpos_of_nonneg_of_nonpos h₁ hs
    obtain ⟨hC, hS, rfl⟩ : c₁ * C = 0 ∧ c₁ * S = 0 ∧ c₂ = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    obtain rfl : c₁ = 1 := by linarith
    rw [one_mul] at hC hS
    rw [hC, hS] at hsq
    norm_num at hsq

/-- **The legs of the model are legs of its square.** -/
theorem leg_isPieceLeg (j : Fin 4) : IsPieceLeg square j (leg j) (legFraming j) := by
  have hd : ∀ u, 0 ≤ u → HasDerivAt (fun v => (legCoord j (leg j v)).2.1) (17 / 60) u := by
    intro u _
    simp only [legCoord_leg_eq]
    simpa using ((hasDerivAt_id u).const_mul (17 / 60 : ℝ)).const_add (1 / 20)
  have hw : ∀ u, DifferentiableAt ℝ (fun v => legCoord j (leg j v)) u := fun u =>
    ((contDiff_legCoord j).comp (contDiff_leg j)).differentiable (by simp) u
  have hv : ∀ u, 0 ≤ u → (deriv (fun v => legCoord j (leg j v)) u).2.1 = 17 / 60 ∧
      (deriv (fun v => legCoord j (leg j v)) u).2.2 < 0 := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [← (hd u hu).deriv]
      exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u
          (hw u).hasDerivAt).deriv.symm
    · rw [← deriv_snd_snd (hw u)]
      exact deriv_depth_leg_neg j hu
  have hstart : ∀ᶠ u in 𝓝[≥] (0 : ℝ), leg j u = prism square (portLine j u) ∧
      legFraming j u = front 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 3 / 17 by norm_num))] with u hu hu'
    have hz : |height j u| ≤ 1 / 10 := by
      rw [abs_height hu]
      linarith [mem_Iio.1 hu']
    have ha := angle_eq_middle hz
    constructor
    · rw [leg, radius_eq_tenth (hz.trans (by norm_num)), turn, ha, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
        simp [prism, portLine, square, port, side, height, isUpper, outward, level] <;> ring
    · rw [legFraming, blend_eq_zero (hz.trans (by norm_num)), front, front, ha,
        angle_eq_middle (by norm_num : |(0 : ℝ)| ≤ 1 / 10)]
      simp
  refine
    { contDiff := contDiff_leg j
      contDiff_framing := contDiff_legFraming j
      start := hstart
      finish := Eventually.of_forall fun u => ⟨rfl, rfl⟩
      mem := fun u hu => leg_mem_openTetrahedron j hu
      quarter := fun u hu => ?_
      approach := fun u hu => deriv_depth_leg_neg j hu.1
      beside := fun u hu q hq h => ?_
      framed := fun u hu r hr => ?_
      frontUp := ?_ }
  · rw [legCoord_leg_eq]
    obtain ⟨hc, hs⟩ := cos_sin_angle (height j u)
    refine ⟨mul_pos (radius_pos _) ?_, by linarith [hu.1]⟩
    nlinarith [Real.sin_sq_add_cos_sq (angle (height j u))]
  · have h2 := congrArg Prod.snd h
    rw [frontView_square, frontView_apply] at h2
    have h0 : u = 0 := by
      have := abs_height (j := j) hu.1
      rw [← leg_snd_snd, show (leg j u).2.2 = (q.2 - 1 / 2) / 10 from h2] at this
      have : |(q.2 - 1 / 2) / 10| ≤ 1 / 20 :=
        abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      linarith [hu.1]
    subst h0
    rw [leg_zero] at h
    exact Or.inl ⟨rfl, (square_isSpread.injOn (portPoint_mem j) hq h).symm⟩
  · obtain ⟨hb, hτ⟩ := hv u hu.1
    set B := blend (height j u)
    obtain ⟨hB0, hB1⟩ := blend_mem_Icc (height j u)
    have e : (1 - r) • fderiv ℝ (legCoord j) (leg j u) (legFraming j u) + r • faceFraming j =
        ((1 - r) * (1 - B)) • (legVector j).symm (front (height j u)) +
          ((1 - r) * B + r) • faceFraming j := by
      rw [(hasFDerivAt_legCoord j _).fderiv, legFraming, show (B / 2) • (vertex (firstVertex j) -
        vertex (lastVertex j)) = B • legVector j (faceFraming j) by
          rw [legVector_faceFraming, smul_smul, div_eq_mul_inv]]
      simp only [ContinuousLinearEquiv.coe_coe, map_add, map_smul,
        ContinuousLinearEquiv.symm_apply_apply]
      module
    rw [e]
    exact linearIndependent_front_faceFraming j hb hτ (height j u)
      (mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 hB1))
      (add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hB0) hr.1) (by ring)
  · rw [det3_sheet_front]
    obtain ⟨hb, -⟩ := hv 0 le_rfl
    have ha : (deriv (fun v => legCoord j (leg j v)) 0).1 = 0 := by
      rw [deriv_legCoord_comp j ((contDiff_leg j).differentiable (by simp) 0), deriv_leg_zero]
      show ((legVector j).symm _).1 = 0
      simp [legVector]
    rw [ha, hb]
    split_ifs <;> norm_num

end FieldTheoryResults.Orbifold.Rigidity

end
