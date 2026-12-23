/-
The legs of the pillow, read back into the cube.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowReadBack
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontFraming

/-!
# The legs of the pillow seen in the cube

The upper cell of the pillow carries its four legs into the upper half of the cube.  Their
projections to the plane of the centres are regular and their framings stay on the side of the
viewer.  Away from the barycentres of the lower faces this is read off from the linear formula of
the cell in the height of the model, near them from the coordinate of the leg's vertex.

## Main results

* `DefectTQFT.Pillow.frontal_flatLeg`: the legs are frontal.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Pillow

open Flatten
open DualModel hiding height

/-! ### Derivatives of the steps -/

theorem deriv_smoothTransition_of_le {u : ℝ} (h : u ≤ 0) : deriv Real.smoothTransition u = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => by
    rw [Real.smoothTransition.zero_of_nonpos h]
    exact Real.smoothTransition.nonneg v)

theorem deriv_smoothTransition_of_ge {u : ℝ} (h : 1 ≤ u) : deriv Real.smoothTransition u = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun v => by
    rw [Real.smoothTransition.one_of_one_le h]
    exact Real.smoothTransition.le_one v)

theorem deriv_smoothStep_eq {a b z : ℝ} (hab : a < b) (h : z ≤ a ∨ b ≤ z) :
    deriv (smoothStep a b) z = 0 := by
  rcases h with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => ?_)
    rw [smoothStep_of_le hab h]
    exact smoothStep_nonneg _ _ _
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun v => ?_)
    rw [smoothStep_of_ge hab h]
    exact smoothStep_le_one _ _ _

theorem deriv_add_mul_step (c d : ℝ) {a b z : ℝ} :
    deriv (fun w => c + d * smoothStep a b w) z = d * deriv (smoothStep a b) z := by
  rw [deriv_const_add, deriv_const_mul_field]

theorem deriv_skew_eq {z : ℝ} (h : z ≤ 3 / 40 ∨ 9 / 100 ≤ z) : deriv skew z = 0 := by
  unfold skew
  rw [deriv_const_sub, deriv_smoothStep_eq (by norm_num) h, neg_zero]

theorem deriv_edges_eq {z : ℝ}
    (h : z ≤ -9 / 100 ∨ z ∈ Icc (-3 / 50 : ℝ) (3 / 50) ∨ 3 / 40 ≤ z) :
    deriv slant z = 0 ∧ deriv leftEdge z = 0 ∧ deriv rightEdge z = 0 := by
  have h₁ : deriv (smoothStep (-9 / 100) (-3 / 50)) z = 0 :=
    deriv_smoothStep_eq (by norm_num) (by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr h.1
      · exact Or.inr (by linarith))
  have h₂ : deriv (smoothStep (3 / 50) (3 / 40)) z = 0 :=
    deriv_smoothStep_eq (by norm_num) (by
      rcases h with h | h | h
      · exact Or.inl (by linarith)
      · exact Or.inl h.2
      · exact Or.inr h)
  have d : ∀ a b : ℝ, DifferentiableAt ℝ (smoothStep a b) z := fun a b =>
    (contDiff_smoothStep a b).differentiable (by simp) z
  refine ⟨?_, ?_, ?_⟩
  · unfold slant
    rw [deriv_fun_sub (((d _ _).const_mul _).const_add _) ((d _ _).const_mul _),
      deriv_add_mul_step, deriv_const_mul_field, h₁, h₂]
    ring
  · unfold leftEdge
    rw [deriv_fun_add (((d _ _).const_mul _).const_add _) ((d _ _).const_mul _),
      deriv_add_mul_step, deriv_const_mul_field, h₁, h₂]
    ring
  · unfold rightEdge
    rw [deriv_fun_sub (((d _ _).const_mul _).const_add _) ((d _ _).const_mul _),
      deriv_add_mul_step, deriv_const_mul_field, h₁, h₂]
    ring

theorem deriv_halfDepth_eq {z : ℝ} (h : z ≤ -1 / 5 ∨ -19 / 100 ≤ z) : deriv halfDepth z = 0 := by
  unfold halfDepth
  rw [deriv_const_sub, deriv_const_mul_field, deriv_smoothStep_eq (by norm_num) h]
  simp

theorem deriv_halfDepth_nonpos (z : ℝ) : deriv halfDepth z ≤ 0 := by
  unfold halfDepth
  rw [deriv_const_sub, deriv_const_mul_field]
  have := deriv_smoothStep_nonneg (a := -1 / 5) (b := -19 / 100) (by norm_num) z
  linarith

theorem deriv_offset_eq_one {z : ℝ} (h : z ∈ Icc (-1 / 4 : ℝ) (1 / 5)) : deriv offset z = 1 := by
  have hc : corner ≠ 0 := by norm_num [corner]
  have hd : HasDerivAt offset _ z :=
    ((hasDerivAt_id z).add ((hasDerivAt_softPart hc _).comp z
      ((hasDerivAt_id z).const_sub (-1 / 4 : ℝ)))).sub
      ((hasDerivAt_softPart hc _).comp z ((hasDerivAt_id z).sub_const (1 / 5 : ℝ)))
  rw [hd.deriv]
  simp only [id]
  rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos] <;>
    first
    | (simp; done)
    | exact div_nonpos_of_nonpos_of_nonneg (by linarith [h.1, h.2]) (by norm_num [corner])

theorem deriv_offset_eq_zero {z : ℝ} (h : z ≤ -1 / 4 - corner) : deriv offset z = 0 := by
  have hc : (0 : ℝ) < corner := by norm_num [corner]
  have hd : HasDerivAt offset _ z :=
    ((hasDerivAt_id z).add ((hasDerivAt_softPart hc.ne' _).comp z
      ((hasDerivAt_id z).const_sub (-1 / 4 : ℝ)))).sub
      ((hasDerivAt_softPart hc.ne' _).comp z ((hasDerivAt_id z).sub_const (1 / 5 : ℝ)))
  rw [hd.deriv]
  simp only [id]
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hc).2 (by linarith)),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show z - 1 / 5 ≤ 0 by linarith) hc.le)]
  ring

/-! ### Frontal directions -/

/-- Seen through the reading at `q`, the velocity `d` has a regular projection and the framing
`e` is on the side of the viewer. -/
def IsFrontal (q d e : ℝ × ℝ × ℝ) : Prop :=
  (fderiv ℝ readBack q d).2 ≠ 0 ∧
    0 < Diagram.viewerPart (fderiv ℝ readBack q d) (fderiv ℝ readBack q e)

theorem viewerPart_smul_left (c : ℝ) (τ w : ℝ × ℝ × ℝ) :
    Diagram.viewerPart (c • τ) w = c ^ 2 * Diagram.viewerPart τ w := by
  simp only [Diagram.viewerPart, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem IsFrontal.smul {q d e : ℝ × ℝ × ℝ} (h : IsFrontal q d e) {c : ℝ} (hc : c ≠ 0) :
    IsFrontal q (c • d) e := by
  refine ⟨?_, ?_⟩
  · rw [map_smul, Prod.smul_snd]
    exact smul_ne_zero hc h.1
  · rw [map_smul, viewerPart_smul_left]
    exact mul_pos (by positivity) h.2

theorem IsFrontal.smul_right {q d e : ℝ × ℝ × ℝ} (h : IsFrontal q d e) {c : ℝ} (hc : 0 < c) :
    IsFrontal q d (c • e) := by
  refine ⟨h.1, ?_⟩
  rw [map_smul]
  have := Diagram.viewerPart_add_smul (fderiv ℝ readBack q d) (fderiv ℝ readBack q e) 0 c 0
  simp only [zero_smul, add_zero, zero_mul] at this
  rw [this]
  exact mul_pos hc h.2

/-- A curve that keeps its depth has frontal framings towards the viewer. -/
theorem viewerPart_pos_of_fst_eq_zero {τ w : ℝ × ℝ × ℝ} (h₁ : τ.1 = 0) (h₂ : τ.2 ≠ 0)
    (hw : 0 < w.1) : 0 < Diagram.viewerPart τ w := by
  have hsq : 0 < τ.2.1 ^ 2 + τ.2.2 ^ 2 := by
    rcases ne_or_eq τ.2.1 0 with h | h
    · positivity
    · have h' : τ.2.2 ≠ 0 := fun h' => h₂ (Prod.ext h h')
      positivity
  simp only [Diagram.viewerPart, h₁, zero_mul, sub_zero]
  exact mul_pos hw hsq

/-- So has a framing that points straight at the viewer. -/
theorem viewerPart_pos_of_snd_eq_zero {τ w : ℝ × ℝ × ℝ} (h₁ : w.2.1 = 0) (h₂ : w.2.2 = 0)
    (hτ : τ.2 ≠ 0) (hw : 0 < w.1) : 0 < Diagram.viewerPart τ w := by
  have hsq : 0 < τ.2.1 ^ 2 + τ.2.2 ^ 2 := by
    rcases ne_or_eq τ.2.1 0 with h | h
    · positivity
    · have h' : τ.2.2 ≠ 0 := fun h' => hτ (Prod.ext h h')
      positivity
  simp only [Diagram.viewerPart, h₁, h₂, zero_mul, add_zero, mul_zero, sub_zero]
  exact mul_pos hw hsq

/-! ### The linear part of the upper cell -/

/-- The linear formula of the upper cell. -/
def flatAffine (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-p.2.1, p.1 - p.2.2, (1 + p.2.2) / 4)

/-- Its linear part. -/
def flatLinear (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-v.2.1, v.1 - v.2.2, v.2.2 / 4)

/-- The leg opposite `j` at the height `z` of the model. -/
def legAt (j : Fin 4) (z : ℝ) : ℝ × ℝ × ℝ :=
  turn z (side j * radius z)

/-- The velocity of the leg in the height. -/
def legSpeed (j : Fin 4) (z : ℝ) : ℝ × ℝ × ℝ :=
  (-side j * (deriv radius z * Real.sin (angle z) + radius z * Real.cos (angle z) * deriv angle z),
    side j * (deriv radius z * Real.cos (angle z) - radius z * Real.sin (angle z) * deriv angle z),
    1)

/-- The framing of the leg at the height `z`. -/
def frameAt (j : Fin 4) (z : ℝ) : ℝ × ℝ × ℝ :=
  (1 - blend z) • front z + (blend z / 2) • (vertex (firstVertex j) - vertex (lastVertex j))

theorem deriv_leg (j : Fin 4) (t : ℝ) :
    deriv (leg j) t = (outward (isUpper j) * (17 / 60)) • legSpeed j (DualModel.height j t) := by
  have hz : HasDerivAt (DualModel.height j) (outward (isUpper j) * (17 / 60)) t := by
    rw [← deriv_height j t]
    exact ((contDiff_height j).differentiable (by simp) t).hasDerivAt
  set z := DualModel.height j t
  have hr := (contDiff_radius.differentiable (by simp) z).hasDerivAt
  have ha := (contDiff_angle.differentiable (by simp) z).hasDerivAt
  have h : HasDerivAt (legAt j) (legSpeed j z) z := by
    refine HasDerivAt.prodMk (((hr.const_mul (side j)).neg.mul ha.sin).congr_deriv ?_)
      ((((hr.const_mul (side j)).mul ha.cos).congr_deriv ?_).prodMk (hasDerivAt_id z))
    · simp only [Pi.neg_apply]
      ring
    · ring
  exact (h.scomp t hz).deriv

theorem angle_mem (z : ℝ) : angle z ∈ Icc (-(Real.pi / 2)) 0 := by
  have h₁ := Real.smoothTransition.nonneg (10 * z + 2)
  have h₂ := Real.smoothTransition.le_one (10 * z + 2)
  have h₃ := Real.smoothTransition.nonneg (10 * z - 1)
  have h₄ := Real.smoothTransition.le_one (10 * z - 1)
  simp only [angle]
  constructor <;> nlinarith [Real.pi_pos]

theorem angle_mem_upper {z : ℝ} (h : -1 / 10 ≤ z) : angle z ≤ -(Real.pi / 4) := by
  have h₃ := Real.smoothTransition.nonneg (10 * z - 1)
  simp only [angle, Real.smoothTransition.one_of_one_le (show 1 ≤ 10 * z + 2 by linarith)]
  nlinarith [Real.pi_pos]

theorem angle_mem_lower {z : ℝ} (h : z ≤ 1 / 10) : -(Real.pi / 4) ≤ angle z := by
  have h₁ := Real.smoothTransition.le_one (10 * z + 2)
  simp only [angle, Real.smoothTransition.zero_of_nonpos (show 10 * z - 1 ≤ 0 by linarith)]
  nlinarith [Real.pi_pos]

theorem deriv_angle (z : ℝ) : deriv angle z = -(Real.pi / 4) *
    (deriv Real.smoothTransition (10 * z + 2) * 10 +
      deriv Real.smoothTransition (10 * z - 1) * 10) := by
  have d := fun u =>
    (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero u).hasDerivAt
  have h : HasDerivAt angle _ z :=
    (((d _).comp z (((hasDerivAt_id z).const_mul 10).add_const 2)).add
      ((d _).comp z (((hasDerivAt_id z).const_mul 10).sub_const 1))).const_mul (-(Real.pi / 4))
  rw [h.deriv]
  simp

theorem deriv_angle_nonpos (z : ℝ) : deriv angle z ≤ 0 := by
  rw [deriv_angle]
  have := (Real.smoothTransition.monotone.deriv_nonneg :
    0 ≤ deriv Real.smoothTransition (10 * z + 2))
  have := (Real.smoothTransition.monotone.deriv_nonneg :
    0 ≤ deriv Real.smoothTransition (10 * z - 1))
  nlinarith [Real.pi_pos]

theorem deriv_angle_eq_zero {z : ℝ} (h : z ≤ -1 / 5 ∨ z ∈ Icc (-1 / 10 : ℝ) (1 / 10) ∨ 1 / 5 ≤ z) :
    deriv angle z = 0 := by
  rw [deriv_angle]
  rcases h with h | ⟨h, h'⟩ | h
  · rw [deriv_smoothTransition_of_le (by linarith), deriv_smoothTransition_of_le (by linarith)]
    simp
  · rw [deriv_smoothTransition_of_ge (by linarith), deriv_smoothTransition_of_le (by linarith)]
    simp
  · rw [deriv_smoothTransition_of_ge (by linarith), deriv_smoothTransition_of_ge (by linarith)]
    simp

theorem deriv_radius_eq_zero {z : ℝ} (h : |z| ≤ 1 / 5) : deriv radius z = 0 := by
  rw [abs_le] at h
  have d := fun u =>
    (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero u).hasDerivAt
  have hd : HasDerivAt radius _ z :=
    ((((d _).comp z (((hasDerivAt_id z).const_mul 20).sub_const 4)).mul
      ((hasDerivAt_id z).sub_const (1 / 10 : ℝ))).const_add (1 / 10 : ℝ)).add
      (((d _).comp z (((hasDerivAt_id z).const_mul (-20)).sub_const 4)).mul
        (((hasDerivAt_id z).neg).sub_const (1 / 10 : ℝ)))
  rw [hd.deriv]
  simp only [id, comp_apply]
  rw [deriv_smoothTransition_of_le (show 20 * z - 4 ≤ 0 by linarith),
    deriv_smoothTransition_of_le (show -20 * z - 4 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 20 * z - 4 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show -20 * z - 4 ≤ 0 by linarith)]
  ring

theorem blend_le_half {z : ℝ} (h : |z| ≤ 11 / 40) : blend z ≤ 1 / 2 := by
  rw [abs_le] at h
  rcases le_total 0 z with h' | h'
  · rw [blend, Real.smoothTransition.zero_of_nonpos (show -20 * z - 5 ≤ 0 by linarith), add_zero,
      ← Real.smoothTransition_half]
    exact Real.smoothTransition.monotone (by linarith)
  · rw [blend, Real.smoothTransition.zero_of_nonpos (show 20 * z - 5 ≤ 0 by linarith), zero_add,
      ← Real.smoothTransition_half]
    exact Real.smoothTransition.monotone (by linarith)

theorem half_sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity

/-- **The upper legs are frontal** in the linear part. -/
theorem frontal_upper {j : Fin 4} (hj : isUpper j = true) {z : ℝ} (hz : 1 / 20 ≤ z)
    (hz' : z ≤ 1 / 3) :
    IsFrontal (flatAffine (legAt j z)) (flatLinear (legSpeed j z)) (flatLinear (frameAt j z)) := by
  have hs : side j = 1 ∨ side j = -1 := by fin_cases j <;> simp [side]
  have hG : 0 ≤ (flatAffine (legAt j z)).2.2 := by
    simp [flatAffine, legAt, turn]
    linarith
  have hzz : 4 * (flatAffine (legAt j z)).2.2 - 1 = z := by
    simp [flatAffine, legAt, turn]
    ring
  have hH := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 25) (halfDepth_mem z).1
  have hh : deriv halfDepth z = 0 := deriv_halfDepth_eq (Or.inr (by linarith))
  unfold IsFrontal
  rcases le_or_gt z (3 / 40) with h₁ | h₁
  · -- vertical, in the middle plane
    have hab : |z| ≤ 1 / 10 := by rw [abs_of_pos (by linarith)]; linarith
    have hP := deriv_angle_eq_zero (z := z) (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    have hQ := deriv_radius_eq_zero (z := z) (hab.trans (by norm_num))
    have ha := angle_eq_middle hab
    have hr := radius_eq_tenth (z := z) (hab.trans (by norm_num))
    have hb : blend z = 0 := blend_eq_zero (hab.trans (by norm_num))
    have hsq := Real.sqrt_nonneg 2
    have hsq' : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hv : IsUncut 1 (flatAffine (legAt j z)) := by
      refine Or.inl ⟨rfl, ?_⟩
      rw [hzz, skew_of_le h₁]
      simp [flatAffine, legAt, turn, ha, hr]
      rcases hs with e | e <;> rw [e] <;> linarith
    simp only [fderiv_readBack hG hv]
    have hd : (readSpeed 1 (flatAffine (legAt j z)) (flatLinear (legSpeed j z))).2 ≠ 0 :=
      fun h => by
        have := congrArg Prod.snd h
        simp [readSpeed, flatLinear, legSpeed, cubeLevel] at this
    refine ⟨hd, viewerPart_pos_of_snd_eq_zero ?_ ?_ hd ?_⟩
    · simp [readSpeed, flatLinear, frameAt, front, ha, hb, hzz, skew_of_le h₁]
    · simp [readSpeed, flatLinear, frameAt, front, hb]
    · simp [readSpeed, flatLinear, frameAt, front, ha, hb, hzz, skew_of_le h₁, hh]
      positivity
  · have hv : IsUncut 0 (flatAffine (legAt j z)) := Or.inr (Or.inr (by rw [hzz]; exact h₁))
    simp only [fderiv_readBack hG hv]
    have hd : (readSpeed 0 (flatAffine (legAt j z)) (flatLinear (legSpeed j z))).2 ≠ 0 :=
      fun h => by
        have := congrArg Prod.snd h
        simp [readSpeed, flatLinear, legSpeed, cubeLevel] at this
    refine ⟨hd, ?_⟩
    rcases le_or_gt z (1 / 10) with h₂ | h₂
    · have hab : |z| ≤ 1 / 10 := by rw [abs_of_pos (by linarith)]; linarith
      have hP := deriv_angle_eq_zero (z := z) (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      have hQ := deriv_radius_eq_zero (z := z) (hab.trans (by norm_num))
      have ha := angle_eq_middle hab
      have hb : blend z = 0 := blend_eq_zero (hab.trans (by norm_num))
      refine viewerPart_pos_of_fst_eq_zero ?_ hd ?_
      · simp [readSpeed, flatLinear, legSpeed, hP, hQ, hzz, hh]
      · simp [readSpeed, flatLinear, frameAt, front, ha, hb, hzz]
        positivity
    rcases le_or_gt z (1 / 5) with h₃ | h₃
    · -- turning
      have hab : |z| ≤ 1 / 5 := by rw [abs_of_pos (by linarith)]; exact h₃
      have hQ := deriv_radius_eq_zero (z := z) hab
      have hr := radius_eq_tenth (z := z) hab
      have hb : blend z = 0 := blend_eq_zero (hab.trans (by norm_num))
      obtain ⟨e₁, e₂, e₃⟩ := deriv_edges_eq (z := z) (Or.inr (Or.inr (by linarith)))
      have e₄ := deriv_skew_eq (z := z) (Or.inr (by linarith))
      have e₅ := deriv_offset_eq_one (z := z) ⟨by linarith, h₃⟩
      have hW : (0 : ℝ) < 2003 / 10000 + 31 / 50 := by norm_num
      have hS : Real.sin (angle z) < 0 := by
        have := angle_mem z
        have := angle_mem_upper (z := z) (by linarith)
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos, (angle_mem z).1])
      simp [Diagram.viewerPart, readSpeed, flatLinear, legSpeed, frameAt, front, hb, hQ, hzz, hh,
        e₁, e₂, e₃, e₄, e₅, skew_of_ge (show 9 / 100 ≤ z by linarith),
        leftEdge_of_ge (show 3 / 40 ≤ z by linarith), rightEdge_of_ge (show 3 / 40 ≤ z by linarith),
        halfDepth_of_ge (show -19 / 100 ≤ z by linarith), cubeLevel]
      rcases hs with e | e <;> rw [e] <;> ring_nf <;> linarith
    · -- in the plane of the centres
      have ha := angle_eq_quarter h₃.le
      have hP := deriv_angle_eq_zero (z := z) (Or.inr (Or.inr h₃.le))
      obtain ⟨hb₀, hb₁⟩ := blend_mem_Icc z
      refine viewerPart_pos_of_fst_eq_zero ?_ hd ?_
      · simp [readSpeed, flatLinear, legSpeed, hP, ha, hzz, hh]
      · simp only [readSpeed, hzz, hh, zero_mul, mul_zero, add_zero, zero_div, sub_zero]
        refine div_pos ?_ (mul_pos two_pos hH)
        fin_cases j <;> simp [isUpper] at hj <;>
          simp [flatLinear, frameAt, front, ha, vertex, firstVertex, lastVertex] <;>
          linarith

/-- **The lower legs are frontal** in the linear part. -/
theorem frontal_lower {j : Fin 4} (hj : isUpper j = false) {z : ℝ} (hz : z ≤ -1 / 20)
    (hz' : -311 / 1000 ≤ z) :
    IsFrontal (flatAffine (legAt j z)) (flatLinear (legSpeed j z)) (flatLinear (frameAt j z)) := by
  have hs : side j = 1 ∨ side j = -1 := by fin_cases j <;> simp [side]
  have hG : 0 ≤ (flatAffine (legAt j z)).2.2 := by
    simp [flatAffine, legAt, turn]
    linarith
  have hzz : 4 * (flatAffine (legAt j z)).2.2 - 1 = z := by
    simp [flatAffine, legAt, turn]
    ring
  have hH := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 25) (halfDepth_mem z).1
  have hk := skew_of_le (z := z) (by linarith)
  have e₄ := deriv_skew_eq (z := z) (Or.inl (by linarith))
  have hsq := Real.sqrt_nonneg 2
  have hsq' : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hv : IsUncut 1 (flatAffine (legAt j z)) := by
    refine Or.inl ⟨rfl, ?_⟩
    rw [hzz, hk]
    simp [flatAffine, legAt, turn]
    have hr₀ := radius_pos z
    have hr₁ : radius z ≤ 311 / 1000 :=
      (tenth_le_radius z).2.trans (max_le (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩))
    have hSC := Real.sin_sq_add_cos_sq (angle z)
    have h₀ : -(3 / 2) ≤ Real.sin (angle z) - Real.cos (angle z) := by
      nlinarith [sq_nonneg (Real.sin (angle z) + Real.cos (angle z))]
    have h₁ : Real.sin (angle z) - Real.cos (angle z) ≤ 3 / 2 := by
      nlinarith [sq_nonneg (Real.sin (angle z) + Real.cos (angle z))]
    rcases hs with e | e <;> rw [e] <;>
      nlinarith [mul_le_mul_of_nonneg_left h₀ hr₀.le, mul_le_mul_of_nonneg_left h₁ hr₀.le]
  unfold IsFrontal
  simp only [fderiv_readBack hG hv]
  have hd : (readSpeed 1 (flatAffine (legAt j z)) (flatLinear (legSpeed j z))).2 ≠ 0 := fun h => by
    have := congrArg Prod.snd h
    simp [readSpeed, flatLinear, legSpeed, cubeLevel] at this
  refine ⟨hd, ?_⟩
  rcases le_or_gt (-1 / 10) z with h₁ | h₁
  · have hab : |z| ≤ 1 / 10 := by rw [abs_of_neg (by linarith)]; linarith
    have ha := angle_eq_middle hab
    have hb : blend z = 0 := blend_eq_zero (hab.trans (by norm_num))
    refine viewerPart_pos_of_snd_eq_zero ?_ ?_ hd ?_
    · simp [readSpeed, flatLinear, frameAt, front, ha, hb, hzz, hk]
    · simp [readSpeed, flatLinear, frameAt, front, hb]
    · simp [readSpeed, flatLinear, frameAt, front, ha, hb, hzz, hk]
      positivity
  obtain ⟨e₁, e₂, e₃⟩ := deriv_edges_eq (z := z) (Or.inl (by linarith))
  have hg := slant_of_le (z := z) (by linarith)
  have hl := leftEdge_of_le (z := z) (by linarith)
  have hr' := rightEdge_of_le (z := z) (by linarith)
  rcases le_or_gt (-1 / 5) z with h₂ | h₂
  · -- turning
    have hab : |z| ≤ 1 / 5 := by rw [abs_of_neg (by linarith)]; linarith
    have hQ := deriv_radius_eq_zero (z := z) hab
    have hr := radius_eq_tenth (z := z) hab
    have hb : blend z = 0 := blend_eq_zero (hab.trans (by norm_num))
    have e₅ := deriv_offset_eq_one (z := z) ⟨by linarith, by linarith⟩
    have ho := offset_eq (z := z) (by linarith) (by linarith)
    have hP := deriv_angle_nonpos z
    have hh := deriv_halfDepth_nonpos z
    have hS : Real.sin (angle z) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (angle_mem z).2
        (by linarith [Real.pi_pos, (angle_mem z).1])
    have hC : 0 < Real.cos (angle z) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, angle_mem_lower (z := z) (by linarith)],
        by linarith [Real.pi_pos, (angle_mem z).2]⟩
    have hCS : 0 ≤ Real.cos (angle z) + Real.sin (angle z) := by
      have h1 := angle_mem_lower (z := z) (by linarith)
      have h2 := (angle_mem z).2
      rw [← Real.sin_pi_div_two_sub, Real.sin_add_sin]
      refine mul_nonneg (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    set S := Real.sin (angle z)
    set C' := Real.cos (angle z)
    set P := deriv angle z
    set H := halfDepth z
    set H' := deriv halfDepth z
    have key : 0 ≤ H' * P * (C' + S) ^ 2 * (3 / 5 * C' + 2 / 5 * S) :=
      mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hh hP) (sq_nonneg _)) (by linarith)
    have hw : 0 < H * (-S + 2 / 5 * (C' + S)) := mul_pos hH (by linarith)
    have hW : (21 / 50 - -459 / 500 : ℝ) ≠ 0 := by norm_num
    have hH₀ : H ≠ 0 := hH.ne'
    have e : Diagram.viewerPart (readSpeed 1 (flatAffine (legAt j z)) (flatLinear (legSpeed j z)))
        (readSpeed 1 (flatAffine (legAt j z)) (flatLinear (frameAt j z))) =
        H * (-S + 2 / 5 * (C' + S)) * (1 / (2 * H ^ 2) * (1 / 4 / (2 * cubeLevel)) ^ 2) +
          (side j / 10) ^ 2 * (1 / (2 * H ^ 2 * (21 / 50 - -459 / 500) ^ 2)) *
            (H' * P * (C' + S) ^ 2 * (3 / 5 * C' + 2 / 5 * S)) := by
      simp only [Diagram.viewerPart, readSpeed, flatLinear, legSpeed, frameAt, front, hzz, hk, e₁,
        e₂, e₃, e₄]
      simp only [flatAffine, legAt, turn, hb, hQ, hr, e₅, ho, hg, hl, hr',
        sub_zero, zero_div, zero_smul, one_smul, add_zero]
      have : cubeLevel ≠ 0 := by norm_num [cubeLevel]
      simp only [S, C', P, H, H'] at hH₀ ⊢
      field_simp
      ring
    rw [e]
    exact add_pos_of_pos_of_nonneg
      (mul_pos hw (mul_pos (by positivity) (pow_pos (by norm_num [cubeLevel]) 2)))
      (mul_nonneg (by positivity) key)
  have ha := angle_eq_zero (z := z) h₂.le
  have hP := deriv_angle_eq_zero (z := z) (Or.inl h₂.le)
  have hh : deriv halfDepth z = 0 := deriv_halfDepth_eq (Or.inl h₂.le)
  have hd' := halfDepth_of_le (z := z) h₂.le
  rcases le_or_gt (-1 / 4) z with h₃ | h₃
  · -- the radius grows
    have hb : blend z = 0 := blend_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩)
    have e₅ := deriv_offset_eq_one (z := z) ⟨h₃, by linarith⟩
    simp [Diagram.viewerPart, readSpeed, flatLinear, legSpeed, frameAt, front, ha, hb, hP, hh,
      hd', hzz, hk, hg, hl, hr', e₁, e₂, e₃, e₄, e₅, cubeLevel]
    rcases hs with e | e <;> rw [e] <;> ring_nf <;> nlinarith [sq_nonneg (deriv radius z)]
  -- straight towards the face
  have hQ : deriv radius z = -1 := by
    have hev : radius =ᶠ[𝓝 z] fun u => -u := by
      filter_upwards [eventually_lt_nhds h₃] with u hu
      rw [radius_eq_abs (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
    rw [hev.deriv_eq]
    simp
  obtain ⟨hc₀, hc₁⟩ := deriv_offset z
  obtain ⟨hb₀, hb₁⟩ := blend_mem_Icc z
  have hβ : 0 ≤ deriv offset z * (1 - 2 * blend z) := by
    rcases le_or_gt (-11 / 40) z with h | h
    · exact mul_nonneg hc₀ (by
        linarith [blend_le_half (z := z) (abs_le.2 ⟨by linarith, by linarith⟩)])
    · rw [deriv_offset_eq_zero (by norm_num [corner]; linarith)]
      simp
  have hβ' := mul_nonneg (sq_nonneg (deriv offset z)) hb₀
  simp only [Diagram.viewerPart, readSpeed, hzz, hk, hd', hg, hl, hr', hh, e₁, e₂, e₃, e₄]
  fin_cases j <;> simp [isUpper] at hj <;>
    simp [flatLinear, legSpeed, frameAt, front, ha, hP, hQ, cubeLevel, vertex, firstVertex,
      lastVertex, side] <;>
    ring_nf <;> nlinarith

/-! ### The bends -/

/-- The place of the vertex of a bent leg at the mass `m`. -/
def bendPoint (j : Fin 3) (m : ℝ) : ℝ × ℝ × ℝ :=
  let r := (1 - m) / 3 - m + footShift m
  (![-r, 0, r] j, ![r, -2 * r, r] j, m + footWeight m * (![1 / 6, 1 / 3, 1 / 6] j * (1 - 4 * m)))

/-- The framing of a bent leg at the mass `m`. -/
def bendFrame (j : Fin 3) (m : ℝ) : ℝ × ℝ × ℝ :=
  (![0, 1 / 2, 1 / 2] j, ![1, -1 / 2, -1 / 2] j, footWeight m * (![0, 1 / 4, 1 / 4] j))

/-- **The bent legs are frontal.** -/
theorem frontal_bend (j : Fin 3) {m d : ℝ} {v : ℝ × ℝ × ℝ} (hm : m ∈ Icc (0 : ℝ) (1 / 50))
    (hd : d ≠ 0) (hv : HasDerivAt (bendPoint j) v m) :
    IsFrontal (bendPoint j m) (d • v) (bendFrame j m) := by
  obtain ⟨h0, h1⟩ := hm
  obtain ⟨hw₀, hw₁⟩ := footWeight_mem m
  obtain ⟨W, hW⟩ : ∃ W, HasDerivAt footWeight W m :=
    ⟨_, (contDiff_footWeight.differentiable (by simp) m).hasDerivAt⟩
  have hW₀ : 0 ≤ W := hW.deriv ▸ monotone_footWeight.deriv_nonneg
  have hx : HasDerivAt footShift (4 / 3 * (1 - footWeight m) - 4 / 3 * m * W) m :=
    ((((hasDerivAt_id m).const_mul (4 / 3 : ℝ)).mul
      ((hasDerivAt_const m (1 : ℝ)).sub hW))).congr_deriv (by simp; ring)
  set R := -4 / 3 * footWeight m - 4 / 3 * m * W
  set K := fun κ : ℝ => 1 + W * (κ * (1 - 4 * m)) - 4 * κ * footWeight m
  have hr : HasDerivAt (fun m => (1 - m) / 3 - m + footShift m) R m :=
    (((((hasDerivAt_id m).const_sub (1 : ℝ)).div_const 3).sub (hasDerivAt_id m)).add hx).congr_deriv
      (by simp only [R]; ring)
  have hg : ∀ κ : ℝ, HasDerivAt (fun m => m + footWeight m * (κ * (1 - 4 * m))) (K κ) m := fun κ =>
    ((hasDerivAt_id m).add (hW.mul
      ((((hasDerivAt_id m).const_mul (4 : ℝ)).const_sub 1).const_mul κ))).congr_deriv
      (by simp only [K, id]; ring)
  have hrm : 3 / 10 ≤ (1 - m) / 3 - m + footShift m := by linarith [footShift_nonneg h0]
  have hval : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 / 3 →
      0 ≤ m + footWeight m * (κ * (1 - 4 * m)) := fun κ hκ _ => by
    have := mul_nonneg hw₀ (mul_nonneg hκ (show (0 : ℝ) ≤ 1 - 4 * m by linarith))
    linarith
  refine IsFrontal.smul ?_ hd
  fin_cases j <;> simp only [bendPoint, bendFrame, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, IsFrontal] at hv ⊢
  · obtain rfl : v = (-R, R, K (1 / 6)) := hv.unique (hr.neg.prodMk (hr.prodMk (hg _)))
    set r := (1 - m) / 3 - m + footShift m
    set g := m + footWeight m * (1 / 6 * (1 - 4 * m)) with hgdef
    have hzl : 4 * g - 1 ≤ -1 / 4 - corner := by
      norm_num [corner]
      nlinarith [mul_le_mul_of_nonneg_right hw₁ (show (0 : ℝ) ≤ 1 - 4 * m by linarith)]
    have hc := deriv_offset_eq_zero hzl
    have hz1 : 4 * g - 1 ≤ -1 / 5 := hzl.trans (by norm_num [corner])
    obtain ⟨e₁, e₂, e₃⟩ := deriv_edges_eq (z := 4 * g - 1) (Or.inl (by linarith))
    have hu : IsUncut 1 ((-r, r, g) : ℝ × ℝ × ℝ) := by
      refine Or.inl ⟨rfl, ?_⟩
      show -1 / 2 < r - skew (4 * g - 1) * -r
      rw [skew_of_le (by linarith)]
      linarith
    simp only [fderiv_readBack (q := ((-r, r, g) : ℝ × ℝ × ℝ)) (hval _ (by norm_num) (by norm_num))
      hu]
    have hK : 1 / 3 ≤ K (1 / 6) := by
      simp only [K]
      nlinarith [mul_nonneg hW₀ (show (0 : ℝ) ≤ 1 - 4 * m by linarith)]
    refine ⟨fun h => ?_, ?_⟩
    · have := congrArg Prod.snd h
      simp [readSpeed, cubeLevel] at this
      linarith
    · simp [Diagram.viewerPart, readSpeed, hc, e₁, e₂, e₃, skew_of_le (show 4 * g - 1 ≤ 3 / 40 by
        linarith), deriv_skew_eq (z := 4 * g - 1) (Or.inl (by linarith)),
        deriv_halfDepth_eq (z := 4 * g - 1) (Or.inl hz1), slant_of_le (show 4 * g - 1 ≤ -9 / 100 by
        linarith), halfDepth_of_le hz1, leftEdge_of_le (show 4 * g - 1 ≤ -9 / 100 by linarith),
        rightEdge_of_le (show 4 * g - 1 ≤ -9 / 100 by linarith), cubeLevel]
      rw [show (6 : ℝ)⁻¹ = 1 / 6 by norm_num]
      have hk : 0 < K (1 / 6) := by linarith
      clear_value R
      generalize K (1 / 6) = k at *
      ring_nf at *
      nlinarith [mul_pos hk hk, sq_nonneg R]
  · obtain rfl : v = (0, -2 * R, K (1 / 3)) := hv.unique ((hasDerivAt_const m (0 : ℝ)).prodMk
      ((hr.const_mul (-2)).prodMk (hg _)))
    set r := (1 - m) / 3 - m + footShift m
    set g := m + footWeight m * (1 / 3 * (1 - 4 * m))
    have hu : IsUncut 0 ((0, -2 * r, g) : ℝ × ℝ × ℝ) := by
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      show -2 * r - skew (4 * g - 1) * 0 < -11 / 20
      simp only [mul_zero, sub_zero]
      linarith
    simp only [fderiv_readBack (q := ((0, -2 * r, g) : ℝ × ℝ × ℝ))
      (hval _ (by norm_num) le_rfl) hu]
    have hreg : R ≠ 0 ∨ K (1 / 3) ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      obtain ⟨h₁, h₂⟩ := h
      have hwz : footWeight m = 0 := by
        by_contra hne
        have : 0 < footWeight m := lt_of_le_of_ne hw₀ (Ne.symm hne)
        simp only [R] at h₁
        nlinarith [mul_nonneg h0 hW₀]
      have hWz : W = 0 := hW.deriv ▸ IsLocalMin.deriv_eq_zero
        (Eventually.of_forall fun u => hwz ▸ (footWeight_mem u).1)
      simp [K, hwz, hWz] at h₂
    have hne : (readSpeed 0 ((0, -2 * r, g) : ℝ × ℝ × ℝ) (0, -2 * R, K (1 / 3))).2 ≠ 0 := by
      intro h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp [readSpeed, cubeLevel] at h₁ h₂
      simp [h₂] at h₁
      rcases hreg with h' | h'
      · exact h' (by
          rcases h₁ with h₁ | h₁
          · linarith
          · exact absurd (sub_eq_zero.1 h₁).symm (leftEdge_lt_rightEdge _).ne)
      · exact h' (by rwa [show (1 / 3 : ℝ) = 3⁻¹ by norm_num])
    refine ⟨hne, viewerPart_pos_of_fst_eq_zero ?_ hne ?_⟩
    · simp [readSpeed]
    · have := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 25) (halfDepth_mem (4 * g - 1)).1
      simp [readSpeed]
      positivity
  · obtain rfl : v = (R, R, K (1 / 6)) := hv.unique (hr.prodMk (hr.prodMk (hg _)))
    set r := (1 - m) / 3 - m + footShift m
    set g := m + footWeight m * (1 / 6 * (1 - 4 * m)) with hgdef
    have hzl : 4 * g - 1 ≤ -1 / 4 - corner := by
      norm_num [corner]
      nlinarith [mul_le_mul_of_nonneg_right hw₁ (show (0 : ℝ) ≤ 1 - 4 * m by linarith)]
    have hc := deriv_offset_eq_zero hzl
    have hz1 : 4 * g - 1 ≤ -1 / 5 := hzl.trans (by norm_num [corner])
    obtain ⟨e₁, e₂, e₃⟩ := deriv_edges_eq (z := 4 * g - 1) (Or.inl (by linarith))
    have hu : IsUncut 1 ((r, r, g) : ℝ × ℝ × ℝ) := by
      refine Or.inl ⟨rfl, ?_⟩
      show -1 / 2 < r - skew (4 * g - 1) * r
      rw [skew_of_le (by linarith)]
      linarith
    simp only [fderiv_readBack (q := ((r, r, g) : ℝ × ℝ × ℝ)) (hval _ (by norm_num) (by norm_num))
      hu]
    have hK : 1 / 3 ≤ K (1 / 6) := by
      simp only [K]
      nlinarith [mul_nonneg hW₀ (show (0 : ℝ) ≤ 1 - 4 * m by linarith)]
    refine ⟨fun h => ?_, ?_⟩
    · have := congrArg Prod.snd h
      simp [readSpeed, cubeLevel] at this
      linarith
    · have hRK : 0 ≤ -R * K (1 / 6) * footWeight m :=
        mul_nonneg (mul_nonneg (by simp only [R]; nlinarith [mul_nonneg h0 hW₀]) (by linarith)) hw₀
      simp [Diagram.viewerPart, readSpeed, hc, e₁, e₂, e₃, skew_of_le (show 4 * g - 1 ≤ 3 / 40 by
        linarith), deriv_skew_eq (z := 4 * g - 1) (Or.inl (by linarith)),
        deriv_halfDepth_eq (z := 4 * g - 1) (Or.inl hz1), slant_of_le (show 4 * g - 1 ≤ -9 / 100 by
        linarith), halfDepth_of_le hz1, leftEdge_of_le (show 4 * g - 1 ≤ -9 / 100 by linarith),
        rightEdge_of_le (show 4 * g - 1 ≤ -9 / 100 by linarith), cubeLevel]
      rw [show (6 : ℝ)⁻¹ = 1 / 6 by norm_num]
      have hk : 0 < K (1 / 6) := by linarith
      clear_value R
      generalize K (1 / 6) = k at *
      ring_nf at *
      nlinarith [mul_pos hk hk, hRK]

/-! ### The legs -/

/-- The index of the coordinate that is least near the end of a leg. -/
def footIndex : Fin 4 → Fin 3 :=
  ![0, 1, 2, 0]

/-- The upper cell near a piece, over the plane, in the flattened height. -/
def flatPoint (i : Fin 3) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((nearGround i (bary p)).1, (nearGround i (bary p)).2, nearHeight i (bary p))

theorem contDiff_flatPoint (i : Fin 3) : ContDiff ℝ ∞ (flatPoint i) := by
  have h := contDiff_nearCell true i
  have e : flatPoint i = fun p => ((nearCell true i p).1, (nearCell true i p).2.1,
      (nearCell true i p).2.2 / thin) := by
    funext p
    simp [flatPoint, nearCell, outward, thin]
    ring
  rw [e]
  exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.div_const _))

/-- A leg over the upper cell. -/
def flatLeg (j : Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  flatPoint (footIndex j) (leg j t)

/-- Its framing. -/
def flatFraming (j : Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (flatPoint (footIndex j)) (leg j t) (legFraming j t)

theorem contDiff_flatLeg (j : Fin 4) : ContDiff ℝ ∞ (flatLeg j) :=
  (contDiff_flatPoint _).comp (contDiff_leg j)

theorem contDiff_flatFraming (j : Fin 4) : ContDiff ℝ ∞ (flatFraming j) :=
  (((contDiff_flatPoint _).fderiv_right (by simp)).comp (contDiff_leg j)).clm_apply
    (contDiff_legFraming j)

theorem flatPoint_eq_affine (i : Fin 3) {p : ℝ × ℝ × ℝ} (h : 1 / 100 ≤ least (face (bary p))) :
    flatPoint i p = flatAffine p := by
  have hi : 1 / 100 ≤ bary p i.castSucc := h.trans (least_le _ i)
  simp only [flatPoint, nearGround, nearHeight, footShift_eq_zero hi, footWeight_eq_one hi,
    Pi.single_zero, sub_zero, flatAffine]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [planePoint, face, bary] <;> ring

theorem fderiv_flatPoint_of_affine (i : Fin 3) {p : ℝ × ℝ × ℝ}
    (h : 1 / 100 < least (face (bary p))) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (flatPoint i) p v = flatLinear v := by
  have hline : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h₁ := ((contDiff_flatPoint i).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  have h₂ : HasDerivAt (fun r : ℝ => flatAffine (p + r • v)) (flatLinear v) 0 := by
    have e : (fun r : ℝ => flatAffine (p + r • v)) =
        fun r => r • flatLinear v + flatAffine p := by
      funext r
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [flatAffine, flatLinear] <;> ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flatLinear v)).add_const (flatAffine p)
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  have hc : Continuous fun r : ℝ => least (face (bary (p + r • v))) :=
    continuous_face_comp (contDiff_bary.continuous.comp (by fun_prop))
  filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds (b := (1 : ℝ) / 100)
    (by simpa using h))] with r hr
  exact flatPoint_eq_affine i hr.le

theorem abs_height_le {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 20 ≤ |DualModel.height j t| ∧ |DualModel.height j t| ≤ 1 / 3 := by
  rw [abs_height ht.1]
  constructor <;> linarith [ht.1, ht.2]

/-- The leg runs in the linear part but for its last tenth. -/
theorem least_face_leg {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : j = 3 ∨ t ≤ 23 / 25) : 1 / 100 < least (face (bary (leg j t))) := by
  have key : ∀ i : Fin 3, 1 / 100 < face (bary (leg j t)) i := fun i => by
    rcases ne_or_eq i.castSucc j with hij | hij
    · exact lt_of_lt_of_le (by norm_num) (tenth_le_bary_leg hij ht)
    rcases h with rfl | h
    · exact absurd hij (Fin.castSucc_lt_last i).ne
    have hz : |DualModel.height j t| ≤ 31 / 100 + 1 / 1000 := by
      rw [abs_height ht.1]
      linarith
    set z := DualModel.height j t
    have hr : radius z ≤ 31 / 100 + 1 / 1000 :=
      (tenth_le_radius z).2.trans (max_le (by norm_num) hz)
    have hr₀ := radius_pos z
    obtain ⟨hz₀, hz₁⟩ := abs_le.1 hz
    have hc := abs_le.1 (Real.abs_cos_le_one (angle z))
    have hs := abs_le.1 (Real.abs_sin_le_one (angle z))
    rcases (abs_eq one_pos.le).1 (abs_side j) with e | e <;> fin_cases i <;>
      simp [face, bary, leg, turn, e] <;> nlinarith
  exact lt_min (key 0) (lt_min (key 1) (key 2))

/-- Near its face the leg has one small coordinate. -/
theorem leg_eq_bend {j : Fin 4} {t : ℝ} (ht : 4 / 5 ≤ t) (i : Fin 3) (hij : j = i.castSucc) :
    bary (leg j t) = fun k => if k = j then 17 / 80 * (1 - t)
      else (1 - 17 / 80 * (1 - t)) / 3 := by
  subst hij
  rw [leg_eq_smul ht, leg_one, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
  funext k
  fin_cases i <;> fin_cases k <;> simp [bary, vertex] <;> ring

theorem flatLeg_eq_bend {j : Fin 4} {t : ℝ} (ht : 4 / 5 ≤ t) (i : Fin 3) (hij : j = i.castSucc) :
    flatLeg j t = bendPoint i (17 / 80 * (1 - t)) := by
  have hb := leg_eq_bend ht i hij
  have hi : footIndex j = i := by
    subst hij
    fin_cases i <;> rfl
  subst hij
  simp only [flatLeg, flatPoint, hi, nearGround, nearHeight, hb, if_true]
  set m := 17 / 80 * (1 - t)
  fin_cases i <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [bendPoint, planePoint, face] <;> first | ring1 | exact Or.inl (by ring)

theorem flatFraming_eq_bend {j : Fin 4} {t : ℝ} (ht : 9 / 10 ≤ t) (i : Fin 3)
    (hij : j = i.castSucc) : flatFraming j t = bendFrame i (17 / 80 * (1 - t)) := by
  have hb := leg_eq_bend (show 4 / 5 ≤ t by linarith) i hij
  have hi : footIndex j = i := by
    subst hij
    fin_cases i <;> rfl
  set m := 17 / 80 * (1 - t)
  set p := leg j t
  set v := (2 : ℝ)⁻¹ • (vertex (firstVertex j) - vertex (lastVertex j))
  have hbv : ∀ r : ℝ, bary (p + r • v) = fun k => bary p k + r * (baryLinear v k) := fun r => by
    funext k
    rw [bary_eq_baryLinear, bary_eq_baryLinear p, map_add, map_smul]
    simp
    ring
  have h0 : baryLinear v j = 0 := by
    subst hij
    fin_cases i <;> simp [v, baryLinear, vertex, firstVertex, lastVertex] <;> norm_num
  have hline : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [flatFraming, legFraming_eq ht, hi]
  refine (((contDiff_flatPoint i).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)).unique ?_
  subst hij
  have e : flatPoint i ∘ (fun r : ℝ => p + r • v) =
      fun r => r • bendFrame i m + flatPoint i p := by
    funext r
    simp only [Function.comp_apply, flatPoint, nearGround, nearHeight, hbv]
    rw [show bary p i.castSucc + r * baryLinear v i.castSucc = m by
      rw [h0, mul_zero, add_zero, hb]; simp]
    rw [show bary p i.castSucc = m by rw [hb]; simp]
    fin_cases i <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [bendFrame, planePoint, face, hb, v, baryLinear, vertex, firstVertex, lastVertex] <;>
      ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (bendFrame i m)).add_const (flatPoint i p)

/-- **The legs are frontal.** -/
theorem frontal_flatLeg {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsFrontal (flatLeg j t) (deriv (flatLeg j) t) (flatFraming j t) := by
  rcases em (j = 3 ∨ t ≤ 23 / 25) with h | h
  · have hm := least_face_leg ht h
    rw [flatLeg, flatPoint_eq_affine _ hm.le, flatFraming, fderiv_flatPoint_of_affine _ hm,
      show deriv (flatLeg j) t = fderiv ℝ (flatPoint (footIndex j)) (leg j t) (deriv (leg j) t) from
        (((contDiff_flatPoint _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          ((contDiff_leg j).differentiable (by simp) t).hasDerivAt).deriv,
      fderiv_flatPoint_of_affine _ hm, deriv_leg,
      show ∀ (c : ℝ) w, flatLinear (c • w) = c • flatLinear w from fun c w => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [flatLinear] <;> ring]
    obtain ⟨hz₀, hz₁⟩ := abs_height_le (j := j) ht
    refine IsFrontal.smul ?_ (by cases isUpper j <;> simp [outward])
    cases hu : isUpper j
    · have hneg : DualModel.height j t < 0 := by
        simp [DualModel.height, hu, outward]
        linarith [ht.1]
      rw [abs_of_neg hneg] at hz₀ hz₁
      refine frontal_lower hu (by linarith) ?_
      rcases h with rfl | h
      · simp [isUpper] at hu
      · simp [DualModel.height, hu, outward]
        linarith
    · have hpos : 0 < DualModel.height j t := by
        simp [DualModel.height, hu, outward]
        linarith [ht.1]
      rw [abs_of_pos hpos] at hz₀ hz₁
      exact frontal_upper hu hz₀ hz₁
  · rw [not_or, not_le] at h
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last 3 from h.1)
    set f := fun u : ℝ => 17 / 80 * (1 - u) with hf
    have hev : flatLeg i.castSucc =ᶠ[𝓝 t] bendPoint i ∘ f :=
      (eventually_gt_nhds (show 4 / 5 < t by linarith)).mono fun u hu =>
        flatLeg_eq_bend hu.le i rfl
    have hdf : HasDerivAt f (-(17 / 80)) t :=
      (((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (17 / 80 : ℝ)).congr_deriv (by ring)
    have hb : HasDerivAt (bendPoint i) (deriv (bendPoint i) (f t)) (f t) := by
      refine (DifferentiableAt.hasDerivAt ?_)
      have hw := contDiff_footWeight.differentiable (by simp) (f t)
      have hs := contDiff_footShift.differentiable (by simp) (f t)
      unfold bendPoint
      fin_cases i <;> simp <;> fun_prop
    rw [hev.deriv_eq, (hb.scomp t hdf).deriv, flatLeg_eq_bend (by linarith) i rfl,
      flatFraming_eq_bend (by linarith) i rfl]
    exact frontal_bend i ⟨by linarith [ht.2], by linarith⟩
      (by norm_num) hb

end DefectTQFT.Pillow

end
