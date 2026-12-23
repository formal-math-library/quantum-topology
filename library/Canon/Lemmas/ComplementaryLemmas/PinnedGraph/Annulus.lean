import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model
import Mathlib.LinearAlgebra.Orientation

/-!
# The standard sphere with two holes as a part of the round sphere

The annulus of radii `1 / 4` and `1`, on which a standard sphere with two holes has its chart, is
homeomorphic to the round sphere without two open discs around opposite points.  The homeomorphism
carries the boundary circles to the circles around these points.
-/

open Set Topology ModularFunctor ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.PinnedGraph

/-- The poles of the sphere on the first axis. -/
def pole (j : Fin 2) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[if j = 0 then 1 else -1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    fin_cases j <;> simp⟩

theorem sum_sq_of_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sqrt_eq_one] at h
  simpa using h

theorem dist_pole_sq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (j : Fin 2) :
    dist x (pole j) ^ 2 = 2 - 2 * (if j = 0 then x.1 0 else -x.1 0) := by
  have h := sum_sq_of_sphere x
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs, pole]
  fin_cases j <;> simp <;> linarith

theorem dist_pole_pole {j k : Fin 2} (h : j ≠ k) : dist (pole j) (pole k) = 2 := by
  refine (pow_left_inj₀ dist_nonneg zero_le_two two_ne_zero).1 ?_
  rw [dist_pole_sq]
  fin_cases j <;> fin_cases k <;> simp_all [pole] <;> norm_num

theorem two_mul_half_lt_dist_pole :
    Pairwise fun j k : Fin 2 => 2 * (1 / 2) < dist (pole j) (pole k) := fun j k h => by
  simp only [dist_pole_pole h]
  norm_num

theorem le_dist_pole_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∀ j, 1 / 2 ≤ dist x (pole j)) ↔ |x.1 0| ≤ 7 / 8 := by
  have key : ∀ j, 1 / 2 ≤ dist x (pole j) ↔ (if j = 0 then x.1 0 else -x.1 0) ≤ 7 / 8 := by
    intro j
    have h := dist_pole_sq x j
    rw [← pow_le_pow_iff_left₀ (by norm_num) dist_nonneg two_ne_zero, h]
    constructor <;> intro h' <;> linarith
  rw [abs_le]
  constructor
  · intro h
    have h0 := (key 0).1 (h 0)
    have h1 := (key 1).1 (h 1)
    simp at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩ j
    rw [key]
    fin_cases j <;> simp <;> linarith

theorem mem_modelSurface_two {z : ℂ} : z ∈ modelSurface 2 ↔ 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  have hr : modelRadius 2 = 1 / 4 := by norm_num [modelRadius]
  have hc : modelCentre 2 1 = 0 := by norm_num [modelCentre]
  constructor
  · rintro ⟨h1, h2⟩
    have := h2 1 (by decide)
    rw [hr, hc, sub_zero] at this
    exact ⟨this, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun j hj => ?_⟩
    obtain rfl : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    rw [hr, hc, sub_zero]
    exact h1

/-- The height on the sphere of the points of the annulus with absolute value `r`. -/
def height (r : ℝ) : ℝ := 7 / 24 * (8 * r - 5)

theorem abs_height_le {r : ℝ} (h : 1 / 4 ≤ r ∧ r ≤ 1) : |height r| ≤ 7 / 8 := by
  unfold height
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem one_sub_sq_pos {a : ℝ} (h : |a| ≤ 7 / 8) : 0 < 1 - a ^ 2 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg a]

/-- The point of the sphere over the point `z` of the annulus. -/
def annulusToSphere (z : modelSurface 2) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[height ‖(z : ℂ)‖, √(1 - height ‖(z : ℂ)‖ ^ 2) * ((z : ℂ).re / ‖(z : ℂ)‖),
      √(1 - height ‖(z : ℂ)‖ ^ 2) * ((z : ℂ).im / ‖(z : ℂ)‖)], by
    have hz := mem_modelSurface_two.1 z.2
    have hp := one_sub_sq_pos (abs_height_le hz)
    have h0 : (0 : ℝ) < ‖(z : ℂ)‖ := by linarith [hz.1]
    have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le, add_assoc, ← mul_add, div_pow, div_pow, ← add_div,
      hn, div_self (by positivity)]
    ring⟩

theorem annulusToSphere_zero (z : modelSurface 2) :
    (annulusToSphere z).1 0 = height ‖(z : ℂ)‖ := rfl

theorem annulusToSphere_one (z : modelSurface 2) :
    (annulusToSphere z).1 1 =
      √(1 - height ‖(z : ℂ)‖ ^ 2) * ((z : ℂ).re / ‖(z : ℂ)‖) := rfl

theorem annulusToSphere_two (z : modelSurface 2) :
    (annulusToSphere z).1 2 =
      √(1 - height ‖(z : ℂ)‖ ^ 2) * ((z : ℂ).im / ‖(z : ℂ)‖) := rfl

theorem continuous_annulusToSphere : Continuous annulusToSphere := by
  have hn : Continuous fun z : modelSurface 2 => ‖(z : ℂ)‖ := continuous_subtype_val.norm
  have hh : Continuous fun z : modelSurface 2 => height ‖(z : ℂ)‖ := by
    unfold height
    fun_prop
  have h0 : ∀ z : modelSurface 2, ‖(z : ℂ)‖ ≠ 0 := fun z => by
    have := (mem_modelSurface_two.1 z.2).1
    exact (by linarith : (0 : ℝ) < ‖(z : ℂ)‖).ne'
  have hs : Continuous fun z : modelSurface 2 => √(1 - height ‖(z : ℂ)‖ ^ 2) :=
    (continuous_const.sub (hh.pow 2)).sqrt
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact hh
  · exact hs.mul ((Complex.continuous_re.comp continuous_subtype_val).div hn h0)
  · exact hs.mul ((Complex.continuous_im.comp continuous_subtype_val).div hn h0)

/-- The absolute value of the points of the annulus over the height `a`. -/
theorem height_modulus (a : ℝ) : height ((24 * a / 7 + 5) / 8) = a := by
  unfold height
  ring

theorem modulus_height (r : ℝ) : (24 * height r / 7 + 5) / 8 = r := by
  unfold height
  ring

/-- The point of the annulus under a point of the sphere away from the poles. -/
def sphereToAnnulus (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℂ :=
  ((24 * x.1 0 / 7 + 5) / 8 / √(1 - x.1 0 ^ 2) : ℝ) * ⟨x.1 1, x.1 2⟩

theorem norm_sphereToAnnulus {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : |x.1 0| ≤ 7 / 8) : ‖sphereToAnnulus x‖ = (24 * x.1 0 / 7 + 5) / 8 := by
  have hp := one_sub_sq_pos hx
  have hs := Real.sqrt_pos.2 hp
  have h0 := (abs_le.1 hx).1
  have hr : 0 < (24 * x.1 0 / 7 + 5) / 8 := by linarith
  have hn : ‖(⟨x.1 1, x.1 2⟩ : ℂ)‖ = √(1 - x.1 0 ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    linarith [sum_sq_of_sphere x]
  rw [sphereToAnnulus, norm_mul, Complex.norm_real, hn, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hs.ne']

theorem sphereToAnnulus_mem {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : |x.1 0| ≤ 7 / 8) : sphereToAnnulus x ∈ modelSurface 2 := by
  rw [mem_modelSurface_two, norm_sphereToAnnulus hx]
  have := abs_le.1 hx
  constructor <;> linarith [this.1, this.2]

theorem annulusToSphere_sphereToAnnulus {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : |x.1 0| ≤ 7 / 8) :
    annulusToSphere ⟨sphereToAnnulus x, sphereToAnnulus_mem hx⟩ = x := by
  have hn := norm_sphereToAnnulus hx
  have hs := Real.sqrt_pos.2 (one_sub_sq_pos hx)
  have h0 := (abs_le.1 hx).1
  have hr : 0 < (24 * x.1 0 / 7 + 5) / 8 := by linarith
  have hh : height ‖sphereToAnnulus x‖ = x.1 0 := by rw [hn, height_modulus]
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hh
  · refine (annulusToSphere_one _).trans ?_
    simp only
    rw [hh, hn, sphereToAnnulus, Complex.re_ofReal_mul]
    field_simp
    exact mul_div_cancel_left₀ _ (by linarith : (0 : ℝ) < x.1 0 * 24 + 7 * 5).ne'
  · refine (annulusToSphere_two _).trans ?_
    simp only
    rw [hh, hn, sphereToAnnulus, Complex.im_ofReal_mul]
    field_simp
    exact mul_div_cancel_left₀ _ (by linarith : (0 : ℝ) < x.1 0 * 24 + 7 * 5).ne'

theorem sphereToAnnulus_annulusToSphere (z : modelSurface 2) :
    sphereToAnnulus (annulusToSphere z) = z := by
  have hz := mem_modelSurface_two.1 z.2
  have hs := Real.sqrt_pos.2 (one_sub_sq_pos (abs_height_le hz))
  have h0 : (0 : ℝ) < ‖(z : ℂ)‖ := by linarith [hz.1]
  apply Complex.ext
  · rw [sphereToAnnulus, Complex.re_ofReal_mul, annulusToSphere_zero, annulusToSphere_one,
      modulus_height]
    field_simp
  · rw [sphereToAnnulus, Complex.im_ofReal_mul, annulusToSphere_zero, annulusToSphere_two,
      modulus_height]
    field_simp

theorem isCompact_modelSurface_two : IsCompact (modelSurface 2) := by
  have h : modelSurface 2 = Metric.closedBall (0 : ℂ) 1 ∩ {z | 1 / 4 ≤ ‖z‖} := by
    ext z
    rw [mem_modelSurface_two, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq, and_comm]
  rw [h]
  exact (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)

/-- The annulus of radii `1 / 4` and `1` is the sphere without the two open discs of radius `1 / 2`
around the poles: the circles around `0` become the circles of latitude. -/
def annulusHomeo : modelSurface 2 ≃ₜ
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // ∀ j, 1 / 2 ≤ dist x (pole j)} :=
  haveI := isCompact_iff_compactSpace.1 isCompact_modelSurface_two
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := fun z => ⟨annulusToSphere z,
          (le_dist_pole_iff _).2 (abs_height_le (mem_modelSurface_two.1 z.2))⟩
        invFun := fun x => ⟨sphereToAnnulus x.1, sphereToAnnulus_mem ((le_dist_pole_iff _).1 x.2)⟩
        left_inv := fun z => Subtype.ext (sphereToAnnulus_annulusToSphere z)
        right_inv := fun x =>
          Subtype.ext (annulusToSphere_sphereToAnnulus ((le_dist_pole_iff _).1 x.2)) })
    (continuous_annulusToSphere.subtype_mk _)

theorem annulusHomeo_apply (z : modelSurface 2) :
    (annulusHomeo z).1 = annulusToSphere z := rfl

/-- The boundary circles become the circles of radius `1 / 2` around the poles. -/
theorem dist_annulusHomeo_pole {z : modelSurface 2} {j : Fin 2} {w : Circle}
    (h : (z : ℂ) = modelParam 2 j w) : dist (annulusHomeo z).1 (pole j) = 1 / 2 := by
  have hz : ‖(z : ℂ)‖ = if j = 0 then 1 else 1 / 4 := by
    rw [h]
    fin_cases j
    · simp [modelParam, Circle.norm_coe]
    · have hr : modelRadius 2 = 1 / 4 := by norm_num [modelRadius]
      have hc : modelCentre 2 1 = 0 := by norm_num [modelCentre]
      simp [modelParam, hr, hc, Circle.norm_coe]
  have hd := dist_pole_sq (annulusHomeo z).1 j
  rw [annulusHomeo_apply, annulusToSphere_zero, hz] at hd
  have h2 : dist (annulusToSphere z) (pole j) ^ 2 = (1 / 2) ^ 2 := by
    rw [hd]
    fin_cases j <;> norm_num [height]
  rw [annulusHomeo_apply]
  exact (pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero).1 h2

theorem conj_mem_modelSurface_two {z : ℂ} (h : z ∈ modelSurface 2) : conj z ∈ modelSurface 2 := by
  rwa [mem_modelSurface_two, Complex.norm_conj, ← mem_modelSurface_two]

/-- The reflection of the annulus in the real axis. -/
def annulusConj : modelSurface 2 ≃ₜ modelSurface 2 where
  toFun z := ⟨conj (z : ℂ), conj_mem_modelSurface_two z.2⟩
  invFun z := ⟨conj (z : ℂ), conj_mem_modelSurface_two z.2⟩
  left_inv _ := Subtype.ext (Complex.conj_conj _)
  right_inv _ := Subtype.ext (Complex.conj_conj _)
  continuous_toFun := Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val) _

/-- The identification of the annulus with the sphere without two discs around the poles that
preserves the orientation, the sphere being the boundary of the ball. -/
def annulusPinning : modelSurface 2 ≃ₜ
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // ∀ j, 1 / 2 ≤ dist x (pole j)} :=
  annulusConj.trans annulusHomeo

theorem coe_annulusConj {z : modelSurface 2} {j : Fin 2} {w : Circle}
    (h : (z : ℂ) = modelParam 2 j w) :
    (annulusConj z : ℂ) = modelParam 2 j (w⁻¹ : Circle) := by
  change conj (z : ℂ) = _
  rw [h, Circle.coe_inv_eq_conj]
  fin_cases j <;> simp [modelParam, modelCentre, modelRadius, map_ofNat]

theorem dist_annulusPinning_pole {z : modelSurface 2} {j : Fin 2} {w : Circle}
    (h : (z : ℂ) = modelParam 2 j w) : dist (annulusPinning z).1 (pole j) = 1 / 2 :=
  dist_annulusHomeo_pole (coe_annulusConj h)

/-- The frame at a pole: the direction of the pole, the second coordinate direction and a third
vector that makes it positive. -/
def poleFrame (j : Fin 2) : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).map (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if j = 0 ∨ i = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

theorem poleFrame_repr (j : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (poleFrame j).repr x i = if j = 0 ∨ i = 1 then x i else -x i := by
  simp only [poleFrame, OrthonormalBasis.map]
  fin_cases j <;> fin_cases i <;> simp <;> rfl

theorem poleFrame_zero (j : Fin 2) : poleFrame j 0 = pole j := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [poleFrame, pole]

theorem orientation_poleFrame (j : Fin 2) : (poleFrame j).toBasis.orientation =
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  fin_cases j <;> simp [Module.Basis.toMatrix_apply, poleFrame]

/-- The boundary circles turn clockwise around the poles, from the second direction of the frame. -/
theorem repr_annulusPinning {z : modelSurface 2} {j : Fin 2} {w : Circle}
    (h : (z : ℂ) = modelParam 2 j w) :
    (poleFrame j).repr (annulusPinning z).1 1 = √(1 - (7 / 8) ^ 2) * (w : ℂ).re ∧
      (poleFrame j).repr (annulusPinning z).1 2 = -(√(1 - (7 / 8) ^ 2) * (w : ℂ).im) := by
  have hc := coe_annulusConj h
  have h1 : (annulusPinning z).1.1 1 = _ := annulusToSphere_one (annulusConj z)
  have h2 : (annulusPinning z).1.1 2 = _ := annulusToSphere_two (annulusConj z)
  rw [poleFrame_repr, poleFrame_repr, h1, h2, hc, Circle.coe_inv_eq_conj]
  fin_cases j <;> simp [modelParam, modelCentre, modelRadius, height, Circle.norm_coe]
  all_goals exact ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩

/-- The boundary circles turn counterclockwise around the poles under the other identification. -/
theorem repr_annulusHomeo {z : modelSurface 2} {j : Fin 2} {w : Circle}
    (h : (z : ℂ) = modelParam 2 j w) :
    (poleFrame j).repr (annulusHomeo z).1 1 = √(1 - (7 / 8) ^ 2) * (w : ℂ).re ∧
      (poleFrame j).repr (annulusHomeo z).1 2 = √(1 - (7 / 8) ^ 2) * (w : ℂ).im := by
  have hz : annulusPinning (annulusConj z) = annulusHomeo z :=
    congrArg annulusHomeo (Subtype.ext (Complex.conj_conj _))
  have k := repr_annulusPinning (coe_annulusConj h)
  rw [hz, Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, mul_neg, neg_neg] at k
  exact k

/-- The starts of the boundary circles on the sphere. -/
theorem annulusPinning_start {z : modelSurface 2} {j : Fin 2} (h : (z : ℂ) = modelParam 2 j 1) :
    ((annulusPinning z).1 : EuclideanSpace ℝ (Fin 3)) =
      !₂[if j = 0 then 7 / 8 else -(7 / 8), √(1 - (7 / 8) ^ 2), 0] := by
  have h' : (z : ℂ) = modelParam 2 j (1 : Circle) := by rw [h, Circle.coe_one]
  obtain ⟨h1, h2⟩ := repr_annulusPinning h'
  rw [poleFrame_repr] at h1 h2
  have hc := coe_annulusConj h'
  have h0 : (annulusPinning z).1.1 0 = _ := annulusToSphere_zero (annulusConj z)
  rw [hc, inv_one, Circle.coe_one] at h0
  ext i
  fin_cases i
  · refine h0.trans ?_
    fin_cases j <;> simp [modelParam, modelCentre, modelRadius, height] <;> norm_num
  · fin_cases j <;> simpa using h1
  · fin_cases j <;> simpa using h2

end ComplementaryLemmas.PinnedGraph
