/-
Forms on Euclidean space that come from the unit sphere.
-/
import Canon.Lemmas.Manifold.AngularForm.SphereIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Integrals over the directions

A form of degree `n` on `ℝⁿ⁺¹` that vanishes on radial vectors and does not change under scalings
is given by its values on the unit sphere, and as well by those on the two hyperplanes where the
first coordinate is `1` or `-1`.  The integral over the sphere is the difference of the integrals
over the hyperplanes.

* `FieldTheoryResults.BVBFV.BulkFaceExample.IsRadial`: such forms.
* `FieldTheoryResults.BVBFV.BulkFaceExample.IsRadial.integral_sphere_eq`: the two integrals agree.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.BulkFaceExample

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ}

/-- The vectors from one point to another. -/
abbrev Vec (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (n + 1))

/-- Their standard basis. -/
abbrev stdBasis (n : ℕ) : Basis (Fin (n + 1)) ℝ (Vec n) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis

/-- A form of degree `n` on `ℝⁿ⁺¹` that comes from the unit sphere. -/
structure IsRadial (β : Vec n → Vec n [⋀^Fin n]→L[ℝ] ℝ) : Prop where
  /-- It is continuous away from zero. -/
  continuousOn : ContinuousOn β {0}ᶜ
  /-- It vanishes on radial vectors. -/
  radial : ∀ w, w ≠ 0 → ∀ (v : Fin n → Vec n) (i : Fin n) (c : ℝ), v i = c • w → β w v = 0
  /-- It does not change under scalings. -/
  scale : ∀ w, w ≠ 0 → ∀ r : ℝ, 0 < r → ∀ v : Fin n → Vec n,
    β (r • w) (fun i => r • v i) = β w v

variable {β : Vec n → Vec n [⋀^Fin n]→L[ℝ] ℝ}

/-- The form `⟨w, ·⟩ ∧ β w`. -/
def coneForm (β : Vec n → Vec n [⋀^Fin n]→L[ℝ] ℝ) (w : Vec n) : Vec n [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ w).smulRight (β w))

/-- The density of a radial form. -/
def density (β : Vec n → Vec n [⋀^Fin n]→L[ℝ] ℝ) (w : Vec n) : ℝ :=
  (‖w‖ ^ 2)⁻¹ * coneForm β w (stdBasis n)

/-- A radial form in terms of its density. -/
theorem IsRadial.apply_eq (h : IsRadial β) {w : Vec n} (hw : w ≠ 0) (v : Fin n → Vec n) :
    β w v = density β w * (stdBasis n).det (Fin.cons w v) := by
  have h1 := AlternatingMap.eq_smul_basis_det (stdBasis n) (coneForm β w).toAlternatingMap
  have h2 : coneForm β w (Fin.cons w v) = ‖w‖ ^ 2 * β w v := by
    rw [coneForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun i _ => ?_]
    · simp
    · have h0 : β w (Fin.removeNth (α := fun _ => Vec n) i.succ
          (Fin.cons (α := fun _ => Vec n) w v)) = 0 := by
        refine h.radial w hw _ ⟨0, i.pos⟩ 1 ?_
        rw [one_smul, Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i)]
        rfl
      simp [h0]
  have h3 := DFunLike.congr_fun h1 (Fin.cons w v)
  have h4 : coneForm β w (Fin.cons w v) = coneForm β w (stdBasis n) *
    (stdBasis n).det (Fin.cons w v) := by
    simpa using h3
  have hn : ‖w‖ ^ 2 ≠ 0 := by simpa using hw
  rw [density, mul_assoc, ← h4, h2, inv_mul_cancel_left₀ hn]

/-- The density is homogeneous. -/
theorem IsRadial.density_smul (h : IsRadial β) {w : Vec n} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) :
    r ^ (n + 1) * density β (r • w) = density β w := by
  have h1 : β (r • w) = (r⁻¹) ^ n • β w := by
    ext v
    have h2 := h.scale w hw r hr fun i => r⁻¹ • v i
    simp only [smul_inv_smul₀ hr.ne'] at h2
    rw [h2]
    refine ((β w).toMultilinearMap.map_smul_univ (fun _ => r⁻¹) v).trans ?_
    simp
  have h2 : coneForm β (r • w) = (r * r⁻¹ ^ n) • coneForm β w := by
    have h3 : (innerSL ℝ (r • w)).smulRight (β (r • w)) =
        (r * r⁻¹ ^ n) • (innerSL ℝ w).smulRight (β w) := by
      ext u v
      rw [h1]
      simp
      ring
    rw [coneForm, h3, coneForm, ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  have hn : ‖w‖ ^ 2 ≠ 0 := by simpa using hw
  rw [density, density, h2, norm_smul, Real.norm_of_nonneg hr.le]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hr' : r ^ (n + 1) * (r⁻¹ ^ n) = r := by
    rw [pow_succ, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  calc _ = (r ^ (n + 1) * r⁻¹ ^ n) * r * (r ^ 2)⁻¹ * ((‖w‖ ^ 2)⁻¹ *
      coneForm β w (stdBasis n)) := by rw [mul_pow, mul_inv]; ring
    _ = _ := by rw [hr', ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]

/-- The density is continuous. -/
theorem IsRadial.continuousOn_density (h : IsRadial β) : ContinuousOn (density β) {0}ᶜ := by
  refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun w hw => by simpa using hw) ?_
  have h1 : ∀ w : Vec n, coneForm β w (stdBasis n) = ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) *
      (inner ℝ w (stdBasis n i) *
        β w (Fin.removeNth (α := fun _ => Vec n) i (stdBasis n))) := fun w => by
    rw [coneForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
    push_cast
    rfl
  simp only [h1]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
  · exact (by fun_prop : Continuous fun w : Vec n => inner ℝ w (stdBasis n i)).continuousOn
  · exact h.continuousOn.eval continuousOn_const

/-- A function of integral one on the positive line. -/
def profile : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- It vanishes outside an interval. -/
theorem profile_eq_zero {ρ : ℝ} (h : ρ ≤ 1 ∨ 3 ≤ ρ) : profile.normed volume ρ = 0 := by
  have h1 := profile.support_normed_eq (μ := volume)
  by_contra hc
  have h2 : ρ ∈ Function.support (profile.normed volume) := hc
  rw [h1, Metric.mem_ball, Real.dist_eq] at h2
  have h3 := abs_lt.1 h2
  change -1 < ρ - 2 ∧ ρ - 2 < 1 at h3
  rcases h with h | h <;> linarith [h3.1, h3.2]

/-- The density of a radial form with a radial weight. -/
def weighted (β : Vec n → Vec n [⋀^Fin n]→L[ℝ] ℝ) (w : Vec n) : ℝ :=
  ‖w‖ * profile.normed volume ‖w‖ * density β w

/-- The weighted density is continuous. -/
theorem IsRadial.continuous_weighted (h : IsRadial β) : Continuous (weighted β) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Vec n) one_pos] with w hw
    rw [weighted, profile_eq_zero (Or.inl (mem_ball_zero_iff.1 hw).le), mul_zero, zero_mul]
  · refine ContinuousAt.mul ?_
      (h.continuousOn_density.continuousAt (isOpen_compl_singleton.mem_nhds hw))
    exact (continuous_norm.mul (profile.continuous_normed.comp continuous_norm)).continuousAt

/-- The weighted density has compact support. -/
theorem hasCompactSupport_weighted (β : Vec n → Vec n [⋀^Fin n]→L[ℝ] ℝ) :
    HasCompactSupport (weighted β) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Vec n) 3) fun w hw => by
    rw [weighted, profile_eq_zero (Or.inr (le_of_lt (by simpa using hw))), mul_zero, zero_mul]

/-- The radial integral of the weighted density. -/
theorem IsRadial.integral_weighted (h : IsRadial β) {w : Vec n} (hw : ‖w‖ = 1) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ n * weighted β (ρ • w) = density β w := by
  have h0 : w ≠ 0 := fun h => by simp [h] at hw
  have h1 : ∫ ρ in Ioi (0 : ℝ), profile.normed volume ρ = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun ρ hρ =>
      profile_eq_zero (Or.inl ((not_lt.1 hρ).trans zero_le_one))]
    exact profile.integral_normed
  calc _ = ∫ ρ in Ioi (0 : ℝ), profile.normed volume ρ * density β w := by
        refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
        show ρ ^ n * weighted β (ρ • w) = _
        rw [weighted, norm_smul, hw, mul_one, Real.norm_of_nonneg hρ.le, ← h.density_smul h0 hρ]
        ring
    _ = _ := by rw [integral_mul_const, h1, one_mul]

/-- The integral over the sphere. -/
theorem IsRadial.integral_sphere (h : IsRadial β) :
    Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) (Manifold.pullback (𝓡 n) 𝓘(ℝ, Vec n)
      (Subtype.val : Metric.sphere (0 : Vec n) 1 → Vec n) β) = ∫ w, weighted β w := by
  refine AngularForm.integral_sphere_radial h.continuous_weighted (hasCompactSupport_weighted β)
    fun v η => ?_
  have hv : ‖(v : Vec n)‖ = 1 := norm_eq_of_mem_sphere v
  rw [h.integral_weighted hv]
  exact h.apply_eq (fun h => by simp [h] at hv) _

/-- The points of the hyperplane with first coordinate `ε`. -/
def planePoint (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Vec n :=
  WithLp.toLp 2 (Fin.cons ε y)

/-- The hyperplane is affine. -/
theorem planePoint_add (ε : ℝ) (y h : EuclideanSpace ℝ (Fin n)) :
    planePoint ε (y + h) = planePoint ε y + horizontalLift n h := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [planePoint, horizontalLift_apply_zero]
  · simp [planePoint, horizontalLift]

/-- The derivative of its parametrisation. -/
theorem hasFDerivAt_planePoint (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (planePoint ε) (horizontalLift n) y := by
  rw [show planePoint ε = fun y => planePoint ε 0 + horizontalLift n y from
    funext fun y => by rw [← planePoint_add, zero_add]]
  exact (horizontalLift n).hasFDerivAt.const_add _

/-- The determinant of a scaled frame with radial vectors added. -/
theorem det_cons_smul_add (w : Vec n) (v : Fin n → Vec n) {s : ℝ} (hs : s ≠ 0) (c : Fin n → ℝ) :
    (stdBasis n).det (Fin.cons (s • w) fun i => s • v i + c i • w) =
      s ^ (n + 1) * (stdBasis n).det (Fin.cons w v) := by
  set b := stdBasis n
  have h1 : (Fin.cons (s • w) fun i => s • v i + c i • w : Fin (n + 1) → Vec n) =
      fun j => s • (Fin.cons w fun i => v i + (s⁻¹ * c i) • w : Fin (n + 1) → Vec n) j := by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    simp [smul_smul, mul_inv_cancel_left₀ hs]
  rw [h1]
  refine (b.det.toMultilinearMap.map_smul_univ (fun _ => s) _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine congrArg (_ * ·) ?_
  show b.det _ = _
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_transpose (b.toMatrix (Fin.cons w v))]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun i => s⁻¹ * c i) 0 rfl
    fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Basis.toMatrix_apply]
  · simp [Basis.toMatrix_apply]

/-- The determinant of the frame of the hyperplane. -/
theorem det_planePoint (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (stdBasis n).det (Fin.cons (planePoint ε y) fun i =>
      horizontalLift n (EuclideanSpace.single i 1)) = ε := by
  rw [Basis.det_apply, Matrix.det_of_isLowerTriangular, Fin.prod_univ_succ]
  · simp [Basis.toMatrix_apply, planePoint, horizontalLift]
  · intro i j hij
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2
      (Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le i) hij))
    rw [Basis.toMatrix_apply]
    refine Fin.cases ?_ (fun i hij => ?_) i hij
    · simp [horizontalLift]
    · have h : i ≠ j := fun e => by
        rw [e] at hij
        exact lt_irrefl _ hij
      simp [horizontalLift, h]

/-- The points of the unit sphere over a hyperplane. -/
def direction (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Vec n :=
  ‖planePoint ε y‖⁻¹ • planePoint ε y

/-- The hyperplane misses zero. -/
theorem planePoint_ne_zero {ε : ℝ} (hε : ε ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    planePoint ε y ≠ 0 := fun h => hε (congrArg (fun w : Vec n => w 0) h)

/-- The directions depend smoothly on the point of the hyperplane. -/
theorem contDiff_direction {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ ∞ (direction (n := n) ε) := by
  have h : ContDiff ℝ ∞ (planePoint (n := n) ε) := by
    rw [show planePoint ε = fun y => planePoint ε 0 + horizontalLift n y from
      funext fun y => by rw [← planePoint_add, zero_add]]
    exact contDiff_const.add (horizontalLift n).contDiff
  exact ((h.norm ℝ fun y => planePoint_ne_zero hε y).inv fun y =>
    norm_ne_zero_iff.2 (planePoint_ne_zero hε y)).smul h

/-- The volume of the directions. -/
theorem det_direction {ε : ℝ} (hε : ε ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    (stdBasis n).det
        (Fin.cons (direction ε y) fun i => fderiv ℝ (direction ε) y (EuclideanSpace.single i 1)) =
      ‖planePoint ε y‖⁻¹ ^ (n + 1) * ε := by
  have h0 := planePoint_ne_zero hε y
  have h1 : DifferentiableAt ℝ (fun y => ‖planePoint (n := n) ε y‖⁻¹) y :=
    ((hasFDerivAt_planePoint ε y).differentiableAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)
  have h2 := (h1.hasFDerivAt.smul (hasFDerivAt_planePoint ε y)).fderiv
  refine Eq.trans ?_ ((det_cons_smul_add (planePoint ε y)
    (fun i => horizontalLift n (EuclideanSpace.single i 1)) (inv_ne_zero (norm_ne_zero_iff.2 h0))
    fun i => fderiv ℝ (fun y => ‖planePoint (n := n) ε y‖⁻¹) y (EuclideanSpace.single i 1)).trans
      (congrArg (_ * ·) (det_planePoint ε y)))
  congr 2
  funext i
  exact DFunLike.congr_fun h2 (EuclideanSpace.single i 1)

/-- The integral of a form over the hyperplane with first coordinate `ε`. -/
def planeIntegral (β : Vec n → Vec n [⋀^Fin n]→L[ℝ] ℝ) (ε : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), β (planePoint ε y) fun i =>
    horizontalLift n (EuclideanSpace.single i 1)

/-- The integral over a half-space in terms of the hyperplane. -/
theorem IsRadial.integral_cone (h : IsRadial β) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∫ w in {w : Vec n | 0 < ε * w 0}, weighted β w = ε * planeIntegral β ε := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have himage : (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 • direction ε p.1) '' (univ ×ˢ Ioi 0) =
      {w : Vec n | 0 < ε * w 0} := by
    ext w
    constructor
    · rintro ⟨⟨y, ρ⟩, ⟨-, hρ⟩, rfl⟩
      have hy := norm_pos_iff.2 (planePoint_ne_zero hε0 y)
      show 0 < ε * (ρ * (‖planePoint ε y‖⁻¹ * ε))
      rw [show ε * (ρ * (‖planePoint ε y‖⁻¹ * ε)) = ε * ε * (ρ * ‖planePoint ε y‖⁻¹) by ring, hε2,
        one_mul]
      exact mul_pos hρ (inv_pos.2 hy)
    · intro (hw : 0 < ε * w 0)
      let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (ε * w 0)⁻¹ * w i.succ
      have hy := norm_pos_iff.2 (planePoint_ne_zero hε0 y)
      refine ⟨(y, ε * w 0 * ‖planePoint ε y‖), ⟨trivial, mul_pos hw hy⟩, ?_⟩
      show (ε * w 0 * ‖planePoint ε y‖) • ‖planePoint ε y‖⁻¹ • planePoint ε y = w
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hy.ne', mul_one]
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · show ε * w 0 * ε = w 0
        rw [mul_right_comm, hε2, one_mul]
      · show ε * w 0 * ((ε * w 0)⁻¹ * w i.succ) = w i.succ
        rw [mul_inv_cancel_left₀ hw.ne']
  have hint := h.continuous_weighted.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_weighted β)
  have hinj : InjOn (direction (n := n) ε) univ := by
    intro y _ y' _ hyy
    have h0 : ‖planePoint ε y‖⁻¹ * ε = ‖planePoint ε y'‖⁻¹ * ε :=
      congrArg (fun w : Vec n => w 0) hyy
    have h1 := mul_right_cancel₀ hε0 h0
    have h2 : planePoint ε y = planePoint ε y' := smul_right_injective (Vec n)
      (inv_ne_zero (norm_ne_zero_iff.2 (planePoint_ne_zero hε0 y)))
      (by rw [direction, direction, ← h1] at hyy; exact hyy)
    ext i
    exact congrArg (fun w : Vec n => w i.succ) h2
  have hnorm : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin n))), ‖direction ε y‖ = 1 := fun y _ => by
    rw [direction, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (planePoint_ne_zero hε0 y))]
  rw [← himage, AngularForm.integral_cone isOpen_univ (contDiff_direction hε0).contDiffOn hnorm
    hinj _ hint.integrableOn, Measure.restrict_univ, planeIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hy := planePoint_ne_zero hε0 y
  have hr := norm_pos_iff.2 hy
  show _ * _ = ε * β (planePoint ε y) _
  rw [h.integral_weighted (hnorm y trivial), det_direction hε0, h.apply_eq hy, det_planePoint,
    abs_mul, abs_pow, abs_of_pos (inv_pos.2 hr), hε1, mul_one, direction,
    h.density_smul hy (inv_pos.2 hr), mul_left_comm, hε2, mul_one]

/-- **The integral over the sphere** is the difference of those over the two hyperplanes. -/
theorem IsRadial.integral_sphere_eq (h : IsRadial β) :
    Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) (Manifold.pullback (𝓡 n) 𝓘(ℝ, Vec n)
      (Subtype.val : Metric.sphere (0 : Vec n) 1 → Vec n) β) =
      planeIntegral β 1 - planeIntegral β (-1) := by
  have hint := h.continuous_weighted.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_weighted β)
  have h1 := h.integral_cone (Or.inl rfl)
  have h2 := h.integral_cone (Or.inr rfl)
  simp only [one_mul, neg_mul] at h1 h2
  rw [h.integral_sphere, ← h1, ← neg_neg (planeIntegral β (-1)), ← h2, sub_neg_eq_add]
  have hm : ∀ s : ℝ, MeasurableSet {w : Vec n | 0 < s * w 0} := fun s =>
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hd : Disjoint {w : Vec n | 0 < w 0} {w : Vec n | 0 < -w 0} :=
    Set.disjoint_left.2 fun w (hw : 0 < w 0) (hw' : 0 < -w 0) => by linarith
  rw [← setIntegral_union hd (by simpa using hm (-1)) hint.integrableOn hint.integrableOn]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  have hwall : volume {w : Vec n | w 0 = 0} = 0 := by
    refine Measure.addHaar_submodule volume (LinearMap.ker
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).toLinearMap) fun h => ?_
    have h1 : (EuclideanSpace.single 0 1 : Vec n) ∈ LinearMap.ker
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).toLinearMap := h ▸ Submodule.mem_top
    simp at h1
  refine measure_mono_null (fun w hw => ?_) hwall
  by_contra hc
  refine hw fun h => absurd ?_ h
  rcases lt_or_gt_of_ne (show w 0 ≠ 0 from hc) with h | h
  · exact Or.inr (neg_pos.2 h)
  · exact Or.inl h

end FieldTheoryResults.BVBFV.BulkFaceExample
