/-
The bigon of two great circles with a hole, as the multiplicities of a class.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleCrossings
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleDiscs
import Canon.Lemmas.HeegaardFloer.Degree
import Mathlib.Analysis.Complex.Tietze

/-!
# A bigon with a hole

The circle of radius `1 / 4` about `i / 2` lies in the upper half of the unit disc.  Let it be a
second curve beside the real circle, and let a point of it be a second curve beside the unit
circle.  The disc inside the circle is covered once, with the orientation reversed, by a Whitney
disc that is constant on one half of its boundary.  Together with the bigon it makes up a class
whose multiplicities are one on the upper half of the unit disc without the small disc and zero
elsewhere.  The closure of this region is an annulus, no disc.

## Main results

* `FloerAnalysis.GreatCircles.exists_class_annulus`: the class.
* `FloerAnalysis.GreatCircles.isEmpty_homeomorph_of_circle_subset`: a set that contains a circle
  and misses its centre and `∞` is no disc.
-/

open Set Topology Metric Complex OnePoint
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FloerAnalysis

namespace GreatCircles

open HeegaardFloer HeegaardFloer.SphereMaslov HeegaardFloer.WhitneyPath

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-! ### The hole -/

/-- Half the length of the chord of the unit disc at the height of `z`. -/
def halfChord (z : ℂ) : ℝ := √(1 - z.im ^ 2)

/-- The map of the unit disc onto the disc of radius `1 / 4` about `i / 2` that reverses the
orientation and is constant on the left half of the unit circle. -/
def holeMap (z : ℂ) : ℂ :=
  (((z.re + halfChord z) * halfChord z - 1) / 4 : ℝ) +
    (1 / 2 - (z.re + halfChord z) * z.im / 4 : ℝ) * I

/-- The square of half the chord. -/
theorem halfChord_sq {z : ℂ} (hz : z.im ^ 2 ≤ 1) : halfChord z ^ 2 = 1 - z.im ^ 2 :=
  Real.sq_sqrt (by linarith)

/-- The map of the hole multiplies distances from the centre by `1 / 4`. -/
theorem norm_holeMap_sub {z : ℂ} (hz : z.im ^ 2 ≤ 1) : ‖holeMap z - I / 2‖ = ‖z‖ / 4 := by
  have h := halfChord_sq hz
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), div_pow, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  have hre : (holeMap z - I / 2).re = ((z.re + halfChord z) * halfChord z - 1) / 4 := by
    simp [holeMap]
  have him : (holeMap z - I / 2).im = -((z.re + halfChord z) * z.im / 4) := by
    simp [holeMap]
  rw [hre, him]
  have h2 : halfChord z ^ 2 + z.im ^ 2 = 1 := by rw [h]; ring
  linear_combination ((z.re + halfChord z) ^ 2 / 16) * h2 - h2 / 16

/-- The left point of the small circle. -/
def holePoint : ℂ := I / 2 - 1 / 4

/-- The imaginary part of a point of the closed unit disc. -/
theorem im_sq_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : z.im ^ 2 ≤ 1 := by
  have h := Complex.abs_im_le_norm z
  rw [← sq_abs]
  nlinarith [abs_nonneg z.im]

/-- The map of the hole is constant on the left half of the unit circle. -/
theorem holeMap_of_re_nonpos {z : ℂ} (hn : ‖z‖ = 1) (hre : z.re ≤ 0) : holeMap z = holePoint := by
  have h1 : 1 - z.im ^ 2 = (-z.re) ^ 2 := by
    have h := congrArg (· ^ 2) hn
    simp only [← normSq_eq_norm_sq, normSq_apply] at h
    nlinarith
  have h : halfChord z = -z.re := by rw [halfChord, h1, Real.sqrt_sq (by linarith)]
  rw [holeMap, h, holePoint]
  apply Complex.ext <;> simp
  ring

/-- In the open disc a point lies less far left than its chord. -/
theorem re_add_halfChord_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < z.re + halfChord z := by
  have h : z.re ^ 2 < 1 - z.im ^ 2 := by
    have h1 := (sq_lt_one_iff₀ (norm_nonneg z)).2 hz
    rw [← normSq_eq_norm_sq, normSq_apply] at h1
    nlinarith
  have h2 := Real.lt_sqrt_of_sq_lt (x := -z.re) (y := 1 - z.im ^ 2) (by nlinarith)
  rw [halfChord]
  linarith

/-- The map of the hole is injective on the open disc. -/
theorem injOn_holeMap : InjOn holeMap (ball 0 1) := by
  intro z hz w hw h
  rw [mem_ball_zero_iff] at hz hw
  have hz2 := halfChord_sq (im_sq_le_one hz.le)
  have hw2 := halfChord_sq (im_sq_le_one hw.le)
  have hzp := re_add_halfChord_pos hz
  have hwp := re_add_halfChord_pos hw
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [holeMap] at h1 h2
  have hA : z.re + halfChord z = w.re + halfChord w := by
    have : (z.re + halfChord z) ^ 2 = (w.re + halfChord w) ^ 2 := by
      have e1 : (z.re + halfChord z) ^ 2 =
          ((z.re + halfChord z) * halfChord z) ^ 2 + ((z.re + halfChord z) * z.im) ^ 2 := by
        rw [mul_pow, mul_pow, hz2]; ring
      have e2 : (w.re + halfChord w) ^ 2 =
          ((w.re + halfChord w) * halfChord w) ^ 2 + ((w.re + halfChord w) * w.im) ^ 2 := by
        rw [mul_pow, mul_pow, hw2]; ring
      rw [e1, e2, h1, h2]
    exact (sq_eq_sq₀ hzp.le hwp.le).1 this
  rw [hA] at h1 h2
  have hm := mul_left_cancel₀ hwp.ne' h1
  have hi := mul_left_cancel₀ hwp.ne' h2
  exact Complex.ext (by linarith) hi

/-- Every point of the small disc is a value at a point of the open unit disc. -/
theorem exists_holeMap_eq {w : ℂ} (hw : ‖w - I / 2‖ < 1 / 4) : ∃ z, ‖z‖ < 1 ∧ holeMap z = w := by
  set a : ℝ := 4 * w.re + 1 with ha
  set b : ℝ := 2 - 4 * w.im with hb
  have hab : (a - 1) ^ 2 + b ^ 2 < 1 := by
    have h := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
    rw [← normSq_eq_norm_sq, normSq_apply] at h
    simp at h
    nlinarith
  have ha0 : 0 < a := by nlinarith [sq_nonneg b, sq_nonneg a]
  set A : ℝ := √(a ^ 2 + b ^ 2) with hA
  have hA0 : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hA2 : A ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hm : halfChord ⟨A - a / A, b / A⟩ = a / A := by
    rw [halfChord, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    linarith
  have hw' : holeMap ⟨A - a / A, b / A⟩ = w := by
    rw [holeMap, hm]
    apply Complex.ext
    · simp
      field_simp
      linarith
    · simp
      field_simp
      linarith
  refine ⟨_, ?_, hw'⟩
  have h := norm_holeMap_sub (z := ⟨A - a / A, b / A⟩) (by
    change (b / A) ^ 2 ≤ 1
    rw [div_pow, div_le_one (by positivity), hA2]
    nlinarith [sq_nonneg a])
  rw [hw'] at h
  linarith

/-- In the open disc the map of the hole is differentiable and reverses the orientation. -/
theorem exists_hasFDerivAt_holeMap {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt holeMap L z ∧ L.det < 0 := by
  have hp := re_add_halfChord_pos hz
  have hi1 : z.im ^ 2 < 1 := by
    have h := Complex.abs_im_le_norm z
    rw [← sq_abs]
    nlinarith [abs_nonneg z.im]
  have hm0 : 0 < halfChord z := Real.sqrt_pos.2 (by linarith)
  have hr := reCLM.hasFDerivAt (x := z)
  have hi := imCLM.hasFDerivAt (x := z)
  have hq : HasDerivAt (fun y : ℝ => √(1 - y ^ 2)) (-(2 * z.im) / (2 * √(1 - z.im ^ 2))) z.im := by
    simpa using ((hasDerivAt_pow 2 z.im).const_sub 1).sqrt (by linarith : 1 - z.im ^ 2 ≠ 0)
  have hm : HasFDerivAt halfChord ((-z.im / halfChord z) • imCLM) z := by
    refine (hq.comp_hasFDerivAt z hi).congr_fderiv ?_
    congr 1
    rw [halfChord]
    field_simp
  have hs := hr.add hm
  have hF := ((hs.mul hm).sub_const 1).mul_const (4⁻¹ : ℝ)
  have hG := ((hs.mul hi).mul_const (4⁻¹ : ℝ)).const_sub (1 / 2)
  have hL := ((ofRealCLM.hasFDerivAt).comp z hF).add
    (((ofRealCLM.hasFDerivAt).comp z hG).mul_const I)
  refine ⟨_, hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_), ?_⟩
  · simp [holeMap, div_eq_mul_inv]
  · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr]
    simp
    have h2 : halfChord z ^ 2 = 1 - z.im ^ 2 := halfChord_sq hi1.le
    set m := halfChord z
    have e : 4⁻¹ * m * (-(4⁻¹ * (z.im * (-z.im / m))) + (-(4⁻¹ * m) + -(4⁻¹ * z.re))) +
        (4⁻¹ * ((z.re + m) * (-z.im / m)) + 4⁻¹ * (m * (-z.im / m))) * (4⁻¹ * z.im) =
        -((z.re + m) / (16 * m)) := by
      field_simp
      linear_combination (-16 * (z.re + m)) * h2
    rw [e, neg_lt_zero]
    positivity

/-- The map of the hole is continuous. -/
theorem continuous_holeMap : Continuous holeMap := by
  unfold holeMap halfChord
  fun_prop

/-- The disc of the hole on the sphere. -/
def holeDisk : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ) :=
  ⟨fun z _ => (holeMap z : OnePoint ℂ), continuous_pi fun _ =>
    OnePoint.continuous_coe.comp (continuous_holeMap.comp continuous_subtype_val)⟩

/-- The extension of the disc of the hole at a point of the closed disc. -/
theorem diskExtension_holeDisk {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension holeDisk z = fun _ => (holeMap z : OnePoint ℂ) := by
  rw [diskExtension, dif_pos hz]
  rfl

/-- Off the small circle the disc of the hole has multiplicity minus one inside and zero
outside. -/
theorem hasMultiplicity_holeDisk {w : ℂ} (hw : ‖w - I / 2‖ ≠ 1 / 4) :
    HasMultiplicity qS (w : OnePoint ℂ) holeDisk (if ‖w - I / 2‖ < 1 / 4 then -1 else 0) := by
  have hmeet : ∀ z ∈ closedBall (0 : ℂ) 1,
      (∃ P, qS P = diskExtension holeDisk z ∧ ∃ k, P k = (w : OnePoint ℂ)) ↔ holeMap z = w := by
    intro z hz
    rw [diskExtension_holeDisk hz]
    exact ⟨fun ⟨P, hP, k, hk⟩ => OnePoint.coe_injective (by rw [← hk]; exact (congrFun hP k).symm),
      fun h => ⟨_, rfl, 0, by rw [h]⟩⟩
  split_ifs with hlt
  · obtain ⟨z₀, hz₀, rfl⟩ := exists_holeMap_eq hlt
    have hb : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz₀
    obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_holeMap hz₀
    refine ⟨{z₀}, fun _ => -1, fun z hz => ?_, fun z hz => ?_, by simp⟩
    · rw [hmeet z hz, Finset.mem_singleton]
      refine ⟨fun h => injOn_holeMap ?_ hb h, fun h => by rw [h]⟩
      rw [mem_closedBall_zero_iff] at hz
      have h1 := norm_holeMap_sub (im_sq_le_one hz)
      have h2 := norm_holeMap_sub (im_sq_le_one hz₀.le)
      rw [h, h2] at h1
      rw [mem_ball_zero_iff]
      linarith
    · rw [Finset.mem_singleton.1 hz]
      have hev : ∀ᶠ z in 𝓝 z₀, diskExtension holeDisk z = fun _ => (holeMap z : OnePoint ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hb] with z hz
        exact diskExtension_holeDisk (ball_subset_closedBall hz)
      refine ⟨hz₀, fun P hP => ⟨0, ?_, fun k _ => Subsingleton.elim k 0⟩,
        fun z => (holeMap z : OnePoint ℂ), L, rfl, ?_, ?_, ?_, Or.inr rfl, ?_⟩
      · rw [diskExtension_holeDisk (ball_subset_closedBall hb)] at hP
        exact congrFun hP 0
      · exact (OnePoint.continuous_coe.comp continuous_holeMap).continuousAt
      · filter_upwards [hev] with z hz
        exact ⟨_, hz.symm, 0, rfl⟩
      · simpa only [chartAt_coe, chartZero_coe] using hL
      · push_cast
        linarith
  · refine ⟨∅, fun _ => 1, fun z hz => ?_, by simp, by simp⟩
    rw [hmeet z hz]
    simp only [Finset.notMem_empty, iff_false]
    rintro rfl
    rw [mem_closedBall_zero_iff] at hz
    have h1 := norm_holeMap_sub (im_sq_le_one hz)
    rcases (not_lt.1 hlt).lt_or_eq with h | h
    · linarith
    · exact hw h.symm

/-! ### The curves and the class -/

/-- The real circle and the small circle about `i / 2`, as a family of two sets. -/
def realAndCircle : Fin 2 → Set (OnePoint ℂ) :=
  ![realCircle 0, (↑) '' sphere (I / 2 : ℂ) (1 / 4)]

/-- The left point of the small circle lies on it. -/
theorem holePoint_mem : holePoint ∈ sphere (I / 2 : ℂ) (1 / 4) := by
  rw [mem_sphere_iff_norm, holePoint, sub_sub_cancel_left, norm_neg]
  norm_num

/-- One on the upper half of the unit disc without the small disc, zero elsewhere. -/
def annulusWeight (x : OnePoint ℂ) : ℤ :=
  bigonWeight x - ((↑) '' ball (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ)).indicator 1 x

/-- The corners with the point on the small circle are in both tori. -/
theorem addPoint_mem_tori {s : ℂ} (hs : s = 1 ∨ s = -1) :
    addPoint (holePoint : OnePoint ℂ) (pt s) ∈
      torus.model SymmetricProductSpace.mk realAndCircle ∩
        torus.model SymmetricProductSpace.mk (unitAndPoint (holePoint : OnePoint ℂ)) := by
  have h1 : (s : OnePoint ℂ) ∈ realCircle 0 := by
    rcases hs with rfl | rfl <;> simp [coe_mem_realCircle]
  have h2 : (s : OnePoint ℂ) ∈ unitCircle 0 := by
    rcases hs with rfl | rfl <;> simp [coe_mem_unitCircle]
  refine ⟨⟨![s, holePoint], fun k => ?_, rfl⟩, ⟨![s, holePoint], fun k => ?_, rfl⟩⟩ <;>
    fin_cases k
  · exact h1
  · exact ⟨_, holePoint_mem, rfl⟩
  · exact h2
  · rfl

/-- The two points of a pair may be exchanged. -/
theorem addPoint_swap (x y : OnePoint ℂ) : addPoint x (fun _ => y) = addPoint y fun _ => x :=
  (SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨Equiv.swap 0 1, funext fun k => by fin_cases k <;> simp⟩

/-- The disc of the hole with the constant second point `1` is a Whitney disc. -/
theorem isWhitneyDisk_hole :
    IsWhitneyDisk (torus realAndCircle) (torus (unitAndPoint (holePoint : OnePoint ℂ)))
      (addPoint (holePoint : OnePoint ℂ) (pt 1)) (addPoint (holePoint : OnePoint ℂ) (pt 1))
      (addPointDisk ((1 : ℂ) : OnePoint ℂ) holeDisk) := by
  have hv : ∀ z : closedBall (0 : ℂ) 1, addPointDisk ((1 : ℂ) : OnePoint ℂ) holeDisk z =
      addPoint (holeMap z : OnePoint ℂ) (pt 1) := fun z => addPoint_swap _ _
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
  · rw [hv, holeMap_of_re_nonpos (by rw [hz]; simp) (by rw [hz]; simp)]
  · rw [hv, holeMap_of_re_nonpos (by rw [hz]; simp) (by rw [hz]; simp)]
  · rw [hv]
    refine ⟨![((1 : ℂ) : OnePoint ℂ), holeMap z], fun k => ?_, rfl⟩
    fin_cases k
    · exact (coe_mem_realCircle (k := 0)).2 one_im
    · refine ⟨_, ?_, rfl⟩
      rw [mem_sphere_iff_norm, norm_holeMap_sub (im_sq_le_one hn.le), hn]
  · rw [hv, holeMap_of_re_nonpos hn hre]
    exact (addPoint_mem_tori (Or.inl rfl)).2

/-- The bigon without the small disc gives the multiplicities of a class from `-1` to `1` with the
left point of the small circle as second point. -/
theorem exists_class_annulus :
    ∃ φ : WhitneyClass (torus realAndCircle) (torus (unitAndPoint (holePoint : OnePoint ℂ)))
        (addPoint (holePoint : OnePoint ℂ) (pt (-1))) (addPoint (holePoint : OnePoint ℂ) (pt 1)),
      ∀ x ∈ offCircles \ (↑) '' sphere (I / 2 : ℂ) (1 / 4), ∀ n,
        HasClassMultiplicity SymmetricProductSpace.mk realAndCircle
          (unitAndPoint (holePoint : OnePoint ℂ)) x φ n ↔ n = annulusWeight x := by
  have hP := addPoint_mem_tori (Or.inl rfl : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1)
  have hM := addPoint_mem_tori (Or.inr rfl : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1)
  have hu : IsWhitneyDisk (torus realAndCircle) (torus (unitAndPoint (holePoint : OnePoint ℂ)))
      (addPoint (holePoint : OnePoint ℂ) (pt (-1))) (addPoint (holePoint : OnePoint ℂ) (pt 1))
      (bigonTwo holePoint) := by
    obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_bigonTwo (holePoint : OnePoint ℂ)
    refine ⟨h1, h2, fun z hn hre => ?_, h4⟩
    obtain ⟨q, hq, he⟩ := h3 z hn hre
    refine ⟨q, fun k => ?_, he⟩
    fin_cases k
    · exact hq 0
    · exact ⟨_, holePoint_mem, (hq 1).symm⟩
  let φ₁ : WhitneyClass (torus realAndCircle) (torus (unitAndPoint (holePoint : OnePoint ℂ)))
    (addPoint (holePoint : OnePoint ℂ) (pt (-1))) (addPoint (holePoint : OnePoint ℂ) (pt 1)) :=
    Quot.mk _ ⟨_, hu⟩
  let φ₂ : WhitneyClass (torus realAndCircle) (torus (unitAndPoint (holePoint : OnePoint ℂ)))
    (addPoint (holePoint : OnePoint ℂ) (pt 1)) (addPoint (holePoint : OnePoint ℂ) (pt 1)) :=
    Quot.mk _ ⟨_, isWhitneyDisk_hole⟩
  let φ := (classEquiv hM hP).symm
    (Path.Homotopic.Quotient.trans (classEquiv hM hP φ₁) (classEquiv hP hP φ₂))
  refine ⟨φ, fun x hx n => ?_⟩
  have hxp : x ≠ (holePoint : OnePoint ℂ) := fun h => hx.2 ⟨_, holePoint_mem, h.symm⟩
  have hx1 : x ≠ ((1 : ℂ) : OnePoint ℂ) := fun h => by
    rw [h] at hx
    exact (coe_mem_offCircles.1 hx.1).1 one_im
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, (w : OnePoint ℂ) = x := by
    induction x using OnePoint.rec with
    | infty => exact absurd hx.1 infty_notMem_offCircles
    | coe w => exact ⟨w, rfl⟩
  have hw : ‖w - I / 2‖ ≠ 1 / 4 := fun h => hx.2 ⟨w, by rwa [mem_sphere_iff_norm], rfl⟩
  obtain ⟨hxr, hxu⟩ := notMem_of_mem_offCircles hx.1 0
  have hwa : ∀ k, (w : OnePoint ℂ) ∉ realAndCircle k := fun k => by
    fin_cases k
    exacts [hxr, hx.2]
  have hwb : ∀ k, (w : OnePoint ℂ) ∉ unitAndPoint (holePoint : OnePoint ℂ) k := fun k => by
    fin_cases k
    exacts [hxu, hxp]
  obtain ⟨m, hm, huniq⟩ := CLS.existsUnique_hasClassMultiplicity hwa hwb φ
  have e := hasClassMultiplicity_trans (χ := φ) SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff hwa hwb hM hP hP (Equiv.apply_symm_apply _ _)
    ⟨_, hu, rfl, hasMultiplicity_bigonTwo hx.1 hxp⟩
    ⟨_, isWhitneyDisk_hole, rfl, hasMultiplicity_addPointDisk hx1 (hasMultiplicity_holeDisk hw)⟩ hm
  rw [show (HasClassMultiplicity SymmetricProductSpace.mk realAndCircle
    (unitAndPoint (holePoint : OnePoint ℂ)) (w : OnePoint ℂ) φ n ↔ n = m)
    from ⟨huniq n, fun h => h ▸ hm⟩, e, annulusWeight]
  have hmem : (w : OnePoint ℂ) ∈ ((↑) '' ball (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ)) ↔
      ‖w - I / 2‖ < 1 / 4 := by
    rw [OnePoint.coe_injective.mem_set_image, mem_ball_iff_norm]
  by_cases h : ‖w - I / 2‖ < 1 / 4
  · rw [if_pos h, indicator_of_mem (hmem.2 h), Pi.one_apply, sub_eq_add_neg]
  · rw [if_neg h, indicator_of_notMem (fun h' => h (hmem.1 h')), add_zero, sub_zero]

/-! ### The annulus is no disc -/

/-- A set of finite points that contains a circle and misses its centre is no disc. -/
theorem isEmpty_homeomorph_of_circle_subset {A : Set (OnePoint ℂ)} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hA : A ⊆ (↑) '' ({c}ᶜ : Set ℂ)) (hc : (↑) '' sphere c r ⊆ A) :
    IsEmpty (A ≃ₜ closedBall (0 : ℂ) 1) := by
  refine ⟨fun e => ?_⟩
  have hmem : ∀ z : sphere (0 : ℂ) 1, ((c + r * z : ℂ) : OnePoint ℂ) ∈ A := fun z =>
    hc ⟨_, by simp [abs_of_pos hr], rfl⟩
  let f : C(sphere (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => e ⟨_, hmem z⟩, e.continuous.comp (Continuous.subtype_mk
      (OnePoint.continuous_coe.comp (by fun_prop)) _)⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere f
  have hfin : ∀ z, (e.symm (g z) : OnePoint ℂ) ∈ chartZero.source := fun z => by
    obtain ⟨w, -, hw⟩ := hA (e.symm (g z)).2
    rw [← hw, chartZero_source]
    exact mem_range_self w
  let G : ℂ → ℂ := fun z => chartZero (e.symm (g z) : OnePoint ℂ) - c
  have hG : Continuous G := ((chartZero.continuousOn.comp_continuous
    (continuous_subtype_val.comp (e.symm.continuous.comp g.continuous)) hfin)).sub continuous_const
  have h0 : ModelDisk.HasWinding G 0 :=
    ModelDisk.hasWinding_zero_of_forall_ne_zero hG.continuousOn fun z _ h => by
      obtain ⟨w, hw, he⟩ := hA (e.symm (g z)).2
      simp only [G, ← he, chartZero_coe] at h
      exact hw (sub_eq_zero.1 h)
  have h1 : ModelDisk.HasWinding G (0 + 1) := by
    refine ((ModelDisk.hasWinding_const (c := (r : ℂ)) (by exact_mod_cast hr.ne')).mul
      (ModelDisk.hasWinding_sub_const (a := 0) (by simp))).congr fun z hz => ?_
    have hgz : g z = e ⟨_, hmem ⟨z, by simpa using hz⟩⟩ :=
      congrArg (fun k => k ⟨z, by simpa using hz⟩) hg
    simp [G, hgz]
  exact absurd (h0.unique h1) (by norm_num)

/-! ### The region and its vertices -/

/-- The upper half of the unit disc without the closed small disc. -/
def annulusRegion : Set ℂ := {v | v ∈ upperHalf ∧ 1 / 4 < ‖v - I / 2‖}

/-- The points of the closed small disc lie in the upper half of the unit disc. -/
theorem mem_upperHalf_of_norm_le {v : ℂ} (h : ‖v - I / 2‖ ≤ 3 / 8) : v ∈ upperHalf := by
  refine ⟨?_, ?_⟩
  · have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h)).1
    simp at h1
    linarith
  · have h1 : ‖v‖ ≤ ‖v - I / 2‖ + ‖(I / 2 : ℂ)‖ := by
      simpa using norm_add_le (v - I / 2) (I / 2)
    have h2 : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
    linarith

/-- The region with the hole is connected. -/
theorem isConnected_annulusRegion : IsConnected annulusRegion := by
  have hS : sphere (I / 2 : ℂ) (3 / 8) ⊆ annulusRegion := fun v hv => by
    rw [mem_sphere_iff_norm] at hv
    exact ⟨mem_upperHalf_of_norm_le hv.le, by rw [hv]; norm_num⟩
  have hconn : IsPreconnected (sphere (I / 2 : ℂ) (3 / 8)) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
  have h0 : I / 2 + 3 / 8 ∈ sphere (I / 2 : ℂ) (3 / 8) := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left]; norm_num
  refine ⟨⟨_, hS h0⟩, isPreconnected_of_forall (I / 2 + 3 / 8) fun v hv => ?_⟩
  have hpos : 0 < ‖v - I / 2‖ := lt_trans (by norm_num) hv.2
  set w : ℂ := I / 2 + ((3 / 8 / ‖v - I / 2‖ : ℝ) : ℂ) * (v - I / 2) with hw
  have hwS : w ∈ sphere (I / 2 : ℂ) (3 / 8) := by
    rw [mem_sphere_iff_norm, hw, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
  refine ⟨segment ℝ w v ∪ sphere (I / 2 : ℂ) (3 / 8), union_subset (fun u hu => ?_) hS,
    Or.inr h0, Or.inl (right_mem_segment ℝ w v),
    (convex_segment w v).isPreconnected.union w (left_mem_segment ℝ w v) hwS hconn⟩
  refine ⟨convex_upperHalf.segment_subset (hS hwS).1 hv.1 hu, ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
  have e : a • w + b • v - I / 2 = ((a * (3 / 8 / ‖v - I / 2‖) + b : ℝ) : ℂ) * (v - I / 2) := by
    have hb' : (b : ℂ) = 1 - a := by rw [← ofReal_one, ← hab]; push_cast; ring
    rw [hw, real_smul, real_smul]
    push_cast
    rw [hb']
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, mul_assoc,
    div_mul_cancel₀ _ hpos.ne']
  have h1 := mul_le_mul_of_nonneg_left hv.2.le hb
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_add, show b = 1 by linarith, one_mul]
    exact hv.2
  · linarith

/-- Off the curves the weight is one exactly on the region with the hole. -/
theorem support_annulusWeight :
    {x ∈ offCircles \ (↑) '' sphere (I / 2 : ℂ) (1 / 4) | annulusWeight x = 1} =
      ((↑) : ℂ → OnePoint ℂ) '' annulusRegion := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    exact ⟨fun h => absurd h.1.1 infty_notMem_offCircles, fun ⟨v, _, h⟩ => absurd h (by simp)⟩
  | coe v =>
    have hU : (v : OnePoint ℂ) ∈ sphereRegion 0 ↔ v ∈ upperHalf := by
      rw [sphereRegion_eq_image]
      exact OnePoint.coe_injective.mem_set_image
    have hB : (v : OnePoint ℂ) ∈ ((↑) '' ball (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ)) ↔
        ‖v - I / 2‖ < 1 / 4 := by
      rw [OnePoint.coe_injective.mem_set_image, mem_ball_iff_norm]
    have hS : (v : OnePoint ℂ) ∈ ((↑) '' sphere (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ)) ↔
        ‖v - I / 2‖ = 1 / 4 := by
      rw [OnePoint.coe_injective.mem_set_image, mem_sphere_iff_norm]
    rw [OnePoint.coe_injective.mem_set_image]
    constructor
    · rintro ⟨⟨-, hs⟩, h1⟩
      rw [hS] at hs
      have hb : ¬ ‖v - I / 2‖ < 1 / 4 := fun h => by
        have h2 : bigonWeight v = 1 :=
          indicator_of_mem (hU.2 (mem_upperHalf_of_norm_le (by linarith))) _
        rw [annulusWeight, h2, indicator_of_mem (hB.2 h)] at h1
        simp at h1
      rw [annulusWeight, indicator_of_notMem (fun h => hb (hB.1 h)), sub_zero] at h1
      refine ⟨?_, lt_of_le_of_ne (not_lt.1 hb) (Ne.symm hs)⟩
      by_contra h2
      rw [bigonWeight, indicator_of_notMem (fun h => h2 (hU.1 h))] at h1
      simp at h1
    · rintro ⟨hv, hn⟩
      refine ⟨⟨iUnion_sphereRegion ▸ mem_iUnion.2 ⟨0, hU.2 hv⟩, fun h => hn.ne' (hS.1 h)⟩, ?_⟩
      rw [annulusWeight, indicator_of_notMem (fun h => (hB.1 h).not_gt hn), sub_zero]
      exact indicator_of_mem (hU.2 hv) _

/-- The weight takes the values zero and one only. -/
theorem annulusWeight_eq_zero_or_one (x : OnePoint ℂ) :
    annulusWeight x = 0 ∨ annulusWeight x = 1 := by
  by_cases hb : x ∈ ((↑) '' ball (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ))
  · obtain ⟨v, hv, rfl⟩ := hb
    have hU : (v : OnePoint ℂ) ∈ sphereRegion 0 := by
      rw [sphereRegion_eq_image]
      rw [mem_ball_iff_norm] at hv
      exact ⟨v, mem_upperHalf_of_norm_le (by linarith), rfl⟩
    left
    rw [annulusWeight, bigonWeight, indicator_of_mem hU, indicator_of_mem (mem_image_of_mem _ hv)]
    simp
  · rw [annulusWeight, indicator_of_notMem hb, sub_zero]
    by_cases h : x ∈ sphereRegion 0
    · exact Or.inr (indicator_of_mem h _)
    · exact Or.inl (indicator_of_notMem h _)

/-- The closure of the region with the hole lies in the closed upper half of the unit disc without
the open small disc. -/
theorem closure_annulusRegion_subset :
    closure (((↑) : ℂ → OnePoint ℂ) '' annulusRegion) ⊆
      (↑) '' {v : ℂ | 0 ≤ v.im ∧ ‖v‖ ≤ 1 ∧ 1 / 4 ≤ ‖v - I / 2‖} := by
  refine closure_minimal (image_mono fun v hv => ⟨hv.1.1.le, hv.1.2.le, hv.2.le⟩)
    (IsCompact.isClosed (IsCompact.image ?_ OnePoint.continuous_coe))
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
    fun v hv => mem_closedBall_zero_iff.2 hv.2.1
  exact (isClosed_le continuous_const continuous_im).inter
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))

/-- The closure of the region with the hole is no disc. -/
theorem isEmpty_closure_annulusRegion_homeomorph :
    IsEmpty (closure (((↑) : ℂ → OnePoint ℂ) '' annulusRegion) ≃ₜ closedBall (0 : ℂ) 1) := by
  refine isEmpty_homeomorph_of_circle_subset (c := I / 2) (r := 3 / 8) (by norm_num)
    (closure_annulusRegion_subset.trans (image_mono fun v hv h => ?_)) ?_
  · have h1 := hv.2.2
    rw [mem_singleton_iff.1 h, sub_self, norm_zero] at h1
    norm_num at h1
  · refine (image_mono fun v hv => ?_).trans subset_closure
    rw [mem_sphere_iff_norm] at hv
    exact ⟨mem_upperHalf_of_norm_le hv.le, by rw [hv]; norm_num⟩

/-- The corners and the point on the small circle are not in the interior of the annulus. -/
theorem notMem_interior_closure_annulusRegion {v : ℂ} (hv : v = 1 ∨ v = -1 ∨ v = holePoint) :
    (v : OnePoint ℂ) ∉ interior (closure (((↑) : ℂ → OnePoint ℂ) '' annulusRegion)) := by
  intro h
  have h1 := interior_mono closure_annulusRegion_subset h
  have h2 : v ∈ interior {v : ℂ | 0 ≤ v.im ∧ ‖v‖ ≤ 1 ∧ 1 / 4 ≤ ‖v - I / 2‖} := by
    refine interior_maximal (fun w hw => ?_) (isOpen_interior.preimage OnePoint.continuous_coe) h1
    exact OnePoint.coe_injective.mem_set_image.1
      (interior_subset (show (w : OnePoint ℂ) ∈ _ from hw))
  have h3 : 0 < v.im := by
    have := interior_mono (fun w hw => hw.1 : _ ⊆ {w : ℂ | 0 ≤ w.im}) h2
    rwa [Complex.interior_setOfPred_le_im] at this
  have h4 : v ∉ closedBall (I / 2 : ℂ) (1 / 4) := by
    have hsub : {v : ℂ | 0 ≤ v.im ∧ ‖v‖ ≤ 1 ∧ 1 / 4 ≤ ‖v - I / 2‖} ⊆
        (ball (I / 2 : ℂ) (1 / 4))ᶜ := fun w hw hb => (mem_ball_iff_norm.1 hb).not_ge hw.2.2
    have h5 := interior_mono hsub h2
    rwa [interior_compl, closure_ball _ (by norm_num)] at h5
  rcases hv with rfl | rfl | rfl
  · simp at h3
  · simp at h3
  · exact h4 (sphere_subset_closedBall holePoint_mem)

/-! ### The crossings -/

/-- A crossing chart scaled down serves all sets that agree with the first two near the
crossing. -/
theorem exists_isCrossingChart_scale {M : Type*} [TopologicalSpace M] {S A B A' B' : Set M} {p : M}
    {c : OpenPartialHomeomorph S ℂ} (hc : Manifold3.IsCrossingChart S A B p c) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (h : ∀ z ∈ ball (0 : ℂ) r, (((c.symm z : S) : M) ∈ A' ↔ ((c.symm z : S) : M) ∈ A) ∧
      (((c.symm z : S) : M) ∈ B' ↔ ((c.symm z : S) : M) ∈ B)) :
    ∃ c' : OpenPartialHomeomorph S ℂ, Manifold3.IsCrossingChart S A' B' p c' ∧
      ∀ z, c'.symm z = c.symm (r * z) := by
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (inv_ne_zero (ofReal_ne_zero.2 hr.ne'))
  let c' := (c.restrOpen (c.source ∩ c ⁻¹' ball 0 r)
    (c.isOpen_inter_preimage isOpen_ball)).trans m.toOpenPartialHomeomorph
  have hsymm : ∀ z : ℂ, c'.symm z = c.symm (r * z) := fun z => by simp [c', m]
  have hball : ∀ z : ℂ, (r : ℂ) * z ∈ ball (0 : ℂ) r ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.le,
      mul_lt_iff_lt_one_right hr]
  have hsub : ball (0 : ℂ) r ⊆ c.target := hc.1 ▸ ball_subset_ball hr1
  refine ⟨c', ⟨?_, by rw [hsymm, mul_zero]; exact hc.2.1, fun z hz => ?_⟩, hsymm⟩
  · ext z
    simp only [c', m, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, univ_inter, mem_preimage,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.mulLeft₀_symm_apply, inv_inv]
    refine ⟨fun h => (hball z).1 ?_, fun hz => ?_⟩
    · have h2 : c (c.symm ((r : ℂ) * z)) ∈ ball (0 : ℂ) r := h.2.2
      rwa [c.right_inv h.1] at h2
    · have hz' := (hball z).2 hz
      exact ⟨hsub hz', c.map_target (hsub hz'), by
        change c (c.symm ((r : ℂ) * z)) ∈ ball (0 : ℂ) r
        rwa [c.right_inv (hsub hz')]⟩
  · have hz' := (hball z).2 hz
    have h3 := hc.2.2 _ (ball_subset_ball hr1 hz')
    rw [hsymm, (h _ hz').1, (h _ hz').2]
    simpa [hr.ne'] using h3

/-- The union of the real circle and the small circle. -/
theorem iUnion_realAndCircle :
    (⋃ i, realAndCircle i) = realCircle 0 ∪ (↑) '' sphere (I / 2 : ℂ) (1 / 4) := by
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two]
  rfl

/-- A point that the crossing map sends to the disc of radius `1 / 4` is far from the hole. -/
theorem lt_norm_sub_of_crossingMap {s w : ℂ} (hs : s = 1 ∨ s = -1) (hw : ‖w‖ < 1 / 4) :
    1 / 4 < ‖s * (1 + w) / (1 - w) - I / 2‖ := by
  have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have h1 : 3 / 4 < ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this
    linarith
  have h0 : 1 - w ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 : ‖s * (1 + w) / (1 - w) - s‖ ≤ 2 / 3 := by
    rw [show s * (1 + w) / (1 - w) - s = s * (2 * w) / (1 - w) by field_simp; ring, norm_div,
      norm_mul, norm_mul, hs1, one_mul, RCLike.norm_ofNat, div_le_iff₀ (by linarith)]
    linarith
  have h3 : 1 ≤ ‖s - I / 2‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rcases hs with rfl | rfl <;> simp
  have h4 := norm_sub_norm_le (s - I / 2) (s - s * (1 + w) / (1 - w))
  rw [sub_sub_sub_cancel_left, norm_sub_rev s (s * (1 + w) / (1 - w))] at h4
  linarith

/-- The middle of a quarter of the unit disc lies in the quarter. -/
theorem middle_mem_sector (j : ZMod 4) : (1 + I) / 2 * I ^ j.val ∈ sector j := by
  have hI : I ^ j.val * (-I) ^ j.val = 1 := by
    rw [← mul_pow]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, norm_pow, norm_I, one_pow, mul_one, norm_def, Real.sqrt_lt' one_pos]
    norm_num [normSq_apply]
  · rw [mul_assoc, hI]; norm_num
  · rw [mul_assoc, hI]; norm_num

/-- At each corner there is a crossing chart of the curves with the small circle and its point whose
quarters lie in the four regions, off the hole. -/
theorem exists_isCrossingChart_annulus {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ∃ (c : OpenPartialHomeomorph (univ : Set (OnePoint ℂ)) ℂ) (t : ZMod 4 → Fin 4),
      Manifold3.IsCrossingChart univ (⋃ i, realAndCircle i)
        (⋃ i, unitAndPoint (holePoint : OnePoint ℂ) i) (s : OnePoint ℂ) c ∧
      Function.Injective t ∧ ∀ j, ∀ z ∈ sector j,
        ((c.symm z : (univ : Set (OnePoint ℂ))) : OnePoint ℂ) ∈
          sphereRegion (t j) \ (↑) '' closedBall (I / 2 : ℂ) (1 / 4) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hc := isCrossingChart_crossingMap hs
  have hfar : ∀ z ∈ ball (0 : ℂ) (1 / 4),
      (((crossingChartAt s hs0).symm z : (univ : Set (OnePoint ℂ))) : OnePoint ℂ) ∉
        ((↑) '' closedBall (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ)) := by
    rintro z hz ⟨v, hv, he⟩
    rw [crossingChartAt_symm] at he
    rw [OnePoint.coe_injective he, mem_closedBall_iff_norm] at hv
    exact (lt_norm_sub_of_crossingMap hs (mem_ball_zero_iff.1 hz)).not_ge hv
  obtain ⟨c', hc', hsymm⟩ := exists_isCrossingChart_scale hc (r := 1 / 4)
    (A' := ⋃ i, realAndCircle i) (B' := ⋃ i, unitAndPoint (holePoint : OnePoint ℂ) i)
    (by norm_num) (by norm_num) fun z hz => by
      have h := hfar z hz
      rw [iUnion_realAndCircle, iUnion_unitAndPoint]
      exact ⟨or_iff_left fun h' => h (image_mono sphere_subset_closedBall h'),
        or_iff_left fun h' => h ⟨_, sphere_subset_closedBall holePoint_mem, h'.symm⟩⟩
  obtain ⟨t, ht, hreg⟩ : ∃ t : ZMod 4 → Fin 4, Function.Injective t ∧ ∀ j,
      (((crossingChartAt s hs0).symm ((1 + I) / 2 * I ^ j.val) :
        (univ : Set (OnePoint ℂ))) : OnePoint ℂ) ∈ sphereRegion (t j) := by
    rcases hs with rfl | rfl
    · exact ⟨quarterRegionOne, by decide, fun j => (crossingMap_quarter_mem j).1⟩
    · exact ⟨quarterRegionNegOne, by decide, fun j => (crossingMap_quarter_mem j).2⟩
  refine ⟨c', t, hc', ht, fun j z hz => ?_⟩
  have hz1 := mem_ball_zero_iff.1 (Manifold3.sector_subset_ball j hz)
  have h4 : ((1 / 4 : ℝ) : ℂ) * z ∈ ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  rw [hsymm]
  refine ⟨?_, hfar _ h4⟩
  have hsub := (hc.cornerSet_subset_iff j _).2 ⟨_, ⟨_, middle_mem_sector j, rfl⟩,
    mem_connectedComponentIn (hc.cornerSet_subset j ⟨_, middle_mem_sector j, rfl⟩)⟩
  exact connectedComponentIn_offCircles (hreg j) ▸
    hsub ⟨_, Manifold3.smul_mem_sector hz (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num), rfl⟩

/-- The weight of the bigon on the four regions. -/
theorem bigonWeight_of_mem {i : Fin 4} {x : OnePoint ℂ} (h : x ∈ sphereRegion i) :
    bigonWeight x = if i = 0 then 1 else 0 := by
  split_ifs with h0
  · subst h0
    exact indicator_of_mem h _
  · exact indicator_of_notMem (disjoint_right.1 (disjoint_sphereRegion (Ne.symm h0)) h) _

/-- The weight is constant on the regions of the curves with the small circle and its point. -/
theorem annulusWeight_eq_of_mem {x y : OnePoint ℂ} (hy : y ∈ connectedComponentIn
    (univ \ ((⋃ i, realAndCircle i) ∪ ⋃ i, unitAndPoint (holePoint : OnePoint ℂ) i)) x) :
    annulusWeight y = annulusWeight x := by
  have hx : x ∈ univ \ ((⋃ i, realAndCircle i) ∪ ⋃ i, unitAndPoint (holePoint : OnePoint ℂ) i) :=
    connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  refine isPreconnected_connectedComponentIn.constant (fun z hz => ?_) hy
    (mem_connectedComponentIn hx)
  refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := annulusWeight z)).congr ?_)
  have hz' := (connectedComponentIn_subset _ _ hz).2
  rw [iUnion_realAndCircle, iUnion_unitAndPoint] at hz'
  have hoff : z ∈ offCircles := ⟨mem_univ z, fun h => hz' (h.imp Or.inl Or.inl)⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (iUnion_sphereRegion ▸ hoff)
  have h1 : ∀ᶠ w in 𝓝 z, bigonWeight w = bigonWeight z := by
    filter_upwards [(isOpen_sphereRegion i).mem_nhds hi] with w hw
    rw [bigonWeight_of_mem hw, bigonWeight_of_mem hi]
  have h2 : ∀ᶠ w in 𝓝 z, w ∈ ((↑) '' ball (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ)) ↔
      z ∈ ((↑) '' ball (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ)) := by
    by_cases hb : z ∈ ((↑) '' ball (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ))
    · filter_upwards [(OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds hb] with w hw
      exact iff_of_true hw hb
    · have hcl : IsClosed ((↑) '' closedBall (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ)) :=
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
      have hz2 : z ∉ ((↑) '' closedBall (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ)) := fun h => by
        rw [← ball_union_sphere, image_union] at h
        exact h.elim hb fun h => hz' (Or.inl (Or.inr h))
      filter_upwards [hcl.isOpen_compl.mem_nhds hz2] with w hw
      exact iff_of_false (fun h => hw (image_mono ball_subset_closedBall h)) hb
  filter_upwards [h1, h2] with w hw1 hw2
  rw [annulusWeight, annulusWeight, hw1]
  by_cases h : z ∈ ((↑) '' ball (I / 2 : ℂ) (1 / 4) : Set (OnePoint ℂ))
  · rw [indicator_of_mem h, indicator_of_mem (hw2.2 h), Pi.one_apply, Pi.one_apply]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hw2.1 h'))]

/-- At each corner the weight is one in one quarter of every crossing chart and zero in the three
others. -/
theorem sum_annulusWeight_quarters {s : ℂ} (hs : s = 1 ∨ s = -1)
    {c : OpenPartialHomeomorph (univ : Set (OnePoint ℂ)) ℂ}
    (hc : Manifold3.IsCrossingChart univ (⋃ i, realAndCircle i)
      (⋃ i, unitAndPoint (holePoint : OnePoint ℂ) i) (s : OnePoint ℂ) c) :
    ∑ j : ZMod 4, annulusWeight
      ((c.symm ((1 + I) / 2 * I ^ j.val) : (univ : Set (OnePoint ℂ))) : OnePoint ℂ) = 1 := by
  obtain ⟨c', t, hc', ht, hreg⟩ := exists_isCrossingChart_annulus hs
  obtain ⟨σ, hσ⟩ := hc.exists_perm hc'
  have hval : ∀ j : ZMod 4, annulusWeight
      ((c.symm ((1 + I) / 2 * I ^ j.val) : (univ : Set (OnePoint ℂ))) : OnePoint ℂ) =
        if t (σ j) = 0 then 1 else 0 := fun j => by
    have hy := hreg (σ j) _ (middle_mem_sector (σ j))
    have hsub := (hσ j _).2 ((hc'.cornerSet_subset_iff _ _).2 ⟨_, ⟨_, middle_mem_sector (σ j), rfl⟩,
      mem_connectedComponentIn (hc'.cornerSet_subset _ ⟨_, middle_mem_sector (σ j), rfl⟩)⟩)
    rw [annulusWeight_eq_of_mem (hsub ⟨_, middle_mem_sector j, rfl⟩), annulusWeight,
      bigonWeight_of_mem hy.1, indicator_of_notMem
        (fun h => hy.2 (image_mono ball_subset_closedBall h)), sub_zero]
  obtain ⟨j₀, hj₀⟩ := (Finite.injective_iff_surjective_of_equiv
    (ZMod.finEquiv 4).toEquiv.symm).1 (ht.comp σ.injective) 0
  rw [Function.comp_apply] at hj₀
  rw [Finset.sum_eq_single j₀, hval, if_pos hj₀]
  · intro j _ hj
    rw [hval, if_neg fun e => hj (σ.injective (ht (e.trans hj₀.symm)))]
  · exact fun e => absurd (Finset.mem_univ _) e

/-- The corners are the only crossings of the curves with the small circle and its point. -/
theorem eq_of_isCrossingChart_annulus {x : OnePoint ℂ}
    {c : OpenPartialHomeomorph (univ : Set (OnePoint ℂ)) ℂ}
    (hc : Manifold3.IsCrossingChart univ (⋃ i, realAndCircle i)
      (⋃ i, unitAndPoint (holePoint : OnePoint ℂ) i) x c) :
    x = ((1 : ℂ) : OnePoint ℂ) ∨ x = ((-1 : ℂ) : OnePoint ℂ) := by
  have hin : ∀ v ∈ sphere (I / 2 : ℂ) (1 / 4), (v : OnePoint ℂ) ∉ unitCircle 0 := fun v hv h => by
    rw [mem_sphere_iff_norm] at hv
    exact (mem_upperHalf_of_norm_le (by linarith)).2.ne (coe_mem_unitCircle.1 h)
  obtain ⟨h1, h2, h3⟩ := hc
  have h0 := h3 0 (by simp)
  rw [h2, iUnion_realAndCircle] at h0
  rw [iUnion_unitAndPoint] at h0 h3
  rcases h0.2.2 rfl with hu | hq
  · rcases h0.1.2 rfl with hr | ⟨v, hv, rfl⟩
    · exact mem_both_iff.1 ⟨hr, hu⟩
    · exact absurd hu (hin v hv)
  · exfalso
    have ht : (0 : ℂ) ∈ c.target := by rw [h1]; simp
    have hopen : IsOpen (unitCircle 0 : Set (OnePoint ℂ))ᶜ :=
      ((isCompact_sphere (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hcont : ContinuousAt (fun z => ((c.symm z : (univ : Set (OnePoint ℂ))) : OnePoint ℂ)) 0 :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt_symm ht)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
      (hopen.mem_nhds (by rw [h2, hq]; exact hin _ holePoint_mem)))
    set t : ℝ := min ε 1 / 2 with htdef
    have htpos : 0 < t := by positivity
    have hnorm : ‖(t : ℂ) * I‖ = t := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg htpos.le]
    have htε : (t : ℂ) * I ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, hnorm]
      have := min_le_left ε 1
      linarith
    have ht1 : (t : ℂ) * I ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm]
      have := min_le_right ε 1
      linarith
    rcases (h3 _ ht1).2.2 (by simp) with hB | hB
    · exact hsub htε hB
    · have h' := c.symm.injOn (by rw [c.symm_source, h1]; exact ht1)
        (by rw [c.symm_source]; exact ht)
        (Subtype.ext ((mem_singleton_iff.1 hB).trans (h2.trans hq).symm))
      rw [h', norm_zero] at hnorm
      exact htpos.ne hnorm

end GreatCircles

end FloerAnalysis
