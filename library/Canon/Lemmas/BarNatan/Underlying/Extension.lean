/-
Curves in the disc and surfaces in the cylinder, continued beyond the boundary.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Homotopy.Equiv

/-!
# Continuing curves and surfaces beyond the boundary

The plane is mapped onto the closed unit disc, radially, by a smooth map which is a bijection of the
disc of radius `2` onto the unit disc and constant on the rays beyond it.  In the same way the space
is mapped onto the solid cylinder.  The preimage of a smooth curve in the disc, or of a smooth
surface in the cylinder, that meets the boundary transversally is a smooth curve or surface without
boundary, which is homotopy equivalent to it.

## Main definitions and results

* `BarNatan.Underlying.shrink`, `BarNatan.Underlying.shrinkSpace`: the two maps.
* `BarNatan.Underlying.IsCollapse`: maps that collapse a space onto a compact set along segments.
* `BarNatan.Underlying.IsCollapse.exists_homotopyEquiv`: the homotopy equivalence.
* `BarNatan.Underlying.isHypersurface_preimage_shrink`,
  `BarNatan.Underlying.isHypersurface_preimage_shrinkSpace`: the continued curves and surfaces.
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

/-! ### The plane and the disc -/

/-- A smooth step in the radius, from `0` at the radius `1` to `1` at the radius `2`. -/
def radialStep (z : ℂ) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 - 1) / 3)

/-- The factor by which the plane is shrunk at a point. -/
def shrinkFactor (z : ℂ) : ℝ := (1 - radialStep z) / 2 + radialStep z * ‖z‖⁻¹

/-- **The plane shrunk onto the closed unit disc**: half the plane near the origin, the nearest
point of the circle beyond the radius `2`. -/
def shrink (z : ℂ) : ℂ := shrinkFactor z • z

/-- The step has its values in the unit interval. -/
theorem radialStep_mem (z : ℂ) : radialStep z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The step is zero in the unit disc. -/
theorem radialStep_of_le {z : ℂ} (h : ‖z‖ ≤ 1) : radialStep z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z])

/-- The step is one beyond the radius `2`. -/
theorem radialStep_of_ge {z : ℂ} (h : 2 ≤ ‖z‖) : radialStep z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

/-- The step is less than one inside the radius `2`. -/
theorem radialStep_lt_one {z : ℂ} (h : ‖z‖ < 2) : radialStep z < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by nlinarith [norm_nonneg z])

/-- Beyond the radius `2` the plane is mapped to the nearest point of the circle. -/
theorem shrink_of_ge {z : ℂ} (h : 2 ≤ ‖z‖) : shrink z = ‖z‖⁻¹ • z := by
  rw [shrink, shrinkFactor, radialStep_of_ge h]
  congr 1
  ring

/-- The unit disc is mapped to the disc of half the radius. -/
theorem shrink_of_le {z : ℂ} (h : ‖z‖ ≤ 1) : shrink z = (1 / 2 : ℝ) • z := by
  rw [shrink, shrinkFactor, radialStep_of_le h]
  congr 1
  ring

/-- The factor is positive. -/
theorem shrinkFactor_pos (z : ℂ) : 0 < shrinkFactor z := by
  obtain ⟨h0, h1⟩ := radialStep_mem z
  rcases h1.lt_or_eq with h | h
  · have : 0 ≤ radialStep z * ‖z‖⁻¹ := by positivity
    rw [shrinkFactor]
    linarith
  · have hz : 1 < ‖z‖ := lt_of_not_ge fun hz => by
      rw [radialStep_of_le hz] at h
      norm_num at h
    rw [shrinkFactor, h]
    have : 0 < ‖z‖⁻¹ := by positivity
    linarith

/-- The radius after shrinking. -/
theorem norm_shrink (z : ℂ) :
    ‖shrink z‖ = (1 - radialStep z) * (‖z‖ / 2) + radialStep z := by
  rw [shrink, norm_smul, Real.norm_of_nonneg (shrinkFactor_pos z).le, shrinkFactor]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialStep_of_le]
  · have := norm_ne_zero_iff.2 hz
    field_simp

/-- The plane is mapped into the unit disc. -/
theorem norm_shrink_le (z : ℂ) : ‖shrink z‖ ≤ 1 := by
  rw [norm_shrink]
  obtain ⟨h0, h1⟩ := radialStep_mem z
  rcases le_or_gt ‖z‖ 2 with h | h
  · nlinarith
  · rw [radialStep_of_ge h.le]
    norm_num

/-- A larger radius stays larger up to the radius `2`. -/
theorem norm_shrink_lt {z w : ℂ} (h : ‖z‖ < ‖w‖) (hw : ‖w‖ ≤ 2) : ‖shrink z‖ < ‖shrink w‖ := by
  have hm : radialStep z ≤ radialStep w := Real.smoothTransition.monotone (by
    have := norm_nonneg z
    have : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
    linarith)
  have h0 := (radialStep_mem w).2
  have h1 := radialStep_lt_one (h.trans_le hw)
  rw [norm_shrink, norm_shrink]
  rcases h0.lt_or_eq with h2 | h2
  · nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h),
      mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 (h.le.trans hw))]
  · rw [h2]
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 (h.trans_le hw))]

/-- The inside of the disc of radius `2` is mapped inside the unit disc. -/
theorem norm_shrink_lt_one {z : ℂ} (h : ‖z‖ < 2) : ‖shrink z‖ < 1 := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  refine (norm_shrink_lt (w := 2) (by rwa [h2]) h2.le).trans_le (norm_shrink_le _)

/-- The step is smooth. -/
theorem contDiff_radialStep : ContDiff ℝ ∞ radialStep :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

/-- Shrinking the plane is a smooth map. -/
theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun z : ℂ => (1 / 2 : ℝ) • z)
      (by fun_prop) ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    exact shrink_of_le (mem_ball_zero_iff.1 hw).le
  · have h1 := contDiff_radialStep.contDiffAt (x := z)
    exact (((contDiffAt_const.sub h1).div_const 2).add
      (h1.mul ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)))).smul contDiffAt_id

/-- Shrinking the plane is injective on the disc of radius `2`. -/
theorem shrink_injOn : InjOn shrink (closedBall 0 2) := by
  intro z hz w hw h
  rw [mem_closedBall_zero_iff] at hz hw
  have hn : ‖z‖ = ‖w‖ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (norm_shrink_lt hlt hw).ne (congrArg norm h)
    · exact (norm_shrink_lt hlt hz).ne' (congrArg norm h)
  have hs : shrinkFactor z = shrinkFactor w := by
    simp only [shrinkFactor, radialStep, hn]
  have h' : shrinkFactor z • z = shrinkFactor w • w := h
  rw [hs] at h'
  exact smul_right_injective ℂ (shrinkFactor_pos w).ne' h'

/-- Every point of the unit disc is the image of a point of the disc of radius `2`. -/
theorem exists_shrink_eq {y : ℂ} (hy : ‖y‖ ≤ 1) : ∃ z ∈ closedBall (0 : ℂ) 2, shrink z = y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp, by simp [shrink]⟩
  have hy1 := norm_ne_zero_iff.2 hy0
  set u : ℂ := ‖y‖⁻¹ • y with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy1]
  have hc : ContinuousOn (fun r : ℝ => ‖shrink (r • u)‖) (Icc 0 2) :=
    (contDiff_shrink.continuous.comp (by fun_prop)).norm.continuousOn
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc zero_le_two hc (show ‖y‖ ∈ Icc _ _ from by
    constructor
    · simp [shrink]
    · have : ‖(2 : ℝ) • u‖ = 2 := by rw [norm_smul, hu1]; norm_num
      rwa [norm_shrink, radialStep_of_ge this.ge, sub_self, zero_mul, zero_add])
  have hr1 : ‖r • u‖ = r := by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr.1]
  refine ⟨r • u, by rw [mem_closedBall_zero_iff, hr1]; exact hr.2, ?_⟩
  have h1 : shrink (r • u) = (shrinkFactor (r • u) * r) • u := by rw [shrink, mul_smul]
  have h2 : shrinkFactor (r • u) * r = ‖y‖ := by
    simp only at h
    rw [← h, h1, norm_smul, hu1, mul_one,
      Real.norm_of_nonneg (mul_nonneg (shrinkFactor_pos _).le hr.1)]
  rw [h1, h2, hu, smul_smul, mul_inv_cancel₀ hy1, one_smul]

/-- Shrinking commutes with rotations. -/
theorem fderiv_shrink_mul_I (z : ℂ) :
    fderiv ℝ shrink z (Complex.I * z) = Complex.I * shrink z := by
  have hd : DifferentiableAt ℝ shrink z := (contDiff_shrink.differentiable (by simp)) z
  have hc : HasDerivAt (fun ε : ℝ => Complex.exp (ε * Complex.I) * z) (Complex.I * z) 0 := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp).mul_const z
    simpa using h
  have h1 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun ε : ℝ =>
    Complex.exp (ε * Complex.I) * z) (l := shrink) (l' := fderiv ℝ shrink z)
    (by simpa using hd.hasFDerivAt) hc
  have h2 : HasDerivAt (fun ε : ℝ => Complex.exp (ε * Complex.I) * shrink z)
      (Complex.I * shrink z) 0 := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      Complex.I).cexp).mul_const (shrink z)
    simpa using h
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_))
  have hn : ‖Complex.exp (ε * Complex.I) * z‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [Function.comp_apply, shrink, shrinkFactor, radialStep, hn, Complex.real_smul]
  ring

/-- Inside the radius `2` shrinking changes the radius. -/
theorem exists_fderiv_shrink_self {z : ℂ} (hz : z ≠ 0) (h2 : ‖z‖ < 2) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ shrink z z = c • z := by
  have hn := norm_pos_iff.2 hz
  have hd : DifferentiableAt ℝ shrink z := (contDiff_shrink.differentiable (by simp)) z
  have hc : HasDerivAt (fun s : ℝ => s • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have h1 := HasFDerivAt.comp_hasDerivAt (x := (1 : ℝ)) (f := fun s : ℝ => s • z) (l := shrink)
    (l' := fderiv ℝ shrink z) (by simpa using hd.hasFDerivAt) hc
  set T : ℝ → ℝ := fun s => Real.smoothTransition (((s * ‖z‖) ^ 2 - 1) / 3) with hT
  have hT1 : HasDerivAt T
      (deriv Real.smoothTransition ((‖z‖ ^ 2 - 1) / 3) * (2 * ‖z‖ ^ 2 / 3)) 1 := by
    have h := ((((hasDerivAt_id (1 : ℝ)).mul_const ‖z‖).pow 2).sub_const 1).div_const 3
    have h' : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((‖z‖ ^ 2 - 1) / 3))
        (((1 * ‖z‖) ^ 2 - 1) / 3) := by
      rw [one_mul]
      exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    refine (h'.comp (1 : ℝ) h).congr_deriv ?_
    simp only [id, one_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    ring
  have h3 : HasDerivAt (fun s : ℝ => (1 - T s) / 2 * s + T s * ‖z‖⁻¹)
      ((1 - T 1) / 2 + deriv Real.smoothTransition ((‖z‖ ^ 2 - 1) / 3) * (2 * ‖z‖ ^ 2 / 3) *
        (‖z‖⁻¹ - 1 / 2)) 1 := by
    refine ((((hT1.const_sub 1).div_const 2).mul (hasDerivAt_id (1 : ℝ))).add
      (hT1.mul_const ‖z‖⁻¹)).congr_deriv ?_
    simp
    ring
  refine ⟨_, ?_, h1.unique ((h3.smul_const z).congr_of_eventuallyEq ?_)⟩
  · have h4 : T 1 < 1 := Real.smoothTransition.lt_one_of_lt_one (by nlinarith)
    have h5 : 0 ≤ deriv Real.smoothTransition ((‖z‖ ^ 2 - 1) / 3) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h6 : 0 ≤ ‖z‖⁻¹ - 1 / 2 := by
      rw [sub_nonneg, one_div]
      exact inv_anti₀ hn h2.le
    have h7 : 0 ≤ deriv Real.smoothTransition ((‖z‖ ^ 2 - 1) / 3) * (2 * ‖z‖ ^ 2 / 3) *
        (‖z‖⁻¹ - 1 / 2) := by positivity
    linarith
  · filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with s hs
    have hn' : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    simp only [Function.comp_apply, shrink, shrinkFactor, radialStep, hn', hT, smul_smul]
    congr 1
    field_simp

/-- **Shrinking is as transverse as can be**: every vector that counts at the image is in the image
of the differential. -/
theorem exists_fderiv_shrink_eq {z v : ℂ} (hv : IsTangentToDisc (shrink z) v) :
    ∃ w, fderiv ℝ shrink z w = v := by
  rcases eq_or_ne z 0 with rfl | hz
  · refine ⟨(2 : ℝ) • v, ?_⟩
    have h : HasFDerivAt shrink ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
      refine ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
      exact shrink_of_le (mem_ball_zero_iff.1 hw).le
    rw [h.fderiv]
    simp
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, v = a • z + b • (Complex.I * z) := by
    refine ⟨(v / z).re, (v / z).im, ?_⟩
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ v hz]
  have hm := shrinkFactor_pos z
  have key : ∃ w, fderiv ℝ shrink z w = a • z := by
    rcases lt_or_ge ‖z‖ 2 with h2 | h2
    · obtain ⟨c, hc, h⟩ := exists_fderiv_shrink_self hz h2
      exact ⟨(a / c) • z, by rw [map_smul, h, smul_smul, div_mul_cancel₀ a hc.ne']⟩
    · refine ⟨0, ?_⟩
      have hn : ‖shrink z‖ = 1 := by
        rw [norm_shrink, radialStep_of_ge h2]
        ring
      have h := hv hn
      have ha : shrinkFactor z * a * ‖z‖ ^ 2 = 0 := by
        rw [← h, hab, shrink, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
      have ha0 : a = 0 := by
        simpa [hm.ne', hz] using ha
      rw [map_zero, ha0, zero_smul]
  obtain ⟨w, hw⟩ := key
  refine ⟨w + (b / shrinkFactor z) • (Complex.I * z), ?_⟩
  rw [map_add, hw, map_smul, fderiv_shrink_mul_I, hab, shrink, mul_smul_comm, smul_smul,
    div_mul_cancel₀ b hm.ne']

/-! ### Maps that collapse segments -/

section Collapse

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace F] [TopologicalSpace F']

/-- The map `f` is injective on the compact set `K` and collapses the rest of the space onto it
along segments. -/
structure IsCollapse (f : E → F) (K : Set E) : Prop where
  continuous : Continuous f
  isCompact : IsCompact K
  injOn : InjOn f K
  exists_eq : ∀ x, ∃ y ∈ K, f y = f x
  apply_eq : ∀ x, ∀ y ∈ K, f y = f x → ∀ t ∈ Icc (0 : ℝ) 1, f ((1 - t) • x + t • y) = f x

/-- A product of collapsing maps collapses. -/
theorem IsCollapse.prodMap {f : E → F} {f' : E' → F'} {K : Set E} {K' : Set E'}
    (h : IsCollapse f K) (h' : IsCollapse f' K') : IsCollapse (Prod.map f f') (K ×ˢ K') where
  continuous := h.continuous.prodMap h'.continuous
  isCompact := h.isCompact.prod h'.isCompact
  injOn := fun x hx y hy e => Prod.ext (h.injOn hx.1 hy.1 (congrArg Prod.fst e))
    (h'.injOn hx.2 hy.2 (congrArg Prod.snd e))
  exists_eq := fun x => by
    obtain ⟨y, hy, e⟩ := h.exists_eq x.1
    obtain ⟨y', hy', e'⟩ := h'.exists_eq x.2
    exact ⟨(y, y'), ⟨hy, hy'⟩, Prod.ext e e'⟩
  apply_eq := fun x y hy e t ht => Prod.ext (h.apply_eq x.1 y.1 hy.1 (congrArg Prod.fst e) t ht)
    (h'.apply_eq x.2 y.2 hy.2 (congrArg Prod.snd e) t ht)

variable [T2Space F] {f : E → F} {K : Set E}

/-- A collapsing map has a continuous inverse with values in the compact set. -/
theorem IsCollapse.exists_section (h : IsCollapse f K) :
    ∃ s : F → E, ContinuousOn s (range f) ∧ ∀ x, s (f x) ∈ K ∧ f (s (f x)) = f x := by
  have hs : ∀ x, Function.invFunOn f K (f x) ∈ K ∧ f (Function.invFunOn f K (f x)) = f x :=
    fun x => Function.invFunOn_pos (h.exists_eq x)
  refine ⟨Function.invFunOn f K, continuousOn_iff_isClosed.2 fun T hT =>
    ⟨f '' (T ∩ K), ((h.isCompact.inter_left hT).image h.continuous).isClosed, ?_⟩, hs⟩
  ext y
  constructor
  · rintro ⟨hy, x, rfl⟩
    exact ⟨⟨_, ⟨hy, (hs x).1⟩, (hs x).2⟩, mem_range_self x⟩
  · rintro ⟨⟨x, ⟨hxT, hxK⟩, rfl⟩, hy⟩
    refine ⟨?_, hy⟩
    rwa [mem_preimage, h.injOn (hs x).1 hxK (hs x).2]

/-- **A set of values and its preimage** in a large convex set are homotopy equivalent, by the
collapsing map. -/
theorem IsCollapse.exists_homotopyEquiv_inter (h : IsCollapse f K) {D : Set E} (hD : Convex ℝ D)
    (hK : K ⊆ D) {P : Set F} (hP : P ⊆ range f) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(f ⁻¹' P ∩ D) P, ∀ x, (e x : F) = f x := by
  obtain ⟨s, hs, hsf⟩ := h.exists_section
  have hsP : ∀ y : P, f (s y) = y := fun y => by
    obtain ⟨x, hx⟩ := hP y.2
    rw [← hx, (hsf x).2]
  let g : C(↥(f ⁻¹' P ∩ D), P) := ⟨fun x => ⟨f x, x.2.1⟩, by have := h.continuous; fun_prop⟩
  have hsm : ∀ y : P, s y ∈ f ⁻¹' P ∩ D := fun y => by
    obtain ⟨x, hx⟩ := hP y.2
    exact ⟨mem_preimage.2 (mem_of_eq_of_mem (hsP y) y.2), hK (hx ▸ (hsf x).1)⟩
  let s' : C(P, ↥(f ⁻¹' P ∩ D)) := ⟨fun y => ⟨s y, hsm y⟩,
    (continuousOn_iff_continuous_domRestrict.1 (hs.mono hP)).subtype_mk hsm⟩
  have hgs : g.comp s' = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hsP y)
  refine ⟨⟨g, s', ⟨?_⟩, hgs ▸ .refl _⟩, fun x => rfl⟩
  exact
    { toFun := fun x => ⟨(1 - (1 - x.1 : ℝ)) • (x.2 : E) + (1 - x.1 : ℝ) • (s' (g x.2) : E), by
        have e := h.apply_eq x.2 _ (hsf x.2).1 (hsf x.2).2 (1 - x.1)
          ⟨sub_nonneg.2 x.1.2.2, sub_le_self _ x.1.2.1⟩
        exact ⟨mem_preimage.2 (mem_of_eq_of_mem e x.2.2.1), hD x.2.2.2 (s' (g x.2)).2.2
          (by linarith [x.1.2.1]) (sub_nonneg.2 x.1.2.2) (sub_add_cancel _ _)⟩⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp) }

/-- **A set of values and its preimage** are homotopy equivalent, by the collapsing map. -/
theorem IsCollapse.exists_homotopyEquiv (h : IsCollapse f K) {P : Set F} (hP : P ⊆ range f) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(f ⁻¹' P) P, ∀ x, (e x : F) = f x := by
  have := h.exists_homotopyEquiv_inter convex_univ (subset_univ K) hP
  rwa [inter_univ] at this

/-- The preimages of connected sets of values under a collapsing map are connected, also in a large
convex set. -/
theorem IsCollapse.isPreconnected_preimage_inter (h : IsCollapse f K) {D : Set E}
    (hD : Convex ℝ D) (hK : K ⊆ D) {P : Set F} (hP : P ⊆ range f) (hc : IsPreconnected P) :
    IsPreconnected (f ⁻¹' P ∩ D) := by
  obtain ⟨s, hs, hsf⟩ := h.exists_section
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hmem : ∀ z ∈ f ⁻¹' P ∩ D, segment ℝ z (s (f z)) ⊆ f ⁻¹' P ∩ D := fun z hz w hw => by
    refine ⟨?_, hD.segment_subset hz.2 (hK (hsf z).1) hw⟩
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image ℝ z (s (f z))).subset hw
    rw [mem_preimage, h.apply_eq z _ (hsf z).1 (hsf z).2 t ht]
    exact hz.1
  have hsP : s '' P ⊆ f ⁻¹' P ∩ D := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hP hy
    exact ⟨by rwa [mem_preimage, (hsf x).2], hK (hsf x).1⟩
  refine ⟨segment ℝ x (s (f x)) ∪ s '' P ∪ segment ℝ y (s (f y)),
    union_subset (union_subset (hmem x hx) hsP) (hmem y hy), Or.inl (Or.inl (left_mem_segment ..)),
    Or.inr (left_mem_segment ..), ?_⟩
  refine IsPreconnected.union (s (f y)) (Or.inr (mem_image_of_mem s hy.1)) (right_mem_segment ..) ?_
    (convex_segment ..).isPreconnected
  exact IsPreconnected.union (s (f x)) (right_mem_segment ..) (mem_image_of_mem s hx.1)
    (convex_segment ..).isPreconnected (hc.image s (hs.mono hP))

/-- A set of values is locally connected if its preimage is. -/
theorem IsCollapse.locallyConnectedSpace (h : IsCollapse f K) {P : Set F} (hP : P ⊆ range f)
    [LocallyConnectedSpace ↥(f ⁻¹' P)] : LocallyConnectedSpace P := by
  obtain ⟨s, hs, hsf⟩ := h.exists_section
  have hsP : ∀ y : P, f (s y) = y := fun y => by
    obtain ⟨x, hx⟩ := hP y.2
    rw [← hx, (hsf x).2]
  let g : ↥(f ⁻¹' P) → P := fun x => ⟨f x, x.2⟩
  have hg : Continuous g := by have := h.continuous; fun_prop
  have hsm : ∀ y : P, s y ∈ f ⁻¹' P := fun y => mem_preimage.2 (mem_of_eq_of_mem (hsP y) y.2)
  let s' : P → ↥(f ⁻¹' P) := fun y => ⟨s y, hsm y⟩
  have hs' : Continuous s' :=
    (continuousOn_iff_continuous_domRestrict.1 (hs.mono hP)).subtype_mk hsm
  have hgs : g ∘ s' = id := funext fun y => Subtype.ext (hsP y)
  exact (IsQuotientMap.of_comp hs' hg (hgs ▸ .id)).isCoinducing.locallyConnectedSpace

end Collapse

/-- Shrinking the plane collapses it onto the disc of radius `2`. -/
theorem isCollapse_shrink : IsCollapse shrink (closedBall 0 2) where
  continuous := contDiff_shrink.continuous
  isCompact := isCompact_closedBall 0 2
  injOn := shrink_injOn
  exists_eq := fun x => exists_shrink_eq (norm_shrink_le x)
  apply_eq := fun x y hy e t ht => by
    rcases le_or_gt ‖x‖ 2 with hx | hx
    · rw [shrink_injOn hy (mem_closedBall_zero_iff.2 hx) e, ← add_smul, sub_add_cancel, one_smul]
    have hx0 : 0 < ‖x‖ := by linarith
    have hy2 : ‖y‖ = 2 := by
      refine (mem_closedBall_zero_iff.1 hy).eq_of_not_lt fun hlt => ?_
      have h1 := norm_shrink_lt_one hlt
      rw [e, norm_shrink, radialStep_of_ge hx.le] at h1
      norm_num at h1
    rw [shrink_of_ge hx.le, shrink_of_ge hy2.ge, hy2] at e
    have hyx : y = (2 * ‖x‖⁻¹) • x := by
      rw [mul_smul, ← e, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    have hc : 2 * ‖x‖⁻¹ ≤ (1 - t) + t * (2 * ‖x‖⁻¹) := by
      have : 2 * ‖x‖⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hx0]
        exact hx.le
      nlinarith [ht.2, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 this)]
    have hc0 : 0 < (1 - t) + t * (2 * ‖x‖⁻¹) := lt_of_lt_of_le (by positivity) hc
    have hp : (1 - t) • x + t • y = ((1 - t) + t * (2 * ‖x‖⁻¹)) • x := by
      rw [hyx, smul_smul, add_smul]
    have hn : ‖((1 - t) + t * (2 * ‖x‖⁻¹)) • x‖ = ((1 - t) + t * (2 * ‖x‖⁻¹)) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le]
    have h2 : 2 ≤ ((1 - t) + t * (2 * ‖x‖⁻¹)) * ‖x‖ := by
      calc (2 : ℝ) = 2 * ‖x‖⁻¹ * ‖x‖ := by field_simp
        _ ≤ _ := by gcongr
    rw [hp, shrink_of_ge (by rwa [hn]), shrink_of_ge hx.le, hn, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hc0.ne', one_mul]

/-- The smooth step collapses the line onto the unit interval. -/
theorem isCollapse_smoothTransition : IsCollapse Real.smoothTransition (Icc 0 1) where
  continuous := Real.smoothTransition.continuous
  isCompact := isCompact_Icc
  injOn := FloerTheory.BorderedUniqueness.Lower.strictMonoOn_smoothStep.injOn
  exists_eq := fun x => ⟨projIcc 0 1 zero_le_one x, Subtype.coe_prop _,
    Real.smoothTransition.projIcc⟩
  apply_eq := fun x y hy e t ht => by
    simp only [smul_eq_mul]
    rcases lt_or_ge x 0 with hx | hx
    · have hy0 : y = 0 := by
        rw [Real.smoothTransition.zero_of_nonpos hx.le, Real.smoothTransition.zero_iff_nonpos] at e
        exact le_antisymm e hy.1
      rw [hy0, Real.smoothTransition.zero_of_nonpos hx.le,
        Real.smoothTransition.zero_of_nonpos (by nlinarith [ht.2])]
    rcases lt_or_ge 1 x with hx' | hx'
    · have hy1 : y = 1 := by
        rw [Real.smoothTransition.one_of_one_le hx'.le,
          Real.smoothTransition.eq_one_iff_one_le] at e
        exact le_antisymm hy.2 e
      rw [hy1, Real.smoothTransition.one_of_one_le hx'.le,
        Real.smoothTransition.one_of_one_le (by nlinarith [ht.2])]
    · rw [FloerTheory.BorderedUniqueness.Lower.strictMonoOn_smoothStep.injOn hy ⟨hx, hx'⟩ e]
      congr 1
      ring

/-! ### Curves and surfaces -/

/-- **The space shrunk onto the solid cylinder.** -/
def shrinkSpace : ℂ × ℝ → ℂ × ℝ := Prod.map shrink Real.smoothTransition

/-- Shrinking the space is a smooth map. -/
theorem contDiff_shrinkSpace : ContDiff ℝ ∞ shrinkSpace :=
  (contDiff_shrink.comp contDiff_fst).prodMk
    (Real.smoothTransition.contDiff.comp contDiff_snd)

/-- Shrinking the space collapses it onto a cylinder of radius `2`. -/
theorem isCollapse_shrinkSpace : IsCollapse shrinkSpace (closedBall 0 2 ×ˢ Icc 0 1) :=
  isCollapse_shrink.prodMap isCollapse_smoothTransition

/-- The space is mapped into the solid cylinder. -/
theorem shrinkSpace_mem (p : ℂ × ℝ) : shrinkSpace p ∈ solidCylinder :=
  ⟨mem_closedBall_zero_iff.2 (norm_shrink_le _), Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩

/-- The image of the plane is the unit disc. -/
theorem range_shrink : range shrink = closedBall 0 1 :=
  Subset.antisymm (range_subset_iff.2 fun z => mem_closedBall_zero_iff.2 (norm_shrink_le z))
    fun _ hy =>
      have ⟨z, _, h⟩ := exists_shrink_eq (mem_closedBall_zero_iff.1 hy)
      ⟨z, h⟩

/-- The values of the smooth step are the unit interval. -/
theorem range_smoothTransition : range Real.smoothTransition = Icc 0 1 := by
  refine Subset.antisymm (range_subset_iff.2 fun z => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩) fun y hy => ?_
  obtain ⟨x, -, h⟩ := intermediate_value_Icc zero_le_one
    Real.smoothTransition.continuous.continuousOn
    (show y ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
      rwa [Real.smoothTransition.zero, Real.smoothTransition.one])
  exact ⟨x, h⟩

/-- The image of the space is the solid cylinder. -/
theorem range_shrinkSpace : range shrinkSpace = solidCylinder := by
  rw [shrinkSpace, range_prodMap, range_shrink, range_smoothTransition, solidCylinder]

/-- **A neat curve continued beyond the disc** is a smooth curve of the plane. -/
theorem isHypersurface_preimage_shrink {S : Set ℂ} (hS : IsNeatCurve S) :
    FurtherNotions.IsHypersurface (shrink ⁻¹' S) := by
  intro p hp
  obtain ⟨U, g, hU, hpU, hg, hgv, hSU⟩ := hS _ hp
  obtain ⟨v, hv, hv0⟩ := hgv _ hpU
  obtain ⟨w, hw⟩ := exists_fderiv_shrink_eq hv
  refine ⟨shrink ⁻¹' U, g ∘ shrink, hU.preimage contDiff_shrink.continuous, hpU,
    (hg.comp contDiff_shrink).contDiffOn, fun x hx => ?_, fun h0 => hv0 ?_⟩
  · have h := Set.ext_iff.1 hSU (shrink x)
    constructor
    · exact fun hxS => (h.1 ⟨hxS, hx⟩).2.2
    · exact fun hx0 => (h.2 ⟨hx, mem_closedBall_zero_iff.2 (norm_shrink_le x), hx0⟩).1
  · have h1 := fderiv_comp p (hg.differentiable (by simp) (shrink p))
      (contDiff_shrink.differentiable (by simp) p)
    rw [← hw, ← ContinuousLinearMap.comp_apply, ← h1, h0, zero_apply]

/-- Every vector that counts at the image is in the image of the differential. -/
theorem exists_fderiv_shrinkSpace_eq {p v : ℂ × ℝ} (hv : IsTangentToCylinder (shrinkSpace p) v) :
    ∃ w, fderiv ℝ shrinkSpace p w = v := by
  obtain ⟨w₁, h₁⟩ := exists_fderiv_shrink_eq hv.1
  obtain ⟨w₂, h₂⟩ : ∃ w₂, w₂ * deriv Real.smoothTransition p.2 = v.2 := by
    rcases le_or_gt p.2 0 with h0 | h0
    · exact ⟨0, by rw [hv.2 (Or.inl (Real.smoothTransition.zero_of_nonpos h0)), zero_mul]⟩
    rcases le_or_gt 1 p.2 with h1 | h1
    · exact ⟨0, by rw [hv.2 (Or.inr (Real.smoothTransition.one_of_one_le h1)), zero_mul]⟩
    · exact ⟨v.2 / deriv Real.smoothTransition p.2, div_mul_cancel₀ _
        (FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos h0 h1).ne'⟩
  refine ⟨(w₁, w₂), ?_⟩
  have d₁ : HasFDerivAt shrink (fderiv ℝ shrink p.1) p.1 :=
    ((contDiff_shrink.differentiable (by simp)) _).hasFDerivAt
  have d₂ : HasFDerivAt Real.smoothTransition (fderiv ℝ Real.smoothTransition p.2) p.2 :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasFDerivAt
  rw [shrinkSpace, (d₁.prodMap p d₂).fderiv]
  refine Prod.ext h₁ ?_
  rw [← h₂]
  exact fderiv_eq_smul_deriv _

/-- **A neat surface continued beyond the cylinder** is a smooth surface of the space. -/
theorem isHypersurface_preimage_shrinkSpace {C : Set (ℂ × ℝ)} (hC : IsNeatSurface C) :
    FurtherNotions.IsHypersurface (shrinkSpace ⁻¹' C) := by
  intro p hp
  obtain ⟨U, g, hU, hpU, hg, hgv, hCU⟩ := hC _ hp
  obtain ⟨v, hv, hv0⟩ := hgv _ hpU
  obtain ⟨w, hw⟩ := exists_fderiv_shrinkSpace_eq hv
  refine ⟨shrinkSpace ⁻¹' U, g ∘ shrinkSpace, hU.preimage contDiff_shrinkSpace.continuous, hpU,
    (hg.comp contDiff_shrinkSpace).contDiffOn, fun x hx => ?_, fun h0 => hv0 ?_⟩
  · have h := Set.ext_iff.1 hCU (shrinkSpace x)
    constructor
    · exact fun hxC => (h.1 ⟨hxC, hx⟩).2.2
    · exact fun hx0 => (h.2 ⟨hx, shrinkSpace_mem x, hx0⟩).1
  · have h1 := fderiv_comp p (hg.differentiable (by simp) (shrinkSpace p))
      (contDiff_shrinkSpace.differentiable (by simp) p)
    rw [← hw, ← ContinuousLinearMap.comp_apply, ← h1, h0, zero_apply]

end BarNatan.Underlying

end
