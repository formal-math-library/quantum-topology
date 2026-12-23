/-
The universal cover of the punctured disc with one marked point on its boundary.
-/
import Canon.Lemmas.FareySet.DiscModel
import Canon.Lemmas.FareySet.PuncturedPolygon
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.Complex

/-!
# The punctured monogon drawn in the disc

The disc is carried onto the left half plane by `w ↦ (w - 1) / (w + 1)` and the half plane onto
the punctured disc by the exponential: a universal cover, with the deck transformations the
translations by `2 π i k`.  The lifts of the marked point `1` are the points `2 π i k` of the
boundary line and the lift of the puncture is the point at infinity, whose neighbourhoods are the
sets over the neighbourhoods of the puncture.  In the disc these are the points at the angles
`2 arctan (2 π k)` and `π`, in the cyclic order of the cusps of the punctured monogon.

## Main results

* `FareySet.PuncturedDiscModel.surface`, `orientation`, `proj`, `cusp`, `deck`, `conjSurface`.
* `FareySet.PuncturedDiscModel.exists_deck_of_lift`, `exists_deck_of_lift_conj`: the lifts of the
  identity and of the complex conjugation.
-/

noncomputable section

namespace FareySet.PuncturedDiscModel

open Filter Topology Metric
open scoped Manifold ComplexConjugate Real
open DiscModel (disc plane toDisc)
open PuncturedPolygon (Cusp vertex puncture cusp_cases)

/-- The punctured open unit disc. -/
def surface : TopologicalSpace.Opens ℂ :=
  ⟨ball 0 1 ∩ {0}ᶜ, isOpen_ball.inter isOpen_compl_singleton⟩

/-- The punctured disc oriented as the plane. -/
def orientation : Manifold.Orientation 𝓘(ℝ, ℂ) surface :=
  plane.restrictOpens surface

/-- The map of the disc onto the left half plane. -/
def halfPlane (w : ℂ) : ℂ := (w - 1) / (w + 1)

/-- The map back onto the disc. -/
def toCayley (u : ℂ) : ℂ := (1 + u) / (1 - u)

/-- Inside the disc `w + 1` is not zero. -/
theorem add_one_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : w + 1 ≠ 0 := fun h => by
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one] at hw
  exact lt_irrefl _ hw

/-- On the closed left half plane `1 - u` is not zero. -/
theorem one_sub_ne_zero {u : ℂ} (hu : u.re ≤ 0) : 1 - u ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h, Complex.one_re] at hu
  linarith

/-- The disc goes into the left half plane. -/
theorem halfPlane_re_neg {w : ℂ} (hw : ‖w‖ < 1) : (halfPlane w).re < 0 := by
  have h2 : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg w]
  have h3 : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.2 (add_one_ne_zero hw)
  rw [halfPlane, Complex.div_re, ← add_div, div_neg_iff]
  refine Or.inr ⟨?_, h3⟩
  rw [Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
    Complex.add_im, sub_zero, add_zero]
  linarith

/-- The left half plane goes into the disc. -/
theorem toCayley_mem {u : ℂ} (hu : u.re < 0) : toCayley u ∈ disc := by
  show toCayley u ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, toCayley, norm_div, div_lt_one (norm_pos_iff.2 (one_sub_ne_zero hu.le))]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
  nlinarith

/-- The inverse map undoes the map to the half plane. -/
theorem toCayley_halfPlane {w : ℂ} (hw : w + 1 ≠ 0) : toCayley (halfPlane w) = w := by
  unfold toCayley halfPlane
  field_simp
  ring

/-- The map to the half plane undoes its inverse. -/
theorem halfPlane_toCayley {u : ℂ} (hu : 1 - u ≠ 0) : halfPlane (toCayley u) = u := by
  unfold toCayley halfPlane
  field_simp
  ring

/-- The map to the half plane is continuous off minus one. -/
theorem continuousAt_halfPlane {w : ℂ} (hw : w + 1 ≠ 0) : ContinuousAt halfPlane w :=
  (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hw

/-- The inverse map is continuous off one. -/
theorem continuousAt_toCayley {u : ℂ} (hu : 1 - u ≠ 0) : ContinuousAt toCayley u :=
  (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) hu

/-- The covering map, on the plane. -/
def expMap (w : ℂ) : ℂ := Complex.exp (halfPlane w)

/-- The covering map lands in the punctured disc. -/
theorem expMap_mem (e : disc) : expMap e ∈ surface := by
  refine ⟨mem_ball_zero_iff.2 ?_, Complex.exp_ne_zero _⟩
  rw [expMap, Complex.norm_exp, Real.exp_lt_one_iff]
  exact halfPlane_re_neg (DiscModel.norm_lt_one e)

/-- The covering of the punctured disc by the disc. -/
def proj (e : disc) : surface := ⟨expMap e, expMap_mem e⟩

/-- The covering map has a non-zero strict derivative. -/
theorem hasStrictDerivAt_expMap {w : ℂ} (hw : w + 1 ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧ HasStrictDerivAt expMap d w := by
  refine ⟨Complex.exp (halfPlane w) * ((1 * (w + 1) - (w - 1) * 1) / (w + 1) ^ 2),
    mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero ?_ (pow_ne_zero 2 hw)), ?_⟩
  · ring_nf
    norm_num
  · exact (HasStrictDerivAt.div ((hasStrictDerivAt_id w).sub_const 1)
      ((hasStrictDerivAt_id w).add_const 1) hw).cexp

/-! ### Orientation -/

/-- Multiplication by a non-zero number, as a map of the real plane. -/
def mulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective (LinearMap.mulLeft ℝ c)
    ⟨fun _ _ h => mul_left_cancel₀ hc h, fun z => ⟨c⁻¹ * z, by simp [hc]⟩⟩

/-- Multiplication by a non-zero number preserves orientation. -/
theorem det_mulEquiv_pos (c : ℂ) (hc : c ≠ 0) :
    0 < LinearMap.det (mulEquiv c hc : ℂ →ₗ[ℝ] ℂ) := by
  have h : (mulEquiv c hc : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := LinearMap.ext fun _ => rfl
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 hc

/-- The differential of a map into an open set of the plane, read in the plane. -/
theorem exists_hasFDerivAt_val {U : TopologicalSpace.Opens ℂ}
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) U} {f : ℂ → U} {a : ℂ} (h : plane.PreservesAt o f a) :
    ∃ A : ℂ ≃ₗ[ℝ] ℂ, HasFDerivAt (fun z => (f z : ℂ))
        (A.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) a ∧
      _root_.Orientation.map _ A (plane.toFun a) = o.toFun (f a) := by
  obtain ⟨A, hA, ho⟩ := h
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a := by
    by_contra hd
    have := hA (1 : ℂ)
    rw [mfderiv_zero_of_not_mdifferentiableAt hd] at this
    exact one_ne_zero (α := ℂ) (A.map_eq_zero_iff.1 this)
  have hv : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) (f a)
      (ContinuousLinearMap.id ℝ ℂ) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) (f a) :=
      (contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero
    have h2 := h1.hasMFDerivAt
    rwa [Manifold.mfderiv_opens_subtype_val] at h2
  refine ⟨A, ?_, (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans ho⟩
  refine (hasMFDerivAt_iff_hasFDerivAt.1 (hv.comp a hd.hasMFDerivAt)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v => (hA v).symm

/-- A map into an open set of the plane whose differential carries the standard orientation to
`o` preserves orientation. -/
theorem preservesAt_of_hasFDerivAt {U : TopologicalSpace.Opens ℂ}
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) U} {f : ℂ → U} {a : ℂ} {A : ℂ ≃ₗ[ℝ] ℂ}
    (hd : HasFDerivAt (fun z => (f z : ℂ)) (A.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) a)
    (ho : _root_.Orientation.map _ A (plane.toFun a) = o.toFun (f a)) :
    plane.PreservesAt o f a := by
  have hd' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a (A.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) := by
    refine ⟨IsEmbedding.subtypeVal.continuousAt_iff.2 hd.continuousAt, ?_⟩
    exact hd.hasFDerivWithinAt
  refine ⟨A, fun v => by rw [hd'.mfderiv]; rfl, ?_⟩
  exact (Manifold.Orientation.reindex_finCongr_self _ _).trans ho

/-- The covering preserves orientation. -/
theorem preservesAt_proj (e : disc) : plane.PreservesAt orientation (proj ∘ toDisc) (e : ℂ) := by
  obtain ⟨d, hd, hd'⟩ := hasStrictDerivAt_expMap (add_one_ne_zero (DiscModel.norm_lt_one e))
  refine preservesAt_of_hasFDerivAt (A := mulEquiv d hd) ?_ ?_
  · refine ((hd'.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq ?_).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    · filter_upwards [DiscModel.eventually_coe_toDisc e] with z hz
      show expMap (toDisc z : ℂ) = expMap z
      rw [hz]
    · exact mul_comm v d
  · exact (_root_.Orientation.map_eq_iff_det_pos (M := ℂ) _ _ (by simp)).2 (det_mulEquiv_pos d hd)

/-- A parametrisation of the disc which the covering carries to one of the opposite orientation
reverses orientation. -/
theorem preservesAt_neg_of_proj {σ : ℂ → disc} {a : ℂ} (hσ : ContinuousAt σ a)
    (h : plane.PreservesAt (-orientation) (proj ∘ σ) a) :
    plane.PreservesAt (-DiscModel.orientation) σ a := by
  obtain ⟨A, hA, ho⟩ := exists_hasFDerivAt_val h
  have hA0 : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) < 0 :=
    (_root_.Orientation.map_eq_neg_iff_det_neg (M := ℂ) _ A (by simp)).1 ho
  obtain ⟨d, hd, hd'⟩ := hasStrictDerivAt_expMap (add_one_ne_zero (DiscModel.norm_lt_one (σ a)))
  have hinv := hd'.to_localInverse hd
  have hσ' : ContinuousAt (fun z => (σ z : ℂ)) a :=
    continuous_subtype_val.continuousAt.comp hσ
  refine preservesAt_of_hasFDerivAt (A := A.trans (mulEquiv d⁻¹ (inv_ne_zero hd))) ?_ ?_
  · refine (((hinv.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp a hA).congr_of_eventuallyEq
      ?_).congr_fderiv (ContinuousLinearMap.ext fun v => mul_comm _ _)
    exact (hσ'.eventually (HasStrictFDerivAt.eventually_left_inverse
      (hd'.hasStrictFDerivAt_equiv hd))).mono fun z hz => hz.symm
  · refine (_root_.Orientation.map_eq_neg_iff_det_neg (M := ℂ) _ _ (by simp)).2 ?_
    have := det_mulEquiv_pos d⁻¹ (inv_ne_zero hd)
    show LinearMap.det ((mulEquiv d⁻¹ (inv_ne_zero hd) : ℂ →ₗ[ℝ] ℂ) ∘ₗ (A : ℂ →ₗ[ℝ] ℂ)) < 0
    rw [LinearMap.det_comp]
    exact mul_neg_of_pos_of_neg this hA0

/-! ### The cusps -/

/-- The real angle of a cusp. -/
def angle (c : Cusp 1) : ℝ :=
  WithTop.recTopCoe (C := fun _ : WithTop ℤ => ℝ) π (fun k : ℤ => 2 * Real.arctan (2 * π * k)) c

/-- The angle of a lift of the marked point. -/
theorem angle_vertex (k : ℤ) : angle (vertex 1 k) = 2 * Real.arctan (2 * π * k) := rfl

/-- The puncture has angle `π`. -/
theorem angle_puncture : angle (puncture 1) = π := rfl

/-- Two angles differ by less than a full turn. -/
theorem abs_angle_lt (c d : Cusp 1) : |angle c - angle d| < 2 * π := by
  have h : ∀ c, -π < angle c ∧ angle c ≤ π := fun c => by
    induction c using cusp_cases with
    | hp => exact ⟨by linarith [angle_puncture, Real.pi_pos], angle_puncture.le⟩
    | hv k =>
      rw [angle_vertex]
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (2 * π * k),
        Real.arctan_lt_pi_div_two (2 * π * k)]
  rw [abs_lt]
  constructor <;> linarith [(h c).1, (h c).2, (h d).1, (h d).2]

/-- The angles follow the order of the cusps. -/
theorem strictMono_angle : StrictMono angle := by
  intro a b hab
  induction a using cusp_cases with
  | hp => exact absurd hab (PuncturedPolygon.not_puncture_lt _)
  | hv k =>
    induction b using cusp_cases with
    | hp =>
      rw [angle_vertex, angle_puncture]
      linarith [Real.arctan_lt_pi_div_two (2 * π * k)]
    | hv l =>
      rw [angle_vertex, angle_vertex]
      have hkl : (k : ℝ) < l := Int.cast_lt.2 (PuncturedPolygon.vertex_lt_vertex.1 hab)
      have h2 : 2 * π * (k : ℝ) < 2 * π * l := (mul_lt_mul_iff_right₀ Real.two_pi_pos).2 hkl
      linarith [Real.arctan_strictMono h2]

/-- The cusps follow each other as their angles do. -/
theorem sbtw_angle_iff (a b c : Cusp 1) :
    sbtw a b c ↔ sbtw (angle a : Real.Angle) (angle b : Real.Angle) (angle c : Real.Angle) := by
  rw [sbtw_coe_angle_iff_of_abs_sub_lt (abs_angle_lt a b) (abs_angle_lt b c) (abs_angle_lt a c),
    PuncturedPolygon.sbtw_iff]
  simp only [strictMono_angle.lt_iff_lt]

/-- The point of the circle of a vertex. -/
theorem toCircle_angle_vertex (k : ℤ) :
    ((angle (vertex 1 k) : Real.Angle).toCircle : ℂ) = toCayley ((2 * π * k : ℝ) * Complex.I) := by
  rw [Real.Angle.toCircle_coe, Circle.coe_exp, angle_vertex, toCayley]
  set t := 2 * π * (k : ℝ)
  set α := Real.arctan t with hα
  have ht : (t : ℂ) * Real.cos α = Real.sin α := by
    rw [← Complex.ofReal_mul, hα, Real.sin_arctan, Real.cos_arctan, mul_one_div]
  have hsq : ((Real.cos α : ℂ)) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
      Complex.ofReal_one]
  rw [eq_div_iff (one_sub_ne_zero (by simp)), show ((2 * α : ℝ) : ℂ) * Complex.I =
      (α : ℂ) * Complex.I + (α : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← ht]
  rw [← ht] at hsq
  linear_combination (1 + (t : ℂ) * Complex.I) * hsq + ((t : ℂ) ^ 2 *
    (Real.cos α : ℂ) ^ 2 * (1 - (t : ℂ) * Complex.I) + (t : ℂ) * Complex.I * 0) * Complex.I_sq -
    2 * (t : ℂ) ^ 2 * (Real.cos α : ℂ) ^ 2 * Complex.I_sq

/-- The neighbourhoods of a cusp: those of its point of the circle for a lift of the marked point
and the sets over the neighbourhoods of the puncture for the lift of the puncture. -/
def cusp (c : Cusp 1) : Filter disc :=
  WithTop.recTopCoe (C := fun _ : WithTop ℤ => Filter disc) (comap (fun e => (proj e : ℂ)) (𝓝 0))
    (fun k : ℤ => DiscModel.cusp (angle (vertex 1 k) : Real.Angle)) c

/-- The cusp of a lift is that of its angle. -/
theorem cusp_vertex (k : ℤ) :
    cusp (vertex 1 k) = DiscModel.cusp (angle (vertex 1 k) : Real.Angle) := rfl

/-- The cusp of the puncture consists of the points over neighbourhoods of zero. -/
theorem cusp_puncture : cusp (puncture 1) = comap (fun e => (proj e : ℂ)) (𝓝 0) := rfl

/-- Every cusp is a proper filter. -/
theorem cusp_neBot (c : Cusp 1) : (cusp c).NeBot := by
  induction c using cusp_cases with
  | hv k => exact DiscModel.cusp_neBot _
  | hp =>
    rw [cusp_puncture, comap_neBot_iff]
    intro t ht
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 ht
    set x := min (Real.log ε) 0 - 1
    have hx : ((x : ℂ)).re < 0 := by
      rw [Complex.ofReal_re]
      linarith [min_le_right (Real.log ε) 0]
    refine ⟨⟨toCayley x, toCayley_mem hx⟩, hsub (mem_ball_zero_iff.2 ?_)⟩
    show ‖Complex.exp (halfPlane (toCayley x))‖ < ε
    rw [halfPlane_toCayley (one_sub_ne_zero hx.le), Complex.norm_exp, Complex.ofReal_re]
    calc Real.exp x < Real.exp (Real.log ε) :=
          Real.exp_lt_exp.2 (by linarith [min_le_left (Real.log ε) 0])
      _ = ε := Real.exp_log hε

/-- Along the lift of the puncture the points of the disc run into `-1`. -/
theorem tendsto_cusp (c : Cusp 1) :
    Tendsto (Subtype.val : disc → ℂ) (cusp c) (𝓝 ((angle c : Real.Angle).toCircle : ℂ)) := by
  induction c using cusp_cases with
  | hv k => exact tendsto_comap
  | hp =>
    rw [angle_puncture, Real.Angle.toCircle_coe, Circle.coe_exp, Complex.exp_pi_mul_I,
      cusp_puncture]
    have h : Tendsto (fun e : disc => ‖Complex.exp (halfPlane e)‖)
        (comap (fun e => (proj e : ℂ)) (𝓝 0)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun e =>
        norm_pos_iff.2 (Complex.exp_ne_zero _)⟩
      have h0 := (continuous_norm.tendsto (0 : ℂ)).comp
        (tendsto_comap (f := fun e : disc => (proj e : ℂ)))
      rw [norm_zero] at h0
      exact h0
    simp only [Complex.norm_exp] at h
    have h1 := Real.tendsto_log_nhdsGT_zero.comp h
    simp only [Function.comp_def, Real.log_exp] at h1
    have h2 : Tendsto (fun e : disc => ‖1 - halfPlane e‖)
        (comap (fun e => (proj e : ℂ)) (𝓝 0)) atTop := by
      refine tendsto_atTop_mono (fun e => ?_) (tendsto_neg_atBot_atTop.comp h1)
      have := Complex.re_le_norm (1 - halfPlane e)
      simp only [Complex.sub_re, Complex.one_re] at this
      simp only [Function.comp_apply]
      linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop h2).congr fun e => ?_
    have he := add_one_ne_zero (DiscModel.norm_lt_one e)
    rw [show (1 : ℂ) - halfPlane e = 2 / ((e : ℂ) + 1) by unfold halfPlane; field_simp; ring,
      norm_div, sub_neg_eq_add]
    simp

/-- Different cusps have different filters. -/
theorem cusp_injective : Function.Injective cusp := fun a b h => by
  have := cusp_neBot a
  have h1 := tendsto_nhds_unique (tendsto_cusp a) (h ▸ tendsto_cusp b)
  have h2 : (angle a : Real.Angle) = angle b := toCircle_coe_injective h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2
  have h3 := abs_angle_lt a b
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_right Real.two_pi_pos] at h3
  have hk0 : k = 0 := by exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact strictMono_angle.injective hk

/-! ### Lifts -/

/-- The translation by `2 π i k`, on the disc. -/
def deckFun (k : ℤ) (w : ℂ) : ℂ := toCayley (halfPlane w + (2 * π * k : ℝ) * Complex.I)

/-- A deck translation keeps the left half plane. -/
theorem deckFun_re (k : ℤ) (e : disc) :
    (halfPlane e + ((2 * π * k : ℝ) : ℂ) * Complex.I).re < 0 := by
  simpa using halfPlane_re_neg (DiscModel.norm_lt_one e)

/-- Deck translations compose by adding. -/
theorem deckFun_deckFun (k l : ℤ) {w : ℂ} (hw : (halfPlane w).re ≤ 0) :
    deckFun k (deckFun l w) = deckFun (k + l) w := by
  unfold deckFun
  rw [halfPlane_toCayley (one_sub_ne_zero (by simpa using hw))]
  congr 1
  push_cast
  ring

/-- The translation by zero is the identity. -/
theorem deckFun_zero (e : disc) : deckFun 0 e = e := by
  rw [deckFun, Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
    toCayley_halfPlane (add_one_ne_zero (DiscModel.norm_lt_one e))]

/-- A deck translation is continuous off the pole. -/
theorem continuousAt_deckFun (k : ℤ) {w : ℂ} (hw : w + 1 ≠ 0) (hre : (halfPlane w).re ≤ 0) :
    ContinuousAt (deckFun k) w :=
  ContinuousAt.comp (g := toCayley) (f := fun w => halfPlane w + (2 * π * k : ℝ) * Complex.I)
    (continuousAt_toCayley (one_sub_ne_zero (by simpa using hre)))
    ((continuousAt_halfPlane hw).add continuousAt_const)

/-- The deck transformation by `k`. -/
def deck (k : ℤ) : disc ≃ₜ disc where
  toFun e := ⟨deckFun k e, toCayley_mem (deckFun_re k e)⟩
  invFun e := ⟨deckFun (-k) e, toCayley_mem (deckFun_re (-k) e)⟩
  left_inv e := Subtype.ext (by
    show deckFun (-k) (deckFun k e) = e
    rw [deckFun_deckFun _ _ (halfPlane_re_neg (DiscModel.norm_lt_one e)).le, neg_add_cancel,
      deckFun_zero])
  right_inv e := Subtype.ext (by
    show deckFun k (deckFun (-k) e) = e
    rw [deckFun_deckFun _ _ (halfPlane_re_neg (DiscModel.norm_lt_one e)).le, add_neg_cancel,
      deckFun_zero])
  continuous_toFun := continuous_iff_continuousAt.2 fun e =>
    IsEmbedding.subtypeVal.continuousAt_iff.2 ((continuousAt_deckFun k
      (add_one_ne_zero (DiscModel.norm_lt_one e))
      (halfPlane_re_neg (DiscModel.norm_lt_one e)).le).comp continuous_subtype_val.continuousAt)
  continuous_invFun := continuous_iff_continuousAt.2 fun e =>
    IsEmbedding.subtypeVal.continuousAt_iff.2 ((continuousAt_deckFun (-k)
      (add_one_ne_zero (DiscModel.norm_lt_one e))
      (halfPlane_re_neg (DiscModel.norm_lt_one e)).le).comp continuous_subtype_val.continuousAt)

/-- A deck transformation translates by a multiple of `2 π i`. -/
theorem halfPlane_deck (k : ℤ) (e : disc) :
    halfPlane (deck k e : ℂ) = halfPlane e + (2 * π * k : ℝ) * Complex.I :=
  halfPlane_toCayley (one_sub_ne_zero (deckFun_re k e).le)

/-- Deck transformations keep the projection. -/
theorem proj_deck (k : ℤ) (e : disc) : proj (deck k e) = proj e := Subtype.ext (by
  show Complex.exp (halfPlane (deck k e : ℂ)) = Complex.exp (halfPlane e)
  rw [halfPlane_deck, Complex.exp_add, show (((2 * π * k : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * π * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I,
    mul_one])

/-- Deck transformations translate the cusps of the lifts. -/
theorem tendsto_deck_cusp (k : ℤ) (n : ℤ) :
    Tendsto (deck k) (cusp (vertex 1 n)) (cusp (vertex 1 (k + n))) := by
  refine tendsto_comap_iff.2 ?_
  have hu : ((((2 * π * n : ℝ) : ℂ)) * Complex.I).re ≤ 0 := by simp
  set P : ℂ := ((angle (vertex 1 n) : Real.Angle).toCircle : ℂ) with hP
  have hP' : P = toCayley ((2 * π * n : ℝ) * Complex.I) := toCircle_angle_vertex n
  have hv : halfPlane P = (2 * π * n : ℝ) * Complex.I := by
    rw [hP', halfPlane_toCayley (one_sub_ne_zero hu)]
  have hP1 : P + 1 ≠ 0 := fun h => by
    rw [hP', toCayley, div_add_one (one_sub_ne_zero hu), div_eq_zero_iff] at h
    rcases h with h | h
    · ring_nf at h
      norm_num at h
    · exact one_sub_ne_zero hu h
  have h1 : deckFun k P = ((angle (vertex 1 (k + n)) : Real.Angle).toCircle : ℂ) := by
    rw [toCircle_angle_vertex, deckFun, hv]
    congr 1
    push_cast
    ring
  rw [← h1]
  exact (continuousAt_deckFun k hP1 (by rw [hv]; exact hu)).tendsto.comp tendsto_comap

/-- The deck transformations translate the cusps. -/
theorem map_deck_cusp (k : ℤ) (c : Cusp 1) :
    map (deck k) (cusp c) = cusp (Multiplicative.ofAdd k • c) := by
  induction c using cusp_cases with
  | hp =>
    rw [PuncturedPolygon.smul_puncture, cusp_puncture]
    have h : (fun e => (proj e : ℂ)) ∘ deck k = fun e => (proj e : ℂ) :=
      funext fun e => congrArg Subtype.val (proj_deck k e)
    conv_lhs => rw [← h, ← comap_comap, map_comap_of_surjective (deck k).surjective]
  | hv n =>
    rw [PuncturedPolygon.smul_vertex, show n + ((1 : ℕ) : ℤ) *
      Multiplicative.toAdd (Multiplicative.ofAdd k) = k + n by simp [add_comm]]
    refine le_antisymm (tendsto_deck_cusp k n) ?_
    have h := map_mono (m := deck k) (tendsto_deck_cusp (-k) (k + n))
    rw [map_map, neg_add_cancel_left] at h
    refine le_trans (le_of_eq ?_) h
    conv_lhs => rw [← map_id (f := cusp (vertex 1 (k + n)))]
    congr 1
    funext e
    exact ((deck k).apply_symm_apply e).symm

/-- A lift of a map over the exponential differs from a given one by a deck transformation. -/
theorem exists_deck_of_proj_eq {f g : disc → disc} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ e, proj (f e) = proj (g e)) : ∃ k : ℤ, f = deck k ∘ g := by
  have hc : PreconnectedSpace disc :=
    Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
  have hk : ∀ e, ∃ k : ℤ,
      halfPlane (f e : ℂ) = halfPlane (g e : ℂ) + (2 * π * k : ℝ) * Complex.I := fun e => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Subtype.val (h e))
    exact ⟨k, by rw [hk]; push_cast; ring⟩
  choose k hk using hk
  have hcont : ∀ φ : disc → disc, Continuous φ → Continuous fun e => halfPlane (φ e : ℂ) :=
    fun φ hφ => continuous_iff_continuousAt.2 fun e =>
      ContinuousAt.comp (f := fun e => (φ e : ℂ)) (x := e)
        (continuousAt_halfPlane (add_one_ne_zero (DiscModel.norm_lt_one (φ e))))
        (continuous_subtype_val.comp hφ).continuousAt
  have hkc : Continuous fun e => (k e : ℝ) := by
    have : (fun e => (k e : ℝ)) = fun e =>
        ((halfPlane (f e : ℂ)).im - (halfPlane (g e : ℂ)).im) / (2 * π) := funext fun e => by
      rw [eq_div_iff Real.two_pi_pos.ne', hk e]
      simp [mul_comm]
    rw [this]
    exact ((Complex.continuous_im.comp (hcont f hf)).sub
      (Complex.continuous_im.comp (hcont g hg))).div_const _
  refine ⟨k ⟨0, mem_ball_self one_pos⟩, funext fun e => Subtype.ext ?_⟩
  show (f e : ℂ) = deckFun _ (g e : ℂ)
  rw [hc.constant (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hkc)
    (x := ⟨0, mem_ball_self one_pos⟩) (y := e), deckFun, ← hk e,
    toCayley_halfPlane (add_one_ne_zero (DiscModel.norm_lt_one (f e)))]

/-- Every lift of the identity is a deck transformation. -/
theorem exists_deck_of_lift {ψ : disc → disc} (hψ : Continuous ψ)
    (h : ∀ e, proj (ψ e) = proj e) : ∃ k : ℤ, ψ = deck k :=
  exists_deck_of_proj_eq (g := id) hψ continuous_id h

/-- The complex conjugation of the punctured disc. -/
def conjSurface : surface ≃ₜ surface :=
  Complex.conjCLE.toHomeomorph.subtype fun z => by
    show z ∈ ball (0 : ℂ) 1 ∩ {0}ᶜ ↔ conj z ∈ ball (0 : ℂ) 1 ∩ {0}ᶜ
    simp

/-- The complex conjugation of the disc. -/
def conjDisc : disc ≃ₜ disc :=
  Complex.conjCLE.toHomeomorph.subtype fun z => by
    show z ∈ ball (0 : ℂ) 1 ↔ conj z ∈ ball (0 : ℂ) 1
    simp

/-- The map to the half plane commutes with conjugation. -/
theorem halfPlane_conj (w : ℂ) : halfPlane (conj w) = conj (halfPlane w) := by
  simp [halfPlane, map_div₀]

/-- The projection commutes with conjugation. -/
theorem proj_conjDisc (e : disc) : proj (conjDisc e) = conjSurface (proj e) := Subtype.ext (by
  show Complex.exp (halfPlane (conj (e : ℂ))) = conj (Complex.exp (halfPlane e))
  rw [halfPlane_conj, Complex.exp_conj])

/-- The reflection of the cusps. -/
def reflect : Equiv.Perm (Cusp 1) :=
  Function.Involutive.toPerm (fun c => WithTop.map (fun n : ℤ => -n) c) fun c => by
    induction c using cusp_cases with
    | hp => rfl
    | hv n => exact congrArg (vertex 1) (neg_neg n)

/-- The reflection negates the number of a lift. -/
theorem reflect_vertex (n : ℤ) : reflect (vertex 1 n) = vertex 1 (-n) := rfl

/-- The reflection fixes the puncture. -/
theorem reflect_puncture : reflect (puncture 1) = puncture 1 := rfl

/-- The conjugation reflects the cusps. -/
theorem map_conjDisc_cusp (c : Cusp 1) : map conjDisc (cusp c) = cusp (reflect c) := by
  have hsurj := conjDisc.surjective
  induction c using cusp_cases with
  | hp =>
    rw [reflect_puncture, cusp_puncture]
    have h : (fun z : ℂ => conj z) ∘ (fun e => (proj e : ℂ)) ∘ conjDisc =
        fun e => (proj e : ℂ) := funext fun e => by
      show conj (proj (conjDisc e) : ℂ) = (proj e : ℂ)
      rw [proj_conjDisc]
      exact Complex.conj_conj _
    conv_lhs => rw [← h, ← comap_comap, ← comap_comap]
    rw [map_comap_of_surjective hsurj]
    congr 1
    exact (Complex.conjCLE.toHomeomorph.comap_nhds_eq 0).trans (by simp)
  | hv n =>
    rw [reflect_vertex, cusp_vertex, cusp_vertex, angle_vertex, angle_vertex, Int.cast_neg,
      mul_neg, Real.arctan_neg, mul_neg, Real.Angle.coe_neg]
    have h : (Complex.conjCLE.toHomeomorph : ℂ → ℂ) ∘ Subtype.val ∘ conjDisc =
        (Subtype.val : disc → ℂ) := funext fun e => Complex.conj_conj _
    rw [DiscModel.cusp, DiscModel.cusp]
    conv_lhs => rw [← h, ← comap_comap, ← comap_comap]
    rw [map_comap_of_surjective hsurj, Complex.conjCLE.toHomeomorph.comap_nhds_eq,
      Real.Angle.toCircle_neg, Circle.coe_inv_eq_conj]
    rfl

/-- Every lift of the conjugation is a deck transformation after the conjugation. -/
theorem exists_deck_of_lift_conj {ψ : disc → disc} (hψ : Continuous ψ)
    (h : ∀ e, proj (ψ e) = conjSurface (proj e)) : ∃ k : ℤ, ψ = deck k ∘ conjDisc :=
  exists_deck_of_proj_eq hψ conjDisc.continuous fun e => by rw [h, proj_conjDisc]

end FareySet.PuncturedDiscModel

end
