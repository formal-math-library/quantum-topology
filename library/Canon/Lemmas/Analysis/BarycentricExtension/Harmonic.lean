/-
The harmonic measure on the real line seen from a point of the upper half-plane.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Barycentre
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Harmonic measures of the upper half-plane

The harmonic measure seen from `z` has the Poisson density `im z / (π |x - z|²)`.  It is a
probability measure, moved by real Möbius transformations and by the reflection `x ↦ -x` as the
point is.  The coordinate `(x - w) / (x - w̄)` of the line centred at `w` is a shift of the Cayley
coordinate, and has mean zero and vanishing second moment seen from `w` itself.

## Main definitions

* `BarycentricExtension.poisson`, `BarycentricExtension.harmonic`: the harmonic measure.
* `BarycentricExtension.centredCoord`: the coordinate centred at a point.
* `BarycentricExtension.realMoebius`: a real Möbius map on complex numbers.

## Main results

* `BarycentricExtension.map_moebius_harmonic`, `BarycentricExtension.map_neg_harmonic`.
* `BarycentricExtension.centredCoord_eq_discShift`: the centred coordinate is a shift.
* `BarycentricExtension.integral_centredCoord_self`: its first two moments.
-/

open Complex MeasureTheory Set
open Port (discShift)
open Kleinian.Uniformisation (cayleyCoord)
open scoped ComplexConjugate ENNReal Real

noncomputable section

namespace BarycentricExtension

variable {z w : ℂ} {a b c d : ℝ}

/-- The Poisson kernel of the upper half-plane. -/
def poisson (z : ℂ) (x : ℝ) : ℝ :=
  z.im / (π * normSq ((x : ℂ) - z))

/-- The harmonic measure seen from `z`. -/
def harmonic (z : ℂ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (poisson z x)

/-- The coordinate of the line centred at `w`. -/
def centredCoord (w : ℂ) (x : ℝ) : ℂ :=
  ((x : ℂ) - w) / ((x : ℂ) - conj w)

/-- A real Möbius map at a complex point. -/
def realMoebius (a b c d : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) * z + b) / ((c : ℂ) * z + d)

/-- A point off the line differs from every real number. -/
theorem ofReal_sub_ne_zero (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - z ≠ 0 := fun h =>
  hz (by simp [← sub_eq_zero.1 h])

/-- A point off the line differs from every real number, also after conjugation. -/
theorem ofReal_sub_conj_ne_zero (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - conj z ≠ 0 :=
  ofReal_sub_ne_zero (by simpa using hz) x

/-- The Poisson kernel is positive. -/
theorem poisson_pos (hz : 0 < z.im) (x : ℝ) : 0 < poisson z x :=
  div_pos hz (mul_pos Real.pi_pos (normSq_pos.2 (ofReal_sub_ne_zero hz.ne' x)))

/-- The Poisson kernel is continuous. -/
theorem continuous_poisson (hz : 0 < z.im) : Continuous (poisson z) :=
  continuous_const.div (continuous_const.mul (continuous_normSq.comp
    (continuous_ofReal.sub continuous_const))) fun x => (mul_pos Real.pi_pos
      (normSq_pos.2 (ofReal_sub_ne_zero hz.ne' x))).ne'

/-- The Poisson kernel in real terms. -/
theorem poisson_eq (hz : 0 < z.im) (x : ℝ) :
    poisson z x = (π * z.im)⁻¹ * (1 + ((x - z.re) / z.im) ^ 2)⁻¹ := by
  rw [poisson, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, ← mul_inv, eq_comm,
    inv_eq_iff_eq_inv, inv_div]
  field_simp
  ring

/-- The Poisson kernel is integrable. -/
theorem integrable_poisson (hz : 0 < z.im) : Integrable (poisson z) := by
  simp only [funext (poisson_eq hz)]
  exact (((integrable_inv_one_add_sq).comp_div hz.ne').comp_sub_right z.re).const_mul _

/-- The Poisson kernel has integral one. -/
theorem integral_poisson (hz : 0 < z.im) : ∫ x, poisson z x = 1 := by
  simp only [funext (poisson_eq hz)]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => (1 + (x / z.im) ^ 2)⁻¹) z.re,
    Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq,
    abs_of_pos hz, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- The harmonic measure is a probability measure. -/
theorem isProbabilityMeasure_harmonic (hz : 0 < z.im) : IsProbabilityMeasure (harmonic z) := by
  refine ⟨?_⟩
  rw [harmonic, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_poisson hz)
      (ae_of_all _ fun x => (poisson_pos hz x).le), integral_poisson hz, ENNReal.ofReal_one]

/-- The harmonic measure of the centre. -/
instance : IsProbabilityMeasure (harmonic I) :=
  isProbabilityMeasure_harmonic (by simp)

/-- Null sets of the line are null for the harmonic measures. -/
theorem harmonic_absolutelyContinuous (z : ℂ) : harmonic z ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- A countable set is null. -/
theorem harmonic_countable {s : Set ℝ} (hs : s.Countable) : harmonic z s = 0 :=
  harmonic_absolutelyContinuous z (hs.measure_zero _)

/-- Integrals against the harmonic measure. -/
theorem integral_harmonic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hz : 0 < z.im)
    (f : ℝ → E) : ∫ x, f x ∂harmonic z = ∫ x, poisson z x • f x := by
  rw [harmonic, integral_withDensity_eq_integral_toReal_smul
    (continuous_poisson hz).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (poisson_pos hz _).le]

/-! ### Möbius maps -/

/-- The denominator of a real Möbius map off the line. -/
theorem denom_ne_zero (hdet : 0 < a * d - b * c) (hz : z.im ≠ 0) : (c : ℂ) * z + d ≠ 0 := by
  intro h
  have h1 : c * z.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := (mul_eq_zero.1 h1).resolve_right hz
  have h2 : d = 0 := by simpa [hc] using congrArg Complex.re h
  simp [hc, h2] at hdet

/-- The imaginary part after a real Möbius map. -/
theorem im_realMoebius (a b c d : ℝ) (z : ℂ) :
    (realMoebius a b c d z).im = (a * d - b * c) * z.im / normSq ((c : ℂ) * z + d) := by
  simp only [realMoebius, div_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

/-- A real Möbius map of positive determinant keeps the upper half-plane. -/
theorem im_realMoebius_pos (hdet : 0 < a * d - b * c) (hz : 0 < z.im) :
    0 < (realMoebius a b c d z).im := by
  rw [im_realMoebius]
  exact div_pos (mul_pos hdet hz) (normSq_pos.2 (denom_ne_zero hdet hz.ne'))

/-- A real Möbius map at a real point, off its pole. -/
theorem ofReal_moebius (x : ℝ) :
    (((a * x + b) / (c * x + d) : ℝ) : ℂ) = realMoebius a b c d x := by
  simp [realMoebius]

/-- The difference of two values of a Möbius map. -/
theorem realMoebius_sub {x : ℂ} (hx : (c : ℂ) * x + d ≠ 0) (hz : (c : ℂ) * z + d ≠ 0) :
    realMoebius a b c d x - realMoebius a b c d z =
      ((a * d - b * c : ℝ) : ℂ) * (x - z) / (((c : ℂ) * x + d) * ((c : ℂ) * z + d)) := by
  rw [realMoebius, realMoebius, div_sub_div _ _ hx hz]
  push_cast
  ring

/-- The Poisson kernel under a Möbius map. -/
theorem poisson_moebius (hdet : 0 < a * d - b * c) (hz : 0 < z.im) {x : ℝ} (hx : c * x + d ≠ 0) :
    |(a * d - b * c) / (c * x + d) ^ 2| *
      poisson (realMoebius a b c d z) ((a * x + b) / (c * x + d)) = poisson z x := by
  have hx' : (c : ℂ) * (x : ℂ) + d ≠ 0 := by exact_mod_cast hx
  have hz' := denom_ne_zero hdet hz.ne'
  have hn : normSq ((c : ℂ) * z + d) ≠ 0 := fun h => hz' (normSq_eq_zero.1 h)
  have hxz : normSq ((x : ℂ) - z) ≠ 0 :=
    fun h => ofReal_sub_ne_zero hz.ne' x (normSq_eq_zero.1 h)
  have hn' : normSq ((c : ℂ) * x + d) = (c * x + d) ^ 2 := by
    rw [show (c : ℂ) * x + d = ((c * x + d : ℝ) : ℂ) by push_cast; ring, normSq_ofReal, sq]
  rw [poisson, poisson, ofReal_moebius, realMoebius_sub hx' hz', map_div₀, map_mul, map_mul,
    normSq_ofReal, hn', im_realMoebius, abs_div, abs_of_pos hdet, abs_of_nonneg (sq_nonneg _)]
  field_simp

/-- The harmonic measures are moved by Möbius maps as the points are. -/
theorem map_moebius_harmonic (hdet : 0 < a * d - b * c) (hz : 0 < z.im) :
    (harmonic z).map (fun x => (a * x + b) / (c * x + d)) = harmonic (realMoebius a b c d z) := by
  set T : ℝ → ℝ := fun x => (a * x + b) / (c * x + d)
  have hT : Measurable T := ((measurable_const.mul measurable_id).add_const b).div
    ((measurable_const.mul measurable_id).add_const d)
  set S : Set ℝ := {x | c * x + d ≠ 0}
  have hS : MeasurableSet S := (((measurable_const.mul measurable_id).add_const d)
    (measurableSet_singleton (0 : ℝ))).compl
  have hder : ∀ x ∈ S, HasDerivWithinAt T ((a * d - b * c) / (c * x + d) ^ 2) S x := by
    intro x hx
    refine HasDerivAt.hasDerivWithinAt ?_
    have := (((hasDerivAt_id x).const_mul a).add_const b).fun_div
      (((hasDerivAt_id x).const_mul c).add_const d) hx
    refine this.congr_deriv ?_
    simp only [id_eq]
    ring
  have hinj : InjOn T S := fun x hx y hy h => by
    simp only [T] at h
    rw [div_eq_div_iff hx hy] at h
    have : (a * d - b * c) * (x - y) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdet.ne')
  have hnullS : (Sᶜ : Set ℝ) =ᵐ[volume] (∅ : Set ℝ) := by
    refine ae_eq_empty.2 (Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _)
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_not] at hx hy
    by_cases hc : c = 0
    · have hd : d = 0 := by simpa [hc] using hx
      simp [hc, hd] at hdet
    · exact mul_left_cancel₀ hc (by linarith)
  have hS' : S =ᵐ[volume] (univ : Set ℝ) := by
    simpa using hnullS.compl
  have himage : T '' S =ᵐ[volume] (univ : Set ℝ) := by
    refine ae_eq_univ.2 (measure_mono_null (t := {y | c * y - a = 0}) (fun y hy => ?_) ?_)
    · by_contra hy'
      refine hy ⟨(b - d * y) / (c * y - a), ?_, ?_⟩
      · show c * ((b - d * y) / (c * y - a)) + d ≠ 0
        rw [mul_div_assoc', div_add' _ _ _ hy', div_ne_zero_iff]
        exact ⟨by intro h; linarith, hy'⟩
      · show (a * ((b - d * y) / (c * y - a)) + b) / (c * ((b - d * y) / (c * y - a)) + d) = y
        rw [mul_div_assoc', div_add' _ _ _ hy', mul_div_assoc' c, div_add' _ _ _ hy',
          div_div_div_cancel_right₀ hy', div_eq_iff (fun h => by linarith)]
        ring
    · refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
      simp only [mem_ofPred_eq] at hx hy
      by_cases hc : c = 0
      · have ha : a = 0 := by simpa [hc] using hx
        simp [hc, ha] at hdet
      · exact mul_left_cancel₀ hc (by linarith)
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hT hs, harmonic, harmonic, withDensity_apply _ (hT hs),
    withDensity_apply _ hs, ← lintegral_indicator (hT hs), ← lintegral_indicator hs,
    ← setLIntegral_univ (s.indicator _), ← setLIntegral_congr himage,
    lintegral_image_eq_lintegral_abs_deriv_mul hS hder hinj, setLIntegral_congr hS',
    setLIntegral_univ]
  refine lintegral_congr_ae ?_
  filter_upwards [hS'] with x hx
  have hxS : x ∈ S := (eq_iff_iff.1 hx).2 trivial
  by_cases hxs : x ∈ T ⁻¹' s
  · rw [indicator_of_mem hxs, indicator_of_mem (show T x ∈ s from hxs), ← ENNReal.ofReal_mul
      (abs_nonneg _), poisson_moebius hdet hz hxS]
  · rw [indicator_of_notMem hxs, indicator_of_notMem (show T x ∉ s from hxs), mul_zero]

/-- The affine map to a point moves the harmonic measure of `i` to its own. -/
theorem map_affine_harmonic (hz : 0 < z.im) :
    (harmonic I).map (fun s => z.re + z.im * s) = harmonic z := by
  have h := map_moebius_harmonic (a := z.im) (b := z.re) (c := 0) (d := 1) (z := I)
    (by simpa using hz) (by simp)
  rw [show realMoebius z.im z.re 0 1 I = z by
    simp only [realMoebius, ofReal_zero, zero_mul, zero_add, ofReal_one, div_one]
    rw [add_comm, re_add_im]] at h
  convert h using 2
  funext s
  simp [add_comm]

/-- The reflection of the line moves the harmonic measures as that of the plane does. -/
theorem map_neg_harmonic (z : ℂ) : (harmonic z).map Neg.neg = harmonic (-conj z) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_neg hs, harmonic, harmonic,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding _ s]
  refine setLIntegral_congr_fun (measurable_neg hs) fun x _ => ?_
  simp only [poisson, neg_im, conj_im, neg_neg, ofReal_neg, sub_neg_eq_add]
  congr 3
  rw [← normSq_conj, ← normSq_neg]
  congr 1
  simp only [map_sub, conj_ofReal]
  ring

/-! ### The centred coordinate -/

/-- The centred coordinate is on the circle. -/
theorem norm_centredCoord (hw : w.im ≠ 0) (x : ℝ) : ‖centredCoord w x‖ = 1 := by
  rw [centredCoord, norm_div, show (x : ℂ) - conj w = conj ((x : ℂ) - w) by simp, norm_conj,
    div_self (norm_ne_zero_iff.2 (ofReal_sub_ne_zero hw x))]

/-- The centred coordinate is continuous. -/
theorem continuous_centredCoord (hw : w.im ≠ 0) : Continuous (centredCoord w) :=
  (continuous_ofReal.sub continuous_const).div (continuous_ofReal.sub continuous_const)
    (ofReal_sub_conj_ne_zero hw)

/-- The centred coordinate is injective. -/
theorem injective_centredCoord (hw : w.im ≠ 0) : Function.Injective (centredCoord w) := by
  intro x y h
  rw [centredCoord, centredCoord,
    div_eq_div_iff (ofReal_sub_conj_ne_zero hw x) (ofReal_sub_conj_ne_zero hw y)] at h
  have h' : (w - conj w) * ((x : ℂ) - y) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (by simpa [sub_conj] using h1) hw
  · exact_mod_cast sub_eq_zero.1 h1

/-- At `i` it is the Cayley coordinate. -/
theorem centredCoord_I (x : ℝ) : centredCoord I x = cayleyCoord x := by
  simp [centredCoord, cayleyCoord]

/-- The centred coordinate is a shift of the Cayley coordinate, turned. -/
theorem centredCoord_eq_discShift (hw : 0 < w.im) (x : ℝ) :
    centredCoord w x = (1 - conj (cayleyCoord w)) / (1 - cayleyCoord w) *
      discShift (cayleyCoord w) (centredCoord I x) := by
  have hxw := ofReal_sub_conj_ne_zero hw.ne' x
  have hxi : (x : ℂ) + I ≠ 0 := by
    simpa using ofReal_sub_conj_ne_zero (z := I) (by simp) x
  have hwi := Kleinian.Uniformisation.add_I_ne_zero_of_im_pos hw
  have hwi' : conj w - I ≠ 0 := by
    simpa [← sub_eq_add_neg] using (starRingEnd ℂ).injective.ne hwi
  have hI := I_ne_zero
  have n1 : cayleyCoord (x : ℂ) - cayleyCoord w = 2 * I * (x - w) / ((x + I) * (w + I)) := by
    rw [cayleyCoord, cayleyCoord, div_sub_div _ _ hxi hwi]
    ring
  have n2 : 1 - conj (cayleyCoord w) * cayleyCoord (x : ℂ) =
      -(2 * I * (x - conj w)) / ((conj w - I) * (x + I)) := by
    simp only [cayleyCoord, map_div₀, map_sub, map_add, conj_I, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hwi' hxi)]
    ring
  have n3 : 1 - cayleyCoord w = 2 * I / (w + I) := by
    rw [cayleyCoord, one_sub_div hwi]
    ring
  have n4 : 1 - conj (cayleyCoord w) = -(2 * I) / (conj w - I) := by
    simp only [cayleyCoord, map_div₀, map_sub, map_add, conj_I, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [one_sub_div hwi']
    ring
  rw [centredCoord_I, discShift, n1, n2, n3, n4, centredCoord]
  field_simp

/-- An affine change of both entries keeps the centred coordinate. -/
theorem centredCoord_affine {k : ℝ} (hk : k ≠ 0) (l : ℝ) (w : ℂ) (x : ℝ) :
    centredCoord (k * w + l) (k * x + l) = centredCoord w x := by
  simp only [centredCoord, map_add, map_mul, conj_ofReal, ofReal_add, ofReal_mul,
    add_sub_add_right_eq_sub, ← mul_sub]
  exact mul_div_mul_left _ _ (ofReal_ne_zero.2 hk)

/-- A Möbius map turns the centred coordinate. -/
theorem centredCoord_moebius (hdet : 0 < a * d - b * c) (hw : 0 < w.im) {x : ℝ}
    (hx : c * x + d ≠ 0) :
    centredCoord (realMoebius a b c d w) ((a * x + b) / (c * x + d)) =
      ((c : ℂ) * conj w + d) / ((c : ℂ) * w + d) * centredCoord w x := by
  have hx' : (c : ℂ) * (x : ℂ) + d ≠ 0 := by exact_mod_cast hx
  have hw' := denom_ne_zero hdet hw.ne'
  have hwc : (c : ℂ) * conj w + d ≠ 0 := denom_ne_zero hdet (by simpa using hw.ne')
  have hdet' : ((a * d - b * c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hdet.ne'
  have hxw := ofReal_sub_conj_ne_zero hw.ne' x
  have hc : conj (realMoebius a b c d w) = realMoebius a b c d (conj w) := by simp [realMoebius]
  rw [centredCoord, centredCoord, ofReal_moebius, hc, realMoebius_sub hx' hw',
    realMoebius_sub hx' hwc]
  field_simp
  rw [mul_comm (↑x - w), mul_div_mul_left _ _ (by rwa [mul_comm] at hx')]

/-- Seen from its centre the centred coordinate has mean zero and second moment zero. -/
theorem integral_centredCoord_self :
    ∫ x, centredCoord I x ∂harmonic I = 0 ∧ ∫ x, centredCoord I x ^ 2 ∂harmonic I = 0 := by
  have hm := continuous_centredCoord (w := I) (by simp)
  have key : ∀ {a b c d : ℝ}, 0 < a * d - b * c → realMoebius a b c d I = I → ∀ n : ℕ,
      ∫ x, centredCoord I x ^ n ∂harmonic I =
        (((c : ℂ) * (-I) + d) / ((c : ℂ) * I + d)) ^ n * ∫ x, centredCoord I x ^ n ∂harmonic I := by
    intro a b c d hdet hfix n
    conv_lhs => rw [← hfix, ← map_moebius_harmonic hdet (z := I) (by simp)]
    have hmap : Measurable fun x : ℝ => (a * x + b) / (c * x + d) :=
      ((measurable_const.mul measurable_id).add_const b).div
        ((measurable_const.mul measurable_id).add_const d)
    rw [integral_map hmap.aemeasurable (f := fun x => centredCoord (realMoebius a b c d I) x ^ n)
      ((continuous_centredCoord (w := realMoebius a b c d I) (by rw [hfix]; simp)).pow n
        ).aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hpole : ∀ᵐ x ∂harmonic I, c * x + d ≠ 0 := by
      rw [ae_iff]
      refine harmonic_countable (Set.Subsingleton.countable fun x hx y hy => ?_)
      simp only [mem_ofPred_eq, not_not] at hx hy
      by_cases hc : c = 0
      · have hd : d = 0 := by simpa [hc] using hx
        simp [hc, hd] at hdet
      · exact mul_left_cancel₀ hc (by linarith)
    filter_upwards [hpole] with x hx
    rw [centredCoord_moebius hdet (by simp) hx, mul_pow, conj_I]
  constructor
  · have h := key (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num)
      (by simp [realMoebius, div_I]) 1
    simp only [pow_one, ofReal_one, ofReal_zero, one_mul, add_zero, neg_div,
      div_self I_ne_zero, neg_mul, one_mul] at h
    exact self_eq_neg.1 h
  · have h := key (a := 1) (b := -1) (c := 1) (d := 1) (by norm_num) (by
      simp only [realMoebius, ofReal_one, ofReal_neg, one_mul]
      rw [div_eq_iff (fun h => by simpa using congrArg Complex.re h)]
      linear_combination -I_mul_I) 2
    rw [show ((((1 : ℝ) : ℂ) * (-I) + ((1 : ℝ) : ℂ)) / (((1 : ℝ) : ℂ) * I + ((1 : ℝ) : ℂ))) ^ 2
        = -1 by
      simp only [ofReal_one, one_mul]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 fun h => by simpa using congrArg Complex.re h)]
      linear_combination 2 * I_mul_I, neg_mul, one_mul] at h
    exact self_eq_neg.1 h

end BarycentricExtension
