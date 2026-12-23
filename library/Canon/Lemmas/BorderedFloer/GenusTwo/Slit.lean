/-
Smooth circles on a curve of genus two over segments between branch points.
-/
import Canon.Lemmas.BorderedFloer.GenusTwo.Coordinate
import Canon.Lemmas.RiemannSurface.InjectiveMap

/-!
# Circles over segments

Over a segment between two branch points that avoids the others lies a smoothly embedded circle.
It is parametrised by the unit circle, whose first coordinate runs through the segment, and the
parametrisation extends to an injective holomorphic map of a neighbourhood.

## Main definitions

* `BorderedFloer.GenusTwo.IsSlit`: segments with a square root of the rest of the polynomial.
* `BorderedFloer.GenusTwo.loop`: the circle.

## Main results

* `BorderedFloer.GenusTwo.IsSlit.isSmoothEmbedding`: it is smoothly embedded.
* `BorderedFloer.GenusTwo.IsSlit.range_loop`: it is the part of the surface over the segment.
* `BorderedFloer.GenusTwo.IsSlit.transverse`: circles over segments that are not parallel cross
  transversely.
-/

open Set Filter FloerAnalysis.Diag.Hyperelliptic Complex HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer.GenusTwo

/-- The first coordinate on the unit circle, extended to the punctured plane. -/
def cosOf (z : ℂ) : ℂ := (z + z⁻¹) / 2

/-- The second coordinate on the unit circle, extended to the punctured plane. -/
def sinOf (z : ℂ) : ℂ := (z - z⁻¹) / (2 * I)

theorem cosOf_add_sinOf (z : ℂ) : cosOf z + I * sinOf z = z := by
  have : I * ((z - z⁻¹) / (2 * I)) = (z - z⁻¹) / 2 := by field_simp
  rw [cosOf, sinOf, this]
  ring

theorem cosOf_sq_add_sinOf_sq {z : ℂ} (hz : z ≠ 0) : cosOf z ^ 2 + sinOf z ^ 2 = 1 := by
  rw [cosOf, sinOf, div_pow, div_pow, mul_pow, I_sq]
  field_simp
  ring

theorem cosOf_coe (s : Circle) : cosOf s = ((s : ℂ).re : ℂ) ∧ sinOf s = ((s : ℂ).im : ℂ) := by
  have h : (s : ℂ)⁻¹ = (starRingEnd ℂ) s := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  rw [cosOf, sinOf, h, ← re_eq_add_conj, ← im_eq_sub_conj]
  exact ⟨rfl, rfl⟩

/-- The segment `{m + h x : |x| ≤ 1}` joins two branch points, and `ρ` is a square root of the
rest of the polynomial near it. -/
structure IsSlit (m h : ℂ) (ρ : ℂ → ℂ) : Prop where
  ne_zero : h ≠ 0
  eventually : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ v in 𝓝 (m + h * x), DifferentiableAt ℂ ρ v ∧ ρ v ≠ 0
  sq : ∀ C : ℂ, (1 - C ^ 2) * ρ (m + h * C) ^ 2 = poly (m + h * C)

/-- The circle over a segment, with a holomorphic extension. -/
def loop (m h : ℂ) (ρ : ℂ → ℂ) (z : ℂ) : Surf :=
  pt (m + h * cosOf z) (sinOf z * ρ (m + h * cosOf z))

/-- The neighbourhood of the unit circle. -/
def collar (m h : ℂ) (ρ : ℂ → ℂ) : Set ℂ :=
  {z | z ≠ 0 ∧ ∀ᶠ v in 𝓝 (m + h * cosOf z), DifferentiableAt ℂ ρ v ∧ ρ v ≠ 0}

theorem isOpen_collar (m h : ℂ) (ρ : ℂ → ℂ) : IsOpen (collar m h ρ) := by
  have hc : ContinuousOn (fun z => m + h * cosOf z) {0}ᶜ := by
    unfold cosOf
    exact continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_id.add (continuousOn_inv₀)).div_const _))
  exact hc.isOpen_inter_preimage isOpen_compl_singleton isOpen_setOfPred_eventually_nhds

namespace IsSlit

variable {m h : ℂ} {ρ : ℂ → ℂ} (H : IsSlit m h ρ)

include H

theorem mem_collar (s : Circle) : (s : ℂ) ∈ collar m h ρ := by
  refine ⟨Circle.coe_ne_zero s, ?_⟩
  rw [(cosOf_coe s).1]
  exact H.eventually _ (abs_le.1 ((abs_re_le_norm _).trans_eq (Circle.norm_coe s)))

theorem sq_loop {z : ℂ} (hz : z ≠ 0) :
    (sinOf z * ρ (m + h * cosOf z)) ^ 2 = poly (m + h * cosOf z) := by
  rw [← H.sq, mul_pow, ← cosOf_sq_add_sinOf_sq hz]
  ring

theorem mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (loop m h ρ) (collar m h ρ) := by
  have hv : DifferentiableOn ℂ (fun z => m + h * cosOf z) (collar m h ρ) := fun z hz => by
    unfold cosOf
    exact ((((differentiableAt_id.add (differentiableAt_inv hz.1)).div_const _).const_mul
      _).const_add _).differentiableWithinAt
  have hs : DifferentiableOn ℂ sinOf (collar m h ρ) := fun z hz => by
    unfold sinOf
    exact ((differentiableAt_id.sub (differentiableAt_inv hz.1)).div_const _).differentiableWithinAt
  refine mdifferentiableOn_pt (isOpen_collar m h ρ) hv (hs.mul fun z hz => ?_) fun z hz =>
    H.sq_loop hz.1
  exact hz.2.self_of_nhds.1.comp_differentiableWithinAt z (hv z hz)

theorem injOn : InjOn (loop m h ρ) (collar m h ρ) := by
  intro z hz w hw e
  obtain ⟨e1, e2⟩ := (pt_eq_pt_iff (H.sq_loop hz.1) (H.sq_loop hw.1)).1 e
  have hc : cosOf z = cosOf w := mul_left_cancel₀ H.ne_zero (add_left_cancel e1)
  rw [hc] at e2
  have hs : sinOf z = sinOf w := mul_right_cancel₀ hw.2.self_of_nhds.2 e2
  rw [← cosOf_add_sinOf z, hc, hs, cosOf_add_sinOf]

/-- **The circle over a segment** is smoothly embedded. -/
theorem isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => loop m h ρ z) ∧
      ∀ s : Circle, velocity (fun z : Circle => loop m h ρ z) s ≠ 0 :=
  RiemannSurfaceInjective.isSmoothEmbedding (isOpen_collar m h ρ) H.mdifferentiableOn H.injOn
    H.mem_collar

/-- The points of the circle have coordinates. -/
theorem exists_pt {r : Surf} (hr : r ∈ range fun z : Circle => loop m h ρ z) :
    ∃ v Y, Y ^ 2 = poly v ∧ pt v Y = r := by
  obtain ⟨s, rfl⟩ := hr
  exact ⟨_, _, H.sq_loop (Circle.coe_ne_zero s), rfl⟩

/-- The circle is the part of the surface over the segment. -/
theorem mem_range_iff {v Y : ℂ} (hY : Y ^ 2 = poly v) :
    pt v Y ∈ range (fun z : Circle => loop m h ρ z) ↔ ∃ x ∈ Icc (-1 : ℝ) 1, v = m + h * x := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(s : ℂ).re, abs_le.1 ((abs_re_le_norm _).trans_eq (Circle.norm_coe s)), ?_⟩
    rw [← (cosOf_coe s).1]
    exact ((pt_eq_pt_iff (H.sq_loop (Circle.coe_ne_zero s)) hY).1 hs).1.symm
  · rintro ⟨x, hx, rfl⟩
    have hρ := (H.eventually x hx).self_of_nhds.2
    have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hr : ((√(1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt hx2]
      push_cast
      rfl
    have hY' : Y ^ 2 = ((√(1 - x ^ 2) : ℝ) * ρ (m + h * x)) ^ 2 := by
      rw [hY, ← H.sq, mul_pow, hr]
    obtain ⟨y, hy, e⟩ : ∃ y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ Y = y * ρ (m + h * x) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hY' with e | e
      · exact ⟨√(1 - x ^ 2), by rw [Real.sq_sqrt hx2]; ring, e⟩
      · exact ⟨-√(1 - x ^ 2), by rw [neg_sq, Real.sq_sqrt hx2]; ring, by rw [e]; push_cast; ring⟩
    let s : Circle := ⟨⟨x, y⟩, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk]
      show (⟨x, y⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_def, normSq_mk, Real.sqrt_eq_one]
      linarith⟩
    refine ⟨s, ?_⟩
    show pt _ _ = _
    obtain ⟨h1, h2⟩ := cosOf_coe s
    rw [h1, h2, e]

omit H in
/-- The derivatives of the two coordinates on the circle. -/
theorem _root_.BorderedFloer.GenusTwo.hasDerivAt_cosOf {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt cosOf (I * sinOf z / z) z ∧ HasDerivAt sinOf (-I * cosOf z / z) z := by
  constructor
  · refine (((hasDerivAt_id z).add (hasDerivAt_inv hz)).div_const 2).congr_deriv ?_
    rw [sinOf]
    field_simp
    ring
  · refine (((hasDerivAt_id z).sub (hasDerivAt_inv hz)).div_const (2 * I)).congr_deriv ?_
    rw [cosOf]
    field_simp
    linear_combination (z ^ 2 + 1) * I_sq

/-- At an end of the segment the square of `ρ` is given by the derivative of the polynomial. -/
theorem sq_end {C : ℂ} (hC : C ^ 2 = 1) (hd : DifferentiableAt ℂ ρ (m + h * C)) :
    -2 * C * ρ (m + h * C) ^ 2 = h * deriv poly (m + h * C) := by
  have hv : HasDerivAt (fun C => m + h * C) h C := by
    simpa using ((hasDerivAt_id C).const_mul h).const_add m
  have h1 := (((hasDerivAt_id C).pow 2).const_sub 1).mul ((hd.hasDerivAt.comp C hv).pow 2)
  have hp : DifferentiableAt ℂ poly (m + h * C) := by
    unfold poly
    fun_prop
  have h2 := hp.hasDerivAt.comp C hv
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall H.sq))
  simp only [id, hC, Function.comp_apply, Pi.pow_apply] at h3
  linear_combination h3

/-- **Transverse crossings** of circles over segments that are not parallel. -/
theorem transverse {m' h' : ℂ} {ρ' : ℂ → ℂ} (H' : IsSlit m' h' ρ')
    (hh : ((starRingEnd ℂ) h * h').im ≠ 0) {s t : Circle}
    (e : loop m h ρ s = loop m' h' ρ' t) (hq : 1 + (I + 1) * (m + h * cosOf s) ≠ 0) :
    ((starRingEnd ℂ) (velocity (fun z : Circle => loop m h ρ z) s) *
      velocity (fun z : Circle => loop m' h' ρ' z) t).im ≠ 0 := by
  obtain ⟨e1, e2⟩ := (pt_eq_pt_iff (H.sq_loop (Circle.coe_ne_zero s))
    (H'.sq_loop (Circle.coe_ne_zero t))).1 e
  set v := m + h * cosOf s
  have hρ := (H.mem_collar s).2.self_of_nhds
  have hρ' := (H'.mem_collar t).2.self_of_nhds
  rw [← e1] at e2 hρ'
  set q := 1 + (I + 1) * v
  -- the derivatives of the affine coordinates along the circles
  have key : ∀ {m h : ℂ} {ρ : ℂ → ℂ} (H : IsSlit m h ρ) (s : Circle), m + h * cosOf s = v →
      loop m h ρ s ∈ piece false ∧
      s * deriv (fun z => (coords false (loop m h ρ z)).1) s =
        -2 / q ^ 2 * (h * (I * (s : ℂ).im)) ∧
      ((s : ℂ).im = 0 → s * deriv (fun z => (coords false (loop m h ρ z)).2) s =
        -I * (s : ℂ).re * ρ v / q ^ 3) := by
    intro m h ρ H s hs
    have hs0 := Circle.coe_ne_zero s
    obtain ⟨hc, hsn⟩ := hasDerivAt_cosOf hs0
    have hv : HasDerivAt (fun z => m + h * cosOf z) (h * (I * sinOf s / s)) s :=
      (hc.const_mul h).const_add m
    have hqv : HasDerivAt (fun z => 1 + (I + 1) * (m + h * cosOf z))
        ((I + 1) * (h * (I * sinOf s / s))) s := (hv.const_mul _).const_add 1
    have hpv : HasDerivAt (fun z => 1 + (I - 1) * (m + h * cosOf z))
        ((I - 1) * (h * (I * sinOf s / s))) s := (hv.const_mul _).const_add 1
    have hq' : 1 + (I + 1) * (m + h * cosOf s) ≠ 0 := by rwa [hs]
    have hcoords : ∀ᶠ z in 𝓝 (s : ℂ), coords false (loop m h ρ z) =
        ((1 + (I - 1) * (m + h * cosOf z)) / (1 + (I + 1) * (m + h * cosOf z)),
          sinOf z * ρ (m + h * cosOf z) / (1 + (I + 1) * (m + h * cosOf z)) ^ 3) := by
      filter_upwards [hqv.continuousAt.eventually_ne hq', isOpen_ne.eventually_mem hs0]
        with z hz hz0
      exact (coords_point (isWeighted (H.sq_loop hz0))).2.2.1 hz
    have hqd : 1 + (I + 1) * v = q := rfl
    refine ⟨(coords_point (isWeighted (H.sq_loop hs0))).1.2 hq', ?_, fun him => ?_⟩
    · have h1 := (hpv.div hqv hq').congr_of_eventuallyEq
        (hcoords.mono fun z hz => congrArg Prod.fst hz)
      have hnum : (I - 1) * q - (1 + (I - 1) * v) * (I + 1) = -2 := by
        simp only [q]
        ring
      rw [h1.deriv, hs, (cosOf_coe s).2, hqd, ← hnum]
      field_simp
    · have hρs := (H.mem_collar s).2.self_of_nhds.1
      have h1 := ((hsn.mul (hρs.hasDerivAt.comp (s : ℂ) hv)).div (hqv.pow 3)
        (pow_ne_zero 3 hq')).congr_of_eventuallyEq (hcoords.mono fun z hz => congrArg Prod.snd hz)
      have him' : sinOf s = 0 := by rw [(cosOf_coe s).2, him, ofReal_zero]
      rw [h1.deriv]
      simp only [Function.comp_apply, him', mul_zero, zero_div, zero_mul, add_zero, sub_zero,
        Pi.mul_apply, Pi.pow_apply]
      rw [hs, hqd, (cosOf_coe s).1]
      field_simp
  obtain ⟨hp, k1, k2⟩ := key H s rfl
  obtain ⟨-, k1', k2'⟩ := key H' t e1.symm
  have hζ := (mdifferentiableOn_coords (g := 2) false).mdifferentiableAt
    ((isOpen_piece false).mem_nhds hp)
  rw [(cosOf_coe s).2, (cosOf_coe t).2] at e2
  have hfst := RiemannSurfaceInjective.im_velocity_ne_zero (isOpen_collar m h ρ)
    (isOpen_collar m' h' ρ') H.mdifferentiableOn H'.mdifferentiableOn (H.mem_collar s)
    (H'.mem_collar t) e (ζ := fun r => (coords false r).1)
    (differentiableAt_fst.mdifferentiableAt.comp _ hζ)
  have hsnd := RiemannSurfaceInjective.im_velocity_ne_zero (isOpen_collar m h ρ)
    (isOpen_collar m' h' ρ') H.mdifferentiableOn H'.mdifferentiableOn (H.mem_collar s)
    (H'.mem_collar t) e (ζ := fun r => (coords false r).2)
    (differentiableAt_snd.mdifferentiableAt.comp _ hζ)
  by_cases him : (s : ℂ).im = 0
  · -- at a branch point
    have him' : (t : ℂ).im = 0 := by
      rw [him, ofReal_zero, zero_mul] at e2
      exact ofReal_eq_zero.1 ((mul_eq_zero.1 e2.symm).resolve_right hρ'.2)
    have hre : ∀ u : Circle, (u : ℂ).im = 0 → cosOf u ^ 2 = 1 := fun u hu => by
      have := cosOf_sq_add_sinOf_sq (Circle.coe_ne_zero u)
      rwa [(cosOf_coe u).2, hu, ofReal_zero, zero_pow two_ne_zero, add_zero] at this
    have d1 : -2 * cosOf s * ρ v ^ 2 = h * deriv poly v := H.sq_end (hre s him) hρ.1
    have d2 := H'.sq_end (hre t him') (e1 ▸ hρ'.1)
    rw [← e1] at d2
    rw [(cosOf_coe s).1] at d1
    rw [(cosOf_coe t).1] at d2
    have hD : deriv poly v ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at d1
      have hc := hre s him
      rw [(cosOf_coe s).1] at hc
      refine mul_ne_zero (mul_ne_zero (by norm_num) fun h => ?_) (pow_ne_zero 2 hρ.2) d1
      rw [h] at hc
      norm_num at hc
    have ha : ((starRingEnd ℂ) (ρ v) * ρ' v).im ≠ 0 := fun h0 => by
      have e3 : ((4 * ((s : ℂ).re * (t : ℂ).re) : ℝ) : ℂ) * ((starRingEnd ℂ) (ρ v) * ρ' v) ^ 2 =
          ((normSq (deriv poly v) : ℝ) : ℂ) * ((starRingEnd ℂ) h * h') := by
        have d1' := congrArg (starRingEnd ℂ) d1
        simp only [map_mul, map_pow, conj_ofReal, map_neg, map_ofNat] at d1'
        push_cast
        rw [← mul_conj]
        linear_combination (-2 * (t : ℂ).re * ρ' v ^ 2) * d1' +
          ((starRingEnd ℂ) h * (starRingEnd ℂ) (deriv poly v)) * d2
      have e4 := congrArg im e3
      rw [im_ofReal_mul, im_ofReal_mul, pow_two, mul_im, h0] at e4
      simp only [mul_zero, zero_mul, add_zero] at e4
      exact mul_ne_zero (normSq_eq_zero.not.2 hD) hh e4.symm
    refine hsnd ?_
    rw [k2 him, k2' him']
    have hc : ∀ u : Circle, (u : ℂ).im = 0 → (u : ℂ).re ≠ 0 := fun u hu h => by
      have := hre u hu
      rw [(cosOf_coe u).1, h] at this
      norm_num at this
    have e3 : (starRingEnd ℂ) (-I * (s : ℂ).re * ρ v / q ^ 3) * (-I * (t : ℂ).re * ρ' v / q ^ 3) =
        ((normSq (1 / q ^ 3) * ((s : ℂ).re * (t : ℂ).re) : ℝ) : ℂ) *
          ((starRingEnd ℂ) (ρ v) * ρ' v) := by
      push_cast
      rw [← mul_conj, div_eq_mul_one_div _ (q ^ 3), div_eq_mul_one_div (-I * (t : ℂ).re * ρ' v)]
      simp only [map_mul, conj_I, conj_ofReal, map_neg, neg_neg]
      linear_combination (-(starRingEnd ℂ) (1 / q ^ 3) * (1 / q ^ 3) * (starRingEnd ℂ) (ρ v) *
        ρ' v * (s : ℂ).re * (t : ℂ).re) * I_sq
    rw [e3, im_ofReal_mul]
    exact mul_ne_zero (mul_ne_zero (normSq_eq_zero.not.2 (div_ne_zero one_ne_zero
      (pow_ne_zero 3 hq))) (mul_ne_zero (hc s him) (hc t him'))) ha
  · -- elsewhere
    have him' : (t : ℂ).im ≠ 0 := fun h0 => by
      rw [h0, ofReal_zero, zero_mul] at e2
      exact him (ofReal_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right hρ.2))
    refine hfst ?_
    rw [k1, k1']
    have e3 : (starRingEnd ℂ) (-2 / q ^ 2 * (h * (I * (s : ℂ).im))) *
        (-2 / q ^ 2 * (h' * (I * (t : ℂ).im))) =
        ((normSq (-2 / q ^ 2) * ((s : ℂ).im * (t : ℂ).im) : ℝ) : ℂ) * ((starRingEnd ℂ) h * h') := by
      push_cast
      rw [← mul_conj]
      simp only [map_mul, conj_I, conj_ofReal]
      linear_combination (-(starRingEnd ℂ) (-2 / q ^ 2) * (-2 / q ^ 2) * (starRingEnd ℂ) h * h' *
        (s : ℂ).im * (t : ℂ).im) * I_sq
    rw [e3, im_ofReal_mul]
    refine mul_ne_zero (mul_ne_zero (normSq_eq_zero.not.2 (div_ne_zero (by norm_num)
      (pow_ne_zero 2 hq))) (mul_ne_zero him him')) hh

end IsSlit

end BorderedFloer.GenusTwo

end
