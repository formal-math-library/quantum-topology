/-
The coordinates of the middle corner as biholomorphisms of the open strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.EndBounds
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.SectionEmbedding
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotation

/-!
# The middle corner as a change of variable of the whole strip

The changes `cornerCoordinate` and `cornerPoint` are inverse biholomorphisms of the open strip.
So are their composites with the coordinate at the puncture; early in that coordinate these are
continuous up to the edges, keep them, and have derivatives bounded below and above.

## Main definitions

* `FarFloer.Signs.cornerRead`, `FarFloer.Signs.cornerWrite`: the changes on the complex strip.
* `FarFloer.Signs.endRead`, `FarFloer.Signs.endWrite`: the composites with the puncture.

## Main results

* `FarFloer.Signs.cornerWrite_spec`, `FarFloer.Signs.cornerRead_spec`: the biholomorphisms.
* `FarFloer.Signs.endWrite_height`: the two heights differ by at most one.
* `FarFloer.Signs.continuousOn_endWrite`, `FarFloer.Signs.continuousOn_endRead`: the edges.
-/

open Set Filter Complex
open HeegaardFloer (strip)
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence (triangleStrip halfPlanePoint cornerPoint cornerCoordinate
  cornerDerivative)
open scoped Real Topology ContDiff

noncomputable section

namespace FarFloer.Signs

/-- The coordinates of the middle corner on the complex strip. -/
def cornerRead (z : ℂ) : ℂ :=
  equivRealProdCLM.symm (cornerCoordinate (equivRealProdCLM z))

/-- The point with given coordinates at the middle corner on the complex strip. -/
def cornerWrite (z : ℂ) : ℂ :=
  equivRealProdCLM.symm (cornerPoint (equivRealProdCLM z))

/-- The coordinates of the middle corner in the coordinate at the puncture. -/
def endRead (w : ℂ) : ℂ :=
  cornerRead (cornerInv 0 w)

/-- The coordinate at the puncture in the coordinates of the middle corner. -/
def endWrite (z : ℂ) : ℂ :=
  cornerMap 0 (cornerWrite z)

/-- The maps of the plane are the changes of coordinates. -/
theorem holoMap_cornerRead : holoMap cornerRead = cornerCoordinate :=
  funext fun p => by simp [holoMap, cornerRead]

/-- The maps of the plane are the changes of coordinates, backwards. -/
theorem holoMap_cornerWrite : holoMap cornerWrite = cornerPoint :=
  funext fun q => by simp [holoMap, cornerWrite]

/-- Interior points of the strip. -/
theorem mem_interior_iff_fst {p : ℝ × ℝ} : p ∈ interior strip ↔ p.1 ∈ Ioo (0 : ℝ) 1 := by
  simp [mem_interior_strip_iff, complexStrip, equivRealProdCLM_symm_apply]

/-- The half plane point of an interior point is not real. -/
theorem halfPlanePoint_im_pos {p : ℝ × ℝ} (hp : p ∈ interior strip) :
    0 < (halfPlanePoint p).im :=
  cornerExp_zero p ▸ im_cornerExp_pos (c := 0) (mem_interior_strip_iff.1 hp)

/-- A point of the upper half plane is the half plane point of its logarithm. -/
theorem log_point {Z : ℂ} (hZ : 0 < Z.im) :
    equivRealProd (log Z / (I * π)) ∈ interior strip ∧
      halfPlanePoint (equivRealProd (log Z / (I * π))) = Z := by
  refine ⟨mem_interior_iff_fst.2 ?_, ?_⟩
  · rw [fst_equivRealProd_log]
    refine ⟨div_pos ?_ Real.pi_pos, (div_lt_one Real.pi_pos).2 ?_⟩
    · exact lt_of_le_of_ne (arg_nonneg_iff.2 hZ.le) fun h =>
        hZ.ne' (arg_eq_zero_iff.1 h.symm).2
    · exact lt_of_le_of_ne (arg_le_pi _) fun h => hZ.ne' (arg_eq_pi_iff.1 h).2
  · rw [ContactIndependence.halfPlanePoint_equivRealProd,
      mul_div_cancel₀ _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)),
      exp_log fun h => hZ.ne' (by rw [h, zero_im])]

/-- The quotient of the change backwards lies in the upper half plane. -/
theorem im_pointQuotient_pos {w : ℂ} (hw : 0 < w.im) : 0 < ((w - 1) / (w + 1)).im := by
  have h1 : w + 1 ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  rw [div_im, ← sub_div]
  refine div_pos ?_ (normSq_pos.2 h1)
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero, add_zero]
  nlinarith

/-- The quotient of the change lies in the upper half plane. -/
theorem im_coordinateQuotient_pos {w : ℂ} (hw : 0 < w.im) : 0 < ((1 + w) / (1 - w)).im := by
  have h1 : 1 - w ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  rw [div_im, ← sub_div]
  refine div_pos ?_ (normSq_pos.2 h1)
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, zero_sub, zero_add]
  nlinarith

/-- Interior points go to interior points. -/
theorem cornerPoint_interior {q : ℝ × ℝ} (hq : q ∈ interior strip) :
    cornerPoint q ∈ interior strip ∧
      halfPlanePoint (cornerPoint q) = (halfPlanePoint q - 1) / (halfPlanePoint q + 1) :=
  log_point (im_pointQuotient_pos (halfPlanePoint_im_pos hq))

/-- Interior points go to interior points backwards. -/
theorem cornerCoordinate_interior {p : ℝ × ℝ} (hp : p ∈ interior strip) :
    cornerCoordinate p ∈ interior strip ∧
      halfPlanePoint (cornerCoordinate p) = (1 + halfPlanePoint p) / (1 - halfPlanePoint p) :=
  log_point (im_coordinateQuotient_pos (halfPlanePoint_im_pos hp))

/-- Interior points with equal half plane points are equal. -/
theorem eq_of_halfPlanePoint_interior {p q : ℝ × ℝ} (hp : p ∈ interior strip)
    (hq : q ∈ interior strip) (h : halfPlanePoint p = halfPlanePoint q) : p = q := by
  have h₁ := mem_interior_iff_fst.1 hp
  have h₂ := mem_interior_iff_fst.1 hq
  exact eq_of_halfPlanePoint_eq h
    (abs_lt.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩)

/-- A half plane point of the open strip is neither one nor minus one. -/
theorem halfPlanePoint_interior_ne {p : ℝ × ℝ} (hp : p ∈ interior strip) :
    halfPlanePoint p + 1 ≠ 0 ∧ halfPlanePoint p - 1 ≠ 0 ∧ 1 - halfPlanePoint p ≠ 0 := by
  have h := halfPlanePoint_im_pos hp
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    · have := congrArg im e
      simp at this
      linarith

/-- On the open strip the changes are inverse. -/
theorem cornerCoordinate_cornerPoint_interior {q : ℝ × ℝ} (hq : q ∈ interior strip) :
    cornerCoordinate (cornerPoint q) = q := by
  obtain ⟨hp, e⟩ := cornerPoint_interior hq
  obtain ⟨hr, e'⟩ := cornerCoordinate_interior hp
  refine eq_of_halfPlanePoint_interior hr hq (e'.trans ?_)
  obtain ⟨h1, -, -⟩ := halfPlanePoint_interior_ne hq
  rw [e]
  field_simp
  ring

/-- On the open strip the changes are inverse, backwards. -/
theorem cornerPoint_cornerCoordinate_interior {p : ℝ × ℝ} (hp : p ∈ interior strip) :
    cornerPoint (cornerCoordinate p) = p := by
  obtain ⟨hq, e⟩ := cornerCoordinate_interior hp
  obtain ⟨hr, e'⟩ := cornerPoint_interior hq
  refine eq_of_halfPlanePoint_interior hr hp (e'.trans ?_)
  obtain ⟨-, -, h1⟩ := halfPlanePoint_interior_ne hp
  rw [e, div_sub_one h1, div_add_one h1, div_div_div_cancel_right₀ h1]
  ring

/-- A point of the complex strip as an interior point. -/
theorem equivRealProd_mem_interior {z : ℂ} (hz : z ∈ complexStrip) :
    equivRealProdCLM z ∈ interior strip := by
  rwa [mem_interior_strip_iff, ContinuousLinearEquiv.symm_apply_apply]

/-- On the open strip the derivative does not vanish. -/
theorem cornerDerivative_interior_ne_zero {q : ℝ × ℝ} (hq : q ∈ interior strip) :
    cornerDerivative q ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := halfPlanePoint_interior_ne hq
  refine div_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) ?_
  rw [show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
  exact mul_ne_zero h2 h1

/-- **The change backwards is a biholomorphism** of the open strip. -/
theorem cornerWrite_spec :
    MapsTo cornerWrite complexStrip complexStrip ∧
      LeftInvOn cornerRead cornerWrite complexStrip ∧
      ∀ z ∈ complexStrip,
        HasDerivAt cornerWrite (cornerDerivative (equivRealProdCLM z)) z := by
  refine ⟨fun z hz => mem_interior_strip_iff.1 (cornerPoint_interior
      (equivRealProd_mem_interior hz)).1, fun z hz => ?_, fun z hz => ?_⟩
  · simp only [cornerRead, cornerWrite, ContinuousLinearEquiv.apply_symm_apply]
    rw [cornerCoordinate_cornerPoint_interior (equivRealProd_mem_interior hz),
      ContinuousLinearEquiv.symm_apply_apply]
  have hq := equivRealProd_mem_interior hz
  obtain ⟨hp, hm, -⟩ := halfPlanePoint_interior_ne hq
  have ez : ∀ w, halfPlanePoint (equivRealProd w) = exp (I * π * w) :=
    ContactIndependence.halfPlanePoint_equivRealProd
  have hw : HasDerivAt (fun w => exp (I * π * w)) (exp (I * π * z) * (I * π)) z := by
    simpa using ((hasDerivAt_id z).const_mul (I * (π : ℂ))).cexp
  have e : cornerWrite = fun w =>
      log ((exp (I * π * w) - 1) / (exp (I * π * w) + 1)) / (I * π) := funext fun w => by
    simp only [cornerWrite, cornerPoint, equivRealProdCLM_apply, ← ez]
    exact equivRealProdCLM.symm_apply_apply _
  rw [e]
  change halfPlanePoint (equivRealProd z) + 1 ≠ 0 at hp
  change halfPlanePoint (equivRealProd z) - 1 ≠ 0 at hm
  have him : 0 < (halfPlanePoint (equivRealProd z)).im := halfPlanePoint_im_pos hq
  show HasDerivAt _ (cornerDerivative (equivRealProd z)) z
  rw [cornerDerivative, ez]
  rw [ez] at hp hm him
  refine ((((hw.sub_const 1).div (hw.add_const 1) hp).clog
    (Or.inr (im_pointQuotient_pos him).ne')).div_const (I * π)).congr_deriv ?_
  have hip : I * (π : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hsq : exp (I * π * z) ^ 2 - 1 ≠ 0 := by
    rw [show exp (I * π * z) ^ 2 - 1 = (exp (I * π * z) - 1) * (exp (I * π * z) + 1) by ring]
    exact mul_ne_zero hm hp
  rw [Pi.div_apply]
  field_simp
  ring

/-- **The change is a biholomorphism** of the open strip. -/
theorem cornerRead_spec :
    MapsTo cornerRead complexStrip complexStrip ∧
      LeftInvOn cornerWrite cornerRead complexStrip ∧
      ∀ z ∈ complexStrip,
        HasDerivAt cornerRead (cornerDerivative (cornerCoordinate (equivRealProdCLM z)))⁻¹ z := by
  have hinv : LeftInvOn cornerWrite cornerRead complexStrip := fun z hz => by
    simp only [cornerRead, cornerWrite, ContinuousLinearEquiv.apply_symm_apply]
    rw [cornerPoint_cornerCoordinate_interior (equivRealProd_mem_interior hz),
      ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨fun z hz => mem_interior_strip_iff.1 (cornerCoordinate_interior
      (equivRealProd_mem_interior hz)).1, hinv, fun z hz => ?_⟩
  have hp := equivRealProd_mem_interior hz
  obtain ⟨hq, -⟩ := cornerCoordinate_interior hp
  have hc : ContinuousAt cornerRead z := by
    have hw : ContinuousAt (fun w => exp (I * π * w)) z := by fun_prop
    have hne : (1 : ℂ) - exp (I * π * z) ≠ 0 := by
      rw [← ContactIndependence.halfPlanePoint_equivRealProd]
      exact (halfPlanePoint_interior_ne hp).2.2
    have him : 0 < (exp (I * π * z)).im := by
      rw [← ContactIndependence.halfPlanePoint_equivRealProd]
      exact halfPlanePoint_im_pos hp
    have e : cornerRead = fun w =>
        log ((1 + exp (I * π * w)) / (1 - exp (I * π * w))) / (I * π) := funext fun w => by
      simp only [cornerRead, cornerCoordinate, equivRealProdCLM_apply,
        ← ContactIndependence.halfPlanePoint_equivRealProd]
      exact equivRealProdCLM.symm_apply_apply _
    rw [e]
    exact (ContinuousAt.clog ((continuousAt_const.add hw).div (continuousAt_const.sub hw) hne)
      (Or.inr (im_coordinateQuotient_pos him).ne')).div_const _
  refine HasDerivAt.of_local_left_inverse (f := cornerWrite) hc ?_
    (cornerDerivative_interior_ne_zero hq) ?_
  · have h := cornerWrite_spec.2.2 (cornerRead z) (mem_interior_strip_iff.1 hq)
    rwa [show equivRealProdCLM (cornerRead z) = cornerCoordinate (equivRealProdCLM z) from
      ContinuousLinearEquiv.apply_symm_apply _ _] at h
  · filter_upwards [isOpen_complexStrip.mem_nhds hz] with w hw using hinv hw

/-- **The composites are inverse biholomorphisms.** -/
theorem endWrite_spec :
    MapsTo endWrite complexStrip complexStrip ∧ MapsTo endRead complexStrip complexStrip ∧
      LeftInvOn endRead endWrite complexStrip ∧ LeftInvOn endWrite endRead complexStrip ∧
      DifferentiableOn ℂ endWrite complexStrip ∧ DifferentiableOn ℂ endRead complexStrip := by
  obtain ⟨hw, hwr, hwd⟩ := cornerWrite_spec
  obtain ⟨hr, hrw, hrd⟩ := cornerRead_spec
  refine ⟨fun z hz => mapsTo_cornerMap (hw hz), fun z hz => hr (mapsTo_cornerInv hz),
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [endRead, endWrite, cornerInv_cornerMap (hw hz), hwr hz]
  · rw [endRead, endWrite, hrw (mapsTo_cornerInv hz), cornerMap_cornerInv hz]
  · exact ((hasDerivAt_cornerMap (hw hz)).differentiableAt.comp z
      (hwd z hz).differentiableAt).differentiableWithinAt
  · exact ((hrd _ (mapsTo_cornerInv hz)).differentiableAt.comp z
      (hasDerivAt_cornerInv hz).differentiableAt).differentiableWithinAt

/-- The derivative of the composite backwards is the quotient of the two derivatives. -/
theorem hasDerivAt_endWrite {z : ℂ} (hz : z ∈ complexStrip)
    (ht : (equivRealProdCLM z).2 < 0) :
    HasDerivAt endWrite (cornerRatio (equivRealProdCLM z)) z := by
  refine ((hasDerivAt_cornerMap (cornerWrite_spec.1 hz)).comp z
    (cornerWrite_spec.2.2 z hz)).congr_deriv ?_
  rw [cornerDerivative_eq ht, show cornerWrite z =
    equivRealProdCLM.symm (cornerPoint (equivRealProdCLM z)) from rfl, mul_comm (cornerRatio _),
    ← mul_assoc, mul_inv_cancel₀, one_mul]
  have hp := equivRealProd_mem_interior hz
  rw [cornerDeriv, cornerExp_zero]
  exact div_ne_zero (exp_ne_zero _) (halfPlanePoint_interior_ne (cornerPoint_interior hp).1).2.2

/-- The derivative of the composite is the inverse quotient. -/
theorem hasDerivAt_endRead {w : ℂ} (hw : w ∈ complexStrip)
    (ht : (equivRealProdCLM (endRead w)).2 < 0) :
    HasDerivAt endRead (cornerRatio (equivRealProdCLM (endRead w)))⁻¹ w := by
  obtain ⟨-, hr, -, hinv, -, hd⟩ := endWrite_spec
  refine HasDerivAt.of_local_left_inverse
    ((hd w hw).differentiableAt (isOpen_complexStrip.mem_nhds hw)).continuousAt
    (hasDerivAt_endWrite (hr hw) ht) ?_ ?_
  · rw [cornerRatio]
    exact div_ne_zero (exp_ne_zero _) (ContactIndependence.add_one_ne_zero ht)
  · filter_upwards [isOpen_complexStrip.mem_nhds hw] with v hv using hinv hv

/-- The half plane point of the coordinate at the puncture. -/
theorem halfPlanePoint_endWrite {q : ℝ × ℝ} (hq : q ∈ interior strip) :
    halfPlanePoint (holoMap endWrite q) = (halfPlanePoint q + 1) / 2 := by
  obtain ⟨hp, e⟩ := cornerPoint_interior hq
  have hz := mem_interior_strip_iff.1 hp
  obtain ⟨h1, -, -⟩ := halfPlanePoint_interior_ne hq
  rw [← cornerExp_zero, holoMap, ContinuousLinearEquiv.symm_apply_apply,
    show endWrite (equivRealProdCLM.symm q) = cornerMap 0 (equivRealProdCLM.symm (cornerPoint q))
      by simp [endWrite, cornerWrite],
    cornerExp_cornerMap hz, cornerExp_zero, e]
  field_simp
  ring

/-- The exponential of `π` is at least four. -/
theorem four_le_exp_pi : (4 : ℝ) ≤ Real.exp π := by
  linarith [Real.add_one_le_exp π, Real.pi_gt_three]

/-- **The two heights differ by at most one**: read from the coordinates of the middle corner. -/
theorem endWrite_height {q : ℝ × ℝ} (hq : q ∈ interior strip) (ht : q.2 ≤ -1) :
    q.2 ≤ (holoMap endWrite q).2 ∧ (holoMap endWrite q).2 ≤ q.2 + 1 := by
  set w := halfPlanePoint q
  have hn : ‖halfPlanePoint (holoMap endWrite q)‖ = ‖w + 1‖ / 2 := by
    rw [halfPlanePoint_endWrite hq, norm_div, Complex.norm_ofNat]
  rw [ContactIndependence.norm_halfPlanePoint] at hn
  have hw : ‖w‖ = Real.exp (-(π * q.2)) := ContactIndependence.norm_halfPlanePoint q
  have h4 : 4 ≤ ‖w‖ := by
    rw [hw]
    exact four_le_exp_pi.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
  have hup : ‖w + 1‖ ≤ ‖w‖ + 1 := (norm_add_le _ _).trans_eq (by rw [norm_one])
  have hlo : ‖w‖ - 1 ≤ ‖w + 1‖ := by
    have := norm_add_le (w + 1) (-1)
    rw [add_neg_cancel_right, norm_neg, norm_one] at this
    linarith
  constructor
  · have h : Real.exp (-(π * (holoMap endWrite q).2)) ≤ Real.exp (-(π * q.2)) := by
      rw [hn, ← hw]
      linarith
    have := Real.exp_le_exp.1 h
    nlinarith [Real.pi_pos]
  · have h : Real.exp (-(π * (q.2 + 1))) ≤ Real.exp (-(π * (holoMap endWrite q).2)) := by
      rw [hn, show -(π * (q.2 + 1)) = -(π * q.2) - π by ring, Real.exp_sub, ← hw,
        div_le_iff₀ (Real.exp_pos _)]
      nlinarith [four_le_exp_pi]
    have := Real.exp_le_exp.1 h
    nlinarith [Real.pi_pos]

/-- Early in the coordinate at the puncture the corner is earlier. -/
theorem endRead_height {y : ℝ × ℝ} (hy : y ∈ interior strip) (ht : y.2 ≤ -1) :
    holoMap endRead y ∈ interior strip ∧ (holoMap endRead y).2 ≤ y.2 ∧
      holoMap endWrite (holoMap endRead y) = y := by
  obtain ⟨-, hr, -, hinv, -, -⟩ := endWrite_spec
  have hz := mem_interior_strip_iff.1 hy
  have hq : holoMap endRead y ∈ interior strip := by
    rw [holoMap]
    exact equivRealProd_mem_interior (hr hz)
  have hback : holoMap endWrite (holoMap endRead y) = y := by
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, hinv hz,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨hq, ?_, hback⟩
  have e := halfPlanePoint_endWrite hq
  rw [hback] at e
  set w := halfPlanePoint (holoMap endRead y)
  have hw : ‖w‖ = Real.exp (-(π * (holoMap endRead y).2)) :=
    ContactIndependence.norm_halfPlanePoint _
  have h2 : Real.exp (-(π * y.2)) = ‖w + 1‖ / 2 := by
    rw [← ContactIndependence.norm_halfPlanePoint, e, norm_div, Complex.norm_ofNat]
  have h4 : 4 ≤ Real.exp (-(π * y.2)) :=
    four_le_exp_pi.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
  have hup : ‖w + 1‖ ≤ ‖w‖ + 1 := (norm_add_le _ _).trans_eq (by rw [norm_one])
  have h : Real.exp (-(π * y.2)) ≤ Real.exp (-(π * (holoMap endRead y).2)) := by linarith
  have := Real.exp_le_exp.1 h
  nlinarith [Real.pi_pos]

/-- A logarithm of a real number lies on an edge. -/
theorem fst_log_real {Z : ℂ} (hZ : Z.im = 0) :
    (equivRealProd (log Z / (I * π))).1 = 0 ∨ (equivRealProd (log Z / (I * π))).1 = 1 := by
  rw [fst_equivRealProd_log]
  rcases le_or_gt 0 Z.re with h | h
  · exact Or.inl (by rw [arg_eq_zero_iff.2 ⟨h, hZ⟩, zero_div])
  · exact Or.inr (by rw [arg_eq_pi_iff.2 ⟨h, hZ⟩, div_self Real.pi_ne_zero])

/-- The half plane point of a point of an edge is real. -/
theorem halfPlanePoint_im_edge {p : ℝ × ℝ} (hp : p.1 = 0 ∨ p.1 = 1) :
    (halfPlanePoint p).im = 0 := by
  rw [halfPlanePoint, exp_im]
  rcases hp with h | h <;> simp [h]

/-- The changes keep the edges. -/
theorem cornerChange_edge {p : ℝ × ℝ} (hp : p.1 = 0 ∨ p.1 = 1) :
    ((cornerPoint p).1 = 0 ∨ (cornerPoint p).1 = 1) ∧
      ((cornerCoordinate p).1 = 0 ∨ (cornerCoordinate p).1 = 1) := by
  have h := halfPlanePoint_im_edge hp
  constructor <;> refine fst_log_real ?_ <;> simp [div_im, h]

/-- **Early at the middle corner the composite is continuous** up to the edges and keeps them. -/
theorem continuousOn_endWrite :
    ContinuousOn (holoMap endWrite) ({q : ℝ × ℝ | q.2 < 0} ∩ strip) ∧
      MapsTo (holoMap endWrite) ({q : ℝ × ℝ | q.2 < 0} ∩ strip) strip ∧
      ∀ q ∈ {q : ℝ × ℝ | q.2 < 0} ∩ strip, q.1 = 0 ∨ q.1 = 1 →
        (holoMap endWrite q).1 = 0 ∨ (holoMap endWrite q).1 = 1 := by
  have e : ∀ q, holoMap endWrite q =
      equivRealProdCLM (cornerMap 0 (equivRealProdCLM.symm (cornerPoint q))) := fun q => by
    simp [holoMap, endWrite, cornerWrite]
  have hm : ∀ q ∈ {q : ℝ × ℝ | q.2 < 0} ∩ strip,
      (equivRealProdCLM.symm (cornerPoint q)).re ∈ Icc (0 : ℝ) 1 ∧
        cornerSize 0 (equivRealProdCLM.symm (cornerPoint q)) ≠ 0 := fun q hq => by
    have hp := (cornerPoint_mem hq.2 hq.1).1
    have hre : (equivRealProdCLM.symm (cornerPoint q)).re ∈ Icc (0 : ℝ) 1 := by
      simpa [equivRealProdCLM_symm_apply] using hp.1.1
    refine ⟨hre, fun h => hp.2 ?_⟩
    rw [cornerSize_eq_zero_iff hre] at h
    exact equivRealProdCLM.symm.injective (by simpa using h)
  refine ⟨?_, fun q hq => ?_, fun q hq he => ?_⟩
  · rw [funext e]
    exact equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerMap.comp
      (equivRealProdCLM.symm.continuous.comp_continuousOn
        (contDiffOn_cornerPoint.continuousOn.mono fun q hq => hq.1)) hm)
  · rw [e]
    exact ⟨by simpa [equivRealProdCLM_apply] using re_cornerMap_mem (hm q hq).1, mem_univ _⟩
  · rw [e]
    simpa [equivRealProdCLM_apply] using re_cornerMap_eq_zero_or_one (c := (0 : ℝ))
      (z := equivRealProdCLM.symm (cornerPoint q))
      (by simpa [equivRealProdCLM_symm_apply] using (cornerChange_edge he).1)

/-- **Early at the puncture the composite is continuous** up to the edges and keeps them. -/
theorem continuousOn_endRead :
    ContinuousOn (holoMap endRead) ({y : ℝ × ℝ | y.2 < 0} ∩ strip) ∧
      MapsTo (holoMap endRead) ({y : ℝ × ℝ | y.2 < 0} ∩ strip) strip ∧
      ∀ y ∈ {y : ℝ × ℝ | y.2 < 0} ∩ strip, y.1 = 0 ∨ y.1 = 1 →
        (holoMap endRead y).1 = 0 ∨ (holoMap endRead y).1 = 1 := by
  have e : ∀ y ∈ {y : ℝ × ℝ | y.2 < 0} ∩ strip,
      holoMap endRead y = holoMap sideCoordinate y := fun y hy => by
    obtain ⟨hs, hl, hc, -⟩ := sideCoordinate_spec hy.2 hy.1
    rw [show holoMap endRead y = cornerCoordinate (holoMap (cornerInv 0) y) by
      simp [holoMap, endRead, cornerRead], ← hc,
      ContactIndependence.cornerCoordinate_cornerPoint (hl.trans_lt hy.1) hs.1]
  refine ⟨ContinuousOn.congr (fun y hy => ?_) e, fun y hy => ?_, fun y hy he => ?_⟩
  · obtain ⟨-, -, -, c, -, hd⟩ := sideCoordinate_spec hy.2 hy.1
    exact hd.continuousAt.continuousWithinAt
  · rw [e y hy]
    exact (sideCoordinate_spec hy.2 hy.1).1
  · rw [show holoMap endRead y = cornerCoordinate (holoMap (cornerInv 0) y) by
      simp [holoMap, endRead, cornerRead]]
    refine (cornerChange_edge ?_).2
    have hre : (equivRealProdCLM.symm y).re ∈ Icc (0 : ℝ) 1 := by
      simpa [equivRealProdCLM_symm_apply] using hy.2.1
    simpa [holoMap, equivRealProdCLM_apply] using (re_cornerInv (c := (0 : ℝ)) hre).2
      (by simpa [equivRealProdCLM_symm_apply] using he)

end FarFloer.Signs
