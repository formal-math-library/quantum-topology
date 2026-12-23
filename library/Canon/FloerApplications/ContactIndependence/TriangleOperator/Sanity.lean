/-
Tests for the domain and operators of holomorphic triangles.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.CornerPoint
import Canon.Lemmas.FloerAnalysis.Orientation.Model.PlaneRep
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Tests for operators on the triangle

The third end lies at the vertex `-1`, read through the rotation by `i`: its time `-∞` is the
origin, its side `σ = 1` is the edge before the origin and `σ = 0` the edge after it, and its
coordinates have the stated derivative.  With the weight taken off the operator is there the
operator of the strip.  The weight has the order of the distance and tends to one; there are
unknowns other than zero, and a constant is no right-hand side.  In the plane the constant
triangle on a line lies over its class with the frame along the line, and not with that frame
turned by `i`.
-/

noncomputable section

namespace FarFloer.ContactIndependence.TriangleOperatorTest

open scoped Manifold ContDiff
open Set HeegaardFloer Complex

/-- The domain is that of the chart families along triangles. -/
theorem triangleStrip_eq : triangleStrip = FloerAnalysis.triangleStrip :=
  rfl

theorem im_halfPlanePoint_nonneg {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0:ℝ) 1) :
    0 ≤ (halfPlanePoint q).im := by
  rw [halfPlanePoint_re_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hq.1) (by nlinarith [Real.pi_pos, hq.2]))

/-- In the disk the third end is the vertex `-1`, read through the rotation. -/
theorem I_mul_stripPoint_cornerPoint {q : ℝ × ℝ} (hq : q.2 < 0) (hs : q.1 ∈ Icc (0:ℝ) 1) :
    I * stripPoint (cornerPoint q) = stripPoint q := by
  have h1 : stripPoint (cornerPoint q) = -I * (halfPlanePoint (cornerPoint q) - I) /
      (halfPlanePoint (cornerPoint q) + I) := rfl
  have h2 : stripPoint q = -I * (halfPlanePoint q - I) / (halfPlanePoint q + I) := rfl
  have hw : halfPlanePoint q + I ≠ 0 := fun h => by
    have := im_halfPlanePoint_nonneg hs
    rw [eq_neg_of_add_eq_zero_left h] at this
    simp at this
    linarith
  have h3 : (1 + I) * (halfPlanePoint q + I) ≠ 0 :=
    mul_ne_zero (by intro h; simpa using congrArg re h) hw
  rw [h1, h2, halfPlanePoint_cornerPoint hq]
  have hp := add_one_ne_zero hq
  have e1 : halfPlanePoint q - 1 + I * (halfPlanePoint q + 1) ≠ 0 := fun h => h3 (by
    linear_combination h + Complex.I_mul_I)
  field_simp
  linear_combination (I + I * halfPlanePoint q + halfPlanePoint q ^ 2 - halfPlanePoint q) *
    Complex.I_mul_I

/-- The two changes of coordinates are inverse to one another. -/
theorem cornerCoordinate_cornerPoint {q : ℝ × ℝ} (hq : q.2 < 0) (hs : q.1 ∈ Icc (0:ℝ) 1) :
    cornerCoordinate (cornerPoint q) = q :=
  ContactIndependence.cornerCoordinate_cornerPoint hq hs

theorem halfPlanePoint_zero (τ : ℝ) : halfPlanePoint (0, τ) = (Real.exp (-(Real.pi * τ)) : ℝ) := by
  simp [halfPlanePoint_re_im]

theorem halfPlanePoint_one (τ : ℝ) :
    halfPlanePoint (1, τ) = ((-Real.exp (-(Real.pi * τ)) : ℝ) : ℂ) := by
  simp [halfPlanePoint_re_im, Complex.exp_pi_mul_I]

theorem cornerPoint_of_ratio {q : ℝ × ℝ} {x : ℝ} (hx : 0 < x)
    (h : (halfPlanePoint q - 1) / (halfPlanePoint q + 1) = (x : ℂ)) :
    cornerPoint q = (0, -(Real.log x / Real.pi)) := by
  rw [cornerPoint, h, ← Complex.ofReal_log hx.le, equivRealProd_apply]
  have hπ := Real.pi_ne_zero
  refine Prod.ext ?_ ?_ <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  field_simp

/-- The side of the middle corner at `σ = 0` is the edge of `Tγ`, with `t > 0`. -/
theorem cornerPoint_zero {τ : ℝ} (hτ : τ < 0) :
    (cornerPoint (0, τ)).1 = 0 ∧ 0 < (cornerPoint (0, τ)).2 := by
  have hw : 1 < Real.exp (-(Real.pi * τ)) := Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])
  set w := Real.exp (-(Real.pi * τ))
  have hx : 0 < (w - 1) / (w + 1) := div_pos (by linarith) (by linarith)
  rw [cornerPoint_of_ratio hx (by rw [halfPlanePoint_zero]; push_cast [w]; rfl)]
  refine ⟨rfl, neg_pos.2 (div_neg_of_neg_of_pos (Real.log_neg hx ?_) Real.pi_pos)⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- The side at `σ = 1` is the edge of `Tβ`, with `t < 0`. -/
theorem cornerPoint_one {τ : ℝ} (hτ : τ < 0) :
    (cornerPoint (1, τ)).1 = 0 ∧ (cornerPoint (1, τ)).2 < 0 := by
  have hw : 1 < Real.exp (-(Real.pi * τ)) := Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])
  set w := Real.exp (-(Real.pi * τ))
  have hx : 0 < (-w - 1) / (-w + 1) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [cornerPoint_of_ratio hx (by rw [halfPlanePoint_one]; push_cast [w]; rfl)]
  refine ⟨rfl, neg_lt_zero.2 (div_pos (Real.log_pos ?_) Real.pi_pos)⟩
  rw [lt_div_iff_of_neg (by linarith)]
  linarith

theorem hasDerivAt_halfPlanePoint (z : ℂ) :
    HasDerivAt (fun z => halfPlanePoint (equivRealProd z))
      (halfPlanePoint (equivRealProd z) * (I * Real.pi)) z := by
  simp only [halfPlanePoint_equivRealProd]
  exact ((hasDerivAt_id z).const_mul (I * (Real.pi : ℂ))).cexp.congr_deriv (by simp)

/-- The coordinates of the third end change conformally, with the stated derivative. -/
theorem hasDerivAt_cornerPoint {z : ℂ} (hz : z.im < 0) (hs : z.re ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => equivRealProd.symm (cornerPoint (equivRealProd z)))
      (cornerDerivative (equivRealProd z)) z := by
  set q := equivRealProd z with hq
  have hq2 : q.2 < 0 := by simpa [hq] using hz
  have hq1 : q.1 ∈ Ioo (0:ℝ) 1 := by simpa [hq] using hs
  have hp := add_one_ne_zero hq2
  have hm := sub_one_ne_zero hq2
  have him : 0 < (halfPlanePoint q).im := by
    rw [halfPlanePoint_re_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hq1.1) (by nlinarith [Real.pi_pos, hq1.2]))
  have hslit : (halfPlanePoint q - 1) / (halfPlanePoint q + 1) ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (normSq_pos.2 hp)
    simp
    nlinarith
  have hd := ((((hasDerivAt_halfPlanePoint z).sub_const 1).div
    ((hasDerivAt_halfPlanePoint z).add_const 1) hp).clog hslit).div_const (I * Real.pi)
  simp only [cornerPoint, Equiv.symm_apply_apply]
  refine hd.congr_deriv ?_
  have hsq : halfPlanePoint q ^ 2 - 1 ≠ 0 := by
    rw [show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
    exact mul_ne_zero hm hp
  have hip : I * (Real.pi : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [cornerDerivative, Pi.div_apply, ← hq]
  field_simp
  ring

theorem scaleBy_comp_inv {d : ℕ} {c : ℂ} (hc : c ≠ 0) {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ v, A (A v) = -v) (v : Fin d → ℂ) : scaleBy c A (scaleBy c⁻¹ A v) = v := by
  have hn : c.re * c.re + c.im * c.im ≠ 0 := by
    simpa [Complex.normSq_apply] using Complex.normSq_pos.2 hc |>.ne'
  simp only [scaleBy, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    add_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_add, map_smul, hA, smul_add, smul_smul, smul_neg]
  match_scalars <;> field_simp <;> ring_nf
  rw [← add_mul, sq, sq]
  exact mul_inv_cancel₀ hn

theorem triangleWeight_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < triangleWeight p := by
  apply Real.sqrt_pos.2
  rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
  rcases eq_or_ne p.1 0 with h | h
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h h2)
    positivity
  · positivity

theorem cornerPoint_fst_mem {q : ℝ × ℝ} (hq : q.2 < 0) (hs : q.1 ∈ Ioo (0 : ℝ) 1) :
    (cornerPoint q).1 ∈ Ioo (0 : ℝ) 1 := by
  have hp := add_one_ne_zero hq
  have hw : 0 < (halfPlanePoint q).im := by
    rw [halfPlanePoint_re_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2]))
  have him : 0 < ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)).im := by
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (normSq_pos.2 hp)
    simp
    nlinarith
  have h0 : 0 < arg ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)) := by
    rcases lt_or_eq_of_le (arg_nonneg_iff.2 him.le) with h | h
    · exact h
    · have := (arg_eq_zero_iff.1 h.symm).2
      linarith
  have h1 : arg ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)) < Real.pi :=
    lt_of_le_of_ne (arg_le_pi _) fun h => by linarith [(arg_eq_pi_iff.1 h).2]
  have e : (cornerPoint q).1 =
      arg ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)) / Real.pi := by
    rw [cornerPoint, equivRealProd_apply]
    simp [Complex.div_re, Complex.normSq_apply, Complex.log_im]
    field_simp
  rw [e]
  exact ⟨div_pos h0 Real.pi_pos, (div_lt_one Real.pi_pos).2 h1⟩

theorem hasFDerivAt_cornerPoint {q : ℝ × ℝ} (hq : q.2 < 0) (hs : q.1 ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt cornerPoint
      (equivRealProdCLM.toContinuousLinearMap.comp
        ((((ContinuousLinearMap.id ℂ ℂ).smulRight (cornerDerivative q)).restrictScalars ℝ).comp
          equivRealProdCLM.symm.toContinuousLinearMap)) q := by
  have h := hasDerivAt_cornerPoint (z := equivRealProd.symm q) (by simpa using hq)
    (by simpa using hs)
  rw [Equiv.apply_symm_apply] at h
  have h2 := (equivRealProdCLM.toContinuousLinearMap.hasFDerivAt).comp
    (f := fun q => (fun z => equivRealProd.symm (cornerPoint (equivRealProd z)))
      (equivRealProdCLM.symm q)) q
    ((h.hasFDerivAt.restrictScalars ℝ).comp (f := equivRealProdCLM.symm) q
      equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt)
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
  show cornerPoint p =
    equivRealProd (equivRealProd.symm (cornerPoint (equivRealProd (equivRealProd.symm p))))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The third end is a cylinder: there the operator of the representative read in its coordinates is
the operator of the triangle with the weight taken off and turned by the derivative. -/
theorem operator_cornerRep {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (r : StripRep d X) (K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (ξ : ℝ × ℝ → Fin d → ℂ) {q : ℝ × ℝ}
    (hq : q.2 < 0) (hs : q.1 ∈ Ioo (0 : ℝ) 1) (hξ : DifferentiableAt ℝ ξ (cornerPoint q))
    (hJ : K (stripPoint (cornerPoint q)) = J q.1)
    (hA : ∀ v, frameStructure r K (cornerPoint q) (frameStructure r K (cornerPoint q) v) = -v) :
    (cornerRep r K).operator J (ξ ∘ cornerPoint) q =
      (triangleWeight (cornerPoint q))⁻¹ •
        scaleBy (starRingEnd ℂ (cornerDerivative q)) (frameStructure r K (cornerPoint q))
          (triangleOperator r K ξ (cornerPoint q)) := by
  set p := cornerPoint q with hp
  have hps : p.1 ∈ Ioo (0 : ℝ) 1 := cornerPoint_fst_mem hq hs
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hs, mem_univ _⟩
  have hpt : p ∈ triangleStrip := ⟨⟨Ioo_subset_Icc_self hps, mem_univ _⟩, fun h => by
    rw [mem_singleton_iff] at h
    exact hps.1.ne' (congrArg Prod.fst h)⟩
  have hnhds : ∀ a : ℝ × ℝ, a.1 ∈ Ioo (0 : ℝ) 1 → strip ∈ nhds a := fun a ha =>
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ha, mem_univ _⟩)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hw : triangleWeight p ≠ 0 := (triangleWeight_pos fun h => hpt.2 (by simp [h])).ne'
  have hd := ((hξ.hasFDerivAt.comp q (hasFDerivAt_cornerPoint hq hs)).fderiv)
  unfold StripRep.operator triangleOperator
  rw [if_pos hqs, if_pos hpt, fderivWithin_of_mem_nhds (hnhds q hs),
    fderivWithin_of_mem_nhds (hnhds p hps), hd, map_smul, smul_smul, inv_mul_cancel₀ hw, one_smul]
  set c := cornerDerivative q
  set L := fderiv ℝ ξ p
  set A := frameStructure r K p
  have hrow : ∀ a b : ℝ, L (a, b) = a • L (1, 0) + b • L (0, 1) := fun a b => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have hA' : ∀ v, (cornerRep r K).coframe q (J q.1 ((cornerRep r K).map q)
      ((cornerRep r K).frame q v)) = A v := fun v => by
    rw [← hJ]
    rfl
  rw [hA']
  simp only [ContinuousLinearMap.comp_apply, ← hp, Function.comp_apply]
  change L (equivRealProd (equivRealProd.symm (1, 0) * c)) +
      A (L (equivRealProd (equivRealProd.symm (0, 1) * c))) +
      (scaleBy (starRingEnd ℂ c) A) (r.potential p (ξ p)) = _
  simp only [equivRealProd_apply, equivRealProd_symm_apply, Complex.ofReal_zero, Complex.ofReal_one,
    zero_add, add_zero, zero_mul, one_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  rw [hrow c.re c.im, hrow (0 - c.im) c.re]
  simp only [scaleBy, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, Complex.conj_re, Complex.conj_im, hA]
  module

/-- The weight has the order of the distance to the origin. -/
theorem triangleWeight_le (p : ℝ × ℝ) : triangleWeight p ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  linarith [Real.add_one_le_exp (-(p.1 ^ 2 + p.2 ^ 2))]

theorem half_le_triangleWeight_sq {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≤ 1) :
    (p.1 ^ 2 + p.2 ^ 2) / 2 ≤ triangleWeight p ^ 2 := by
  set x := p.1 ^ 2 + p.2 ^ 2
  have hx : 0 ≤ x := by positivity
  have he : Real.exp (-x) * (1 + x) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos x), mul_one]
    linarith [Real.add_one_le_exp x]
  rw [triangleWeight, Real.sq_sqrt (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hx)])]
  nlinarith [Real.exp_pos (-x)]

/-- At the two ends the weight tends to one. -/
theorem tendsto_triangleWeight (s : ℝ) :
    Filter.Tendsto (fun t => triangleWeight (s, t)) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun t : ℝ => -(s ^ 2 + t ^ 2)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp
      (Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_pow_atTop two_ne_zero))
  simpa [triangleWeight] using ((Real.tendsto_exp_atBot.comp h).const_sub 1).sqrt

/-- The time `-∞` of the third end is the origin. -/
theorem tendsto_cornerPoint (s : ℝ) :
    Filter.Tendsto (fun τ => cornerPoint (s, τ)) Filter.atBot (nhds 0) := by
  have hn : Filter.Tendsto (fun τ => ‖halfPlanePoint (s, τ)‖) Filter.atBot Filter.atTop := by
    simp only [norm_halfPlanePoint]
    exact Real.tendsto_exp_atTop.comp (Filter.tendsto_neg_atBot_atTop.comp
      (Filter.tendsto_id.const_mul_atBot Real.pi_pos))
  have hn1 : Filter.Tendsto (fun τ => ‖halfPlanePoint (s, τ) + 1‖) Filter.atBot Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun τ => ?_) (Filter.tendsto_atTop_add_const_right _ (-1) hn)
    linarith [norm_sub_le (halfPlanePoint (s, τ) + 1) 1, show ‖halfPlanePoint (s, τ) + 1 - 1‖ =
      ‖halfPlanePoint (s, τ)‖ by rw [add_sub_cancel_right], norm_one (α := ℂ)]
  have h2 : Filter.Tendsto (fun τ => (2 : ℂ) / (halfPlanePoint (s, τ) + 1)) Filter.atBot
      (nhds 0) := by
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun τ => ?_)
      (hn1.inv_tendsto_atTop.const_mul 2 |>.trans (by simp))
    simp [div_eq_mul_inv]
  have hr : Filter.Tendsto
      (fun τ => (halfPlanePoint (s, τ) - 1) / (halfPlanePoint (s, τ) + 1)) Filter.atBot
      (nhds 1) := by
    have h3 := h2.const_sub 1
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with τ hτ
    field_simp [add_one_ne_zero (q := (s, τ)) hτ]
    ring
  have hl := ((continuousAt_clog (by simp)).tendsto.comp hr).div_const (I * Real.pi)
  rw [Complex.log_one, zero_div] at hl
  have := (equivRealProdCLM.continuous.tendsto 0).comp hl
  simp only [map_zero] at this
  exact this

/-- A constant other than zero is no right-hand side. -/
theorem const_notMem_triangleTargets :
    (fun _ : ℝ × ℝ => (fun _ : Fin 1 => (1 : ℂ))) ∉ triangleTargets 1 := fun h => by
  have := congrFun (h.1 0 fun h0 => h0.2 rfl) 0
  simp at this

/-- The one linear function of `t` has the value `A v`, times the weight. -/
theorem triangleOperator_linear {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] (r : StripRep d X)
    (K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (v : Fin d → ℂ) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    triangleOperator r K (fun q => q.2 • v) p =
      triangleWeight p • (frameStructure r K p v + r.potential p (p.2 • v)) := by
  have hpt : p ∈ triangleStrip := ⟨⟨Ioo_subset_Icc_self hp, mem_univ _⟩, fun h => by
    rw [mem_singleton_iff] at h
    exact hp.1.ne' (congrArg Prod.fst h)⟩
  have hn : strip ∈ nhds p := Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hd : fderiv ℝ (fun q : ℝ × ℝ => q.2 • v) p =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v).hasFDerivAt.fderiv
  rw [triangleOperator, if_pos hpt, fderivWithin_of_mem_nhds hn, hd]
  simp

theorem cornerPoint_fst_lt {q : ℝ × ℝ} (hq : q.2 ≤ -2) :
    (cornerPoint q).1 < 1 / 4 := by
  have hq0 : q.2 < 0 := by linarith
  set w := halfPlanePoint q with hw
  have hn : 7 ≤ ‖w‖ := by
    rw [hw, norm_halfPlanePoint]
    have := Real.add_one_le_exp (-(Real.pi * q.2))
    nlinarith [Real.pi_gt_three]
  have h6 : 6 ≤ ‖w + 1‖ := by
    have := norm_sub_le (w + 1) 1
    rw [add_sub_cancel_right, norm_one] at this
    linarith
  set u := (w - 1) / (w + 1) with hu
  have he : u = 1 - 2 / (w + 1) := by
    rw [hu]
    field_simp [hw ▸ add_one_ne_zero hq0]
    ring
  have hd : ‖2 / (w + 1)‖ ≤ 1 / 3 := by
    rw [norm_div, Complex.norm_two, div_le_iff₀ (by linarith)]
    linarith
  have hre : 2 / 3 ≤ u.re := by
    rw [he, sub_re, one_re]
    linarith [re_le_norm (2 / (w + 1))]
  have him : u.im ≤ 1 / 3 := by
    rw [he, sub_im, one_im]
    linarith [abs_le.1 (abs_im_le_norm (2 / (w + 1)))]
  have e : (cornerPoint q).1 = arg u / Real.pi := by
    rw [cornerPoint, equivRealProd_apply]
    simp [← hw, ← hu, Complex.div_re, Complex.normSq_apply, Complex.log_im]
    field_simp
  rw [e, div_lt_iff₀ Real.pi_pos]
  by_contra hc
  have h1 : arg u ≤ Real.pi / 2 := (arg_le_pi_div_two_iff).2 (Or.inl (by linarith))
  have h2 : Real.sin (Real.pi / 4) ≤ Real.sin (arg u) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1
      (by linarith [not_lt.1 hc])
  rw [Complex.sin_arg, Real.sin_pi_div_four] at h2
  have h3 : u.im / ‖u‖ ≤ 1 / 2 := by
    have := re_le_norm u
    rw [div_le_iff₀ (by linarith)]
    linarith
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem convergesAtEnd_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {σ : ℤˣ} {R : ℝ}
    (h : ∀ p ∈ strip, R < ((σ : ℤ) : ℝ) * p.2 → f p = 0) :
    ConvergesAtEnd f (fun _ => 0) σ := fun n => by
  refine ⟨1, one_pos, 0, R + 1, fun p hp hR => ?_⟩
  have he : (fun q => f q - (0 : F)) =ᶠ[nhdsWithin p strip] fun _ => (0 : F) := by
    have ho : {q : ℝ × ℝ | R < ((σ : ℤ) : ℝ) * q.2} ∈ nhds p :=
      (isOpen_lt continuous_const
        ((continuous_const (y := ((σ : ℤ) : ℝ))).mul continuous_snd)).mem_nhds
        (show R < ((σ : ℤ) : ℝ) * p.2 by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ho, self_mem_nhdsWithin] with q hq hqs
    rw [sub_zero, h q hqs hq]
  rw [he.iteratedFDerivWithin_eq (by rw [sub_zero]; exact h p hp (by linarith)) n,
    iteratedFDerivWithin_fun_zero]
  simp

/-- There are unknowns other than zero. -/
theorem exists_triangleSections_ne_zero : ∃ ξ ∈ triangleSections 1, ξ ≠ 0 := by
  let β : ContDiffBump ((1 / 2, 0) : ℝ × ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ξ : ℝ × ℝ → Fin 1 → ℂ := fun p => β p • fun _ => 1
  have hz : ∀ p : ℝ × ℝ, (p.1 ≤ 1 / 4 ∨ 3 / 4 ≤ p.1 ∨ 1 / 4 ≤ |p.2|) → ξ p = 0 := fun p hp => by
    have hd : 1 / 4 ≤ dist p ((1 / 2, 0) : ℝ × ℝ) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, le_max_iff]
      rcases hp with h | h | h
      · left; rw [abs_of_nonpos] <;> linarith
      · left; rw [abs_of_nonneg] <;> linarith
      · exact Or.inr h
    simp only [ξ, β.zero_of_le_dist hd, zero_smul]
  refine ⟨ξ, ⟨⟨fun p hp => ?_, (β.contDiff.smul contDiff_const).contDiffOn,
    convergesAtEnd_zero (R := 1) fun p _ hR => hz p ?_,
    convergesAtEnd_zero (R := 1) fun p _ hR => hz p ?_,
    convergesAtEnd_zero (R := 2) fun p _ hR => hz _ (Or.inl ?_)⟩, fun t => ⟨?_, ?_⟩⟩, fun h => ?_⟩
  · by_cases hs : p ∈ strip
    · have : p = 0 := by_contra fun h => hp ⟨hs, h⟩
      exact hz p (Or.inl (by rw [this]; norm_num))
    · rcases not_and_or.1 (fun h : p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ univ => hs h) with h | h
      · rcases not_and_or.1 h with h | h
        · exact hz p (Or.inl (by linarith [not_le.1 h]))
        · exact hz p (Or.inr (Or.inl (by linarith [not_le.1 h])))
      · exact absurd (mem_univ _) h
  · simp at hR
    exact Or.inr (Or.inr (by rw [abs_of_neg] <;> linarith))
  · simp at hR
    exact Or.inr (Or.inr (by rw [abs_of_pos] <;> linarith))
  · simp at hR
    exact (cornerPoint_fst_lt (by linarith)).le
  · intro k; simp [hz (0, t) (Or.inl (by norm_num))]
  · intro k; simp [hz (1, t) (Or.inr (Or.inl (by norm_num)))]
  · have := congrFun (congrFun h ((1 / 2, 0) : ℝ × ℝ)) 0
    simp [ξ] at this
    exact absurd (this.symm.trans (β.one_of_mem_closedBall (by simp [β]))) (by norm_num)

/-- Structures that do not depend on the time at an end settle down; those that grow with the
time do not. -/
theorem hasUniformStructure_values :
    HasUniformStructure (d := 1) (X := Fin 1 → ℂ)
        (fun _ => (fun _ => 0, fun _ => ContinuousLinearMap.id ℝ _,
          fun _ => ContinuousLinearMap.id ℝ _, 0))
        (fun _ _ _ => ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) id 1 ∧
      ¬ HasUniformStructure (d := 1) (X := Fin 1 → ℂ)
        (fun _ => (fun _ => 0, fun p => p.2 • ContinuousLinearMap.id ℝ _,
          fun _ => ContinuousLinearMap.id ℝ _, 0))
        (fun _ _ _ => ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) id 1 := by
  refine ⟨fun ε hε => ⟨0, fun τ _ s _ t t' _ _ => ?_⟩, fun h => ?_⟩
  · refine (le_of_eq ?_).trans_lt hε
    exact (congrArg norm (sub_self _)).trans norm_zero
  · obtain ⟨R, hR⟩ := h 1 one_pos
    have h2 := hR 0 (by simp) 0 (by simp) (max R 0 + 1) (max R 0 + 3)
      (by simp only [Units.val_one, Int.cast_one, one_mul]; linarith [le_max_left R 0])
      (by simp only [Units.val_one, Int.cast_one, one_mul]; linarith [le_max_left R 0])
    have h4 := fun v => (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right h2.le (norm_nonneg v))
    have h5 : ‖(max R 0 + 1) • (1 : Fin 1 → ℂ) - (max R 0 + 3) • (1 : Fin 1 → ℂ)‖ ≤
        1 * ‖(1 : Fin 1 → ℂ)‖ := h4 1
    rw [← sub_smul, norm_smul, norm_one] at h5
    norm_num at h5

/-! ### The plane and a line -/

/-- The real line of the plane. -/
abbrev line : Set (Fin 1 → ℂ) := realVectors 1

/-- Multiplication by `i` at every point of the plane, for every point of the triangle. -/
def planeFamily : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) :=
  fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)

/-- The constant map at the origin with the constant frame `A`. -/
def lineRep (A A' : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : StripRep 1 (Fin 1 → ℂ) :=
  (fun _ => 0, fun _ => A, fun _ => A', 0)

theorem zero_mem_line : (0 : Fin 1 → ℂ) ∈ line := fun _ => by simp

theorem tangentVectors_zero_line : tangentVectors (d := 1) line (0 : Fin 1 → ℂ) = line := by
  have e : line = {w : Fin 1 → ℂ |
      (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)) w =
        0} := by
    ext w
    exact ⟨fun h => h 0, fun h k => Subsingleton.elim 0 k ▸ h⟩
  rw [e]
  exact FloerAnalysis.Orientation.tangentVectors_line _ (by simp)

/-- The constant triangle of the plane with boundary on the line. -/
def lineClass : FloerAnalysis.TriangleClass line line line (0 : Fin 1 → ℂ) 0 0 :=
  Quot.mk _ ⟨ContinuousMap.const _ 0, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => zero_mem_line, fun _ _ _ _ => zero_mem_line, fun _ _ _ _ => zero_mem_line⟩

theorem convergesAtEnd_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F)
    (σ : ℤˣ) : ConvergesAtEnd (fun _ => a) (fun _ => a) σ := fun n =>
  ⟨1, one_pos, 0, 0, fun p _ _ => by simp [iteratedFDerivWithin_fun_zero]⟩

/-- In dimension one: with the frame along the line the constant triangle lies over its class,
also in the coordinates of the middle corner, is static and carries the linearised equation; with
the frame turned by `i` it does not lie over the class. -/
theorem line_values :
    IsOverTriangle (lineRep (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _)) planeFamily
        lineClass ∧
      IsTriangleLinearization (lineRep (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _))
        planeFamily ∧
      IsTriangleStatic (lineRep (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _))
        planeFamily (fun _ => planeFamily 0) (fun _ => planeFamily 0) (fun _ => planeFamily 0) 1 ∧
      ¬ IsOverTriangle (lineRep (Complex.I • ContinuousLinearMap.id ℝ _)
        (-Complex.I • ContinuousLinearMap.id ℝ _)) planeFamily lineClass := by
  set r := lineRep (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) with hr
  have hchart : ∀ q : StripRep 1 (Fin 1 → ℂ), ∀ z p, q.frameInChart z p = q.frame p := fun q z p =>
    congrFun (FloerAnalysis.Orientation.frameInChart_eq_line q z) p
  have hpot : (cornerRep r planeFamily).potential = fun _ => 0 := funext fun q => by
    simp [cornerRep, StripRep.potential, hr, lineRep]
  have hend : ∀ q : StripRep 1 (Fin 1 → ℂ), (∀ p, q.map p = 0) →
      (∀ p, q.frame p = ContinuousLinearMap.id ℝ _) → (q.potential = fun _ => 0) → ∀ σ,
      q.HasEnd (0 : Fin 1 → ℂ) σ := by
    intro q hm hf hB σ
    refine ⟨fun _ => .id ℝ _, fun _ => .id ℝ _, fun _ _ => ⟨rfl, rfl⟩, contDiffOn_const,
      ⟨0, fun p _ _ => by simp [chartAt_self_eq]⟩, ?_, ?_, ?_⟩
    · simpa [hm, chartAt_self_eq] using convergesAtEnd_const (0 : Fin 1 → ℂ) σ
    · rw [show q.frameInChart (0 : Fin 1 → ℂ) = fun _ => ContinuousLinearMap.id ℝ _ from
        funext fun p => (hchart q 0 p).trans (hf p)]
      exact convergesAtEnd_const _ σ
    · simpa [hB] using convergesAtEnd_const (0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) σ
  refine ⟨⟨⟨_, _, rfl, fun p _ => ?_⟩, fun _ _ => ⟨rfl, rfl⟩, ?_, contDiffOn_const,
    fun t => ⟨?_, fun _ => ?_, fun _ => ?_⟩, hend r (fun _ => rfl) (fun _ => rfl) rfl _,
    hend r (fun _ => rfl) (fun _ => rfl) rfl _, hend _ (fun _ => rfl) (fun _ => rfl) hpot _⟩,
    ?_, ?_, ?_⟩
  · simp [hr, lineRep, StripRep.map, diskExtension]
  · intro b hb
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_const, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffWithinAt_iff_contDiffWithinAt.2 contDiffWithinAt_snd
  iterate 3 simp [hr, lineRep, StripRep.map, StripRep.frame, tangentVectors_zero_line]
  · intro ξ hξ p hp
    have hps : p ∈ triangleStrip := ⟨⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩,
      fun h => hp.1.1.ne' (congrArg Prod.fst h)⟩
    have hn : strip ∈ nhds p :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
        (prod_mono Ioo_subset_Icc_self subset_rfl)
    have hK : (fun e => FloerAnalysis.familyInChart 𝓘(ℝ, Fin 1 → ℂ) planeFamily (r.map p)
        (stripPoint p, e)) = fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := by
      ext e v
      simp [FloerAnalysis.familyInChart, HeegaardFloer.pathInChart, planeFamily, chartAt_self_eq]
      rfl
    rw [hK, FloerAnalysis.Orientation.frameInChart_eq_line]
    simp [triangleOperator, if_pos hps, fderivWithin_of_mem_nhds hn, frameStructure, hr,
      lineRep, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential, planeFamily]
    exact (smul_add _ _ _).symm
  · exact ⟨le_rfl, fun _ _ _ _ => ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
      by rw [hpot], rfl⟩⟩
  · intro h
    have h1 := (h.2.2.2.2.1 0).1
    simp only [lineRep, StripRep.map, StripRep.frame] at h1
    rw [tangentVectors_zero_line] at h1
    have h2 : (Complex.I • (fun _ => 1 : Fin 1 → ℂ)) ∈ line :=
      h1 ▸ ⟨fun _ => 1, fun _ => by simp, rfl⟩
    simpa using h2 0

end FarFloer.ContactIndependence.TriangleOperatorTest

end
