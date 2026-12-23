/-
The circles of the pair of pants of the torus with one hole as loops.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.TorusArcs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The circles of the pair of pants

The two holes of the standard pair of pants go around the curve in opposite directions, and the
boundary is the commutator of the two free generators.  Every homeomorphism which fixes the boundary
fixes this commutator.

## Main definitions

* `AdditionalLemmas.Lego.offset`, `AdditionalLemmas.Lego.carried`: paths which end at the marked point and
  loops at the point of the curve, as elements of the fundamental group.

## Main results

* `AdditionalLemmas.Lego.mapClass_leftLoop`, `AdditionalLemmas.Lego.mapClass_rightLoop`,
  `AdditionalLemmas.Lego.mapClass_outerLoop`: the three circles.
* `AdditionalLemmas.Lego.loopAction_commutator`: the commutator is fixed.
* `AdditionalLemmas.Lego.eq_of_conj_eq`: exponents in some equations, from integer matrices.
-/

open scoped Manifold ContDiff unitInterval Real
open Set Function Surface Surface.Planar
open BordismPresentation BordismPresentation.OneHoledTorus
open StableMappingClass (mapClass mapClass_trans mapClass_symm mapClass_eq_self)
open Path.Homotopic.Quotient (trans_assoc trans_symm_trans symm_trans_eq symm_symm_eq)

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding arc

/-- A path beside the hole whose second coordinate stays off an arc. -/
theorem mk_eq_tall {p q : Body} (γ : Path p q) (hu : ∀ t, ((toTorus (γ t)).1 : ℂ).re ≤ 0)
    {r y : ℝ} (hy : y ∈ Ioo 0 π)
    (hw : ∀ t, ((Circle.exp r * (toTorus (γ t)).2 : Circle) : ℂ).re ≤ Real.cos y) {a b : ℝ × ℝ}
    (ha : a.1 ∈ Icc (π / 2) (3 * π / 2)) (hb : b.1 ∈ Icc (π / 2) (3 * π / 2))
    (ha' : a.2 + r ∈ Icc y (2 * π - y)) (hb' : b.2 + r ∈ Icc y (2 * π - y))
    (hp : tall a = p) (hq : tall b = q) : .mk γ = imageClass tall hp hq := by
  have hπ := Real.pi_pos
  have hc := isEmbedding_toTorus.continuous.comp γ.continuous
  obtain ⟨θ, hθ⟩ := exists_angles (y := π / 2) ⟨by linarith, by linarith⟩
    ⟨fun t => (toTorus (γ t)).1, hc.fst⟩ fun t => (hu t).trans_eq Real.cos_pi_div_two.symm
  obtain ⟨τ, hτ⟩ := exists_angles hy
    ⟨fun t => Circle.exp r * (toTorus (γ t)).2, continuous_const.mul hc.snd⟩ hw
  have h0 : toTorus (γ 0) = (Circle.exp a.1, Circle.exp a.2) := by
    rw [γ.source, ← hp]
    exact toTorus_tall ha
  have h1 : toTorus (γ 1) = (Circle.exp b.1, Circle.exp b.2) := by
    rw [γ.target, ← hq]
    exact toTorus_tall hb
  rw [three_pi] at ha hb
  have e0 : θ 0 = a.1 := eq_of_exp_eq (by linarith) (hθ 0).1 ha
    ((hθ 0).2.trans (congrArg Prod.fst h0))
  have e1 : θ 1 = b.1 := eq_of_exp_eq (by linarith) (hθ 1).1 hb
    ((hθ 1).2.trans (congrArg Prod.fst h1))
  have e2 : τ 0 = a.2 + r := eq_of_exp_eq hy.1 (hτ 0).1 ha' (by
    rw [(hτ 0).2, Circle.exp_add, mul_comm]
    exact congrArg (Circle.exp r * ·) (congrArg Prod.snd h0))
  have e3 : τ 1 = b.2 + r := eq_of_exp_eq hy.1 (hτ 1).1 hb' (by
    rw [(hτ 1).2, Circle.exp_add, mul_comm]
    exact congrArg (Circle.exp r * ·) (congrArg Prod.snd h1))
  refine mk_eq_imageClass _ _ γ ⟨⟨fun t => (θ t, τ t - r), by fun_prop⟩,
    Prod.ext e0 (by simp [e2]), Prod.ext e1 (by simp [e3])⟩ fun t => injective_toTorus ?_
  refine Eq.trans ?_ (toTorus_tall (three_pi.symm ▸ (hθ t).1)).symm
  refine Prod.ext (hθ t).2.symm ?_
  rw [Circle.exp_sub, (hτ t).2]
  exact (mul_div_cancel_left _ _).symm

/-- Points of the left hole. -/
theorem rawW_left {z : ℂ} (hz : z ∈ closedPants) (h : ‖z + 1‖ = 1 / 2) :
    z.re ∈ Icc (-(3 / 2) : ℝ) (-(1 / 2)) ∧ rawW z = ⟨2 + 3 / 2 / z.re, √3 * z.im / z.re⟩ := by
  have h1 : (z.re + 1) ^ 2 + z.im ^ 2 = 1 / 4 := by
    have := congrArg (· ^ 2) h
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, add_zero] at this
    linarith
  have hre : z.re ∈ Icc (-(3 / 2) : ℝ) (-(1 / 2)) := by
    constructor <;> nlinarith [sq_nonneg z.im]
  have hw : weight z = -2 * z.re := by
    rw [weight]
    linarith
  have hs : spread z = -z.re := by
    refine (pow_left_inj₀ (spread_pos hz).le (by linarith [hre.2]) two_ne_zero).1 ?_
    rw [spread_sq hz, hw]
    ring
  have h0 : z.re ≠ 0 := by linarith [hre.2]
  refine ⟨hre, ?_⟩
  rw [rawW, hw, hs]
  congr 1
  · field_simp
    ring
  · field_simp

/-- The straightening keeps the points off the band below it. -/
theorem le_re_straighten {p : Circle × Circle} (h : -(13 / 20) ≤ (p.2 : ℂ).re) :
    -(13 / 20) ≤ ((straighten p).2 : ℂ).re := by
  by_cases ho : (p.2 : ℂ).im ≤ 0 ∨ bandRadius ≤ |(p.2 : ℂ).re|
  · rwa [(straighten_of_outside ho).1]
  · push Not at ho
    show _ ≤ ((moveTorus 1 (by norm_num) p).2 : ℂ).re
    rw [coe_moveTorus, moveW, if_neg (not_le.2 ho.1)]
    exact (abs_lt.1 (abs_moveRe_lt (moveTorus.mul_shift_lt (by norm_num) p.1) ho.2)).1.le

/-- The coordinates of the points of the left hole. -/
theorem toTorus_left {z : ℂ} (hz : z ∈ closedPants) (h : ‖z + 1‖ = 1 / 2) :
    ((toTorus (chart z)).1 : ℂ) = -1 ∧
      (-1 ≤ z.re → ((toTorus (chart z)).2 : ℂ).re ≤ 13 / 19) ∧
      (z.re ≤ -1 → -(13 / 20) ≤ ((toTorus (chart z)).2 : ℂ).re) := by
  obtain ⟨hre, hW⟩ := rawW_left hz h
  have h2 : ((raw z).2 : ℂ) = rawW z := congrArg Prod.snd (coords_raw hz)
  have h0 : z.re < 0 := by linarith [hre.2]
  have e : 3 / 2 / z.re * z.re = 3 / 2 := div_mul_cancel₀ _ h0.ne
  refine ⟨?_, fun hl => ?_, fun hl => ?_⟩
  · exact (chart_hole (.inr rfl)).2.subset (mem_image_of_mem chart (mem_sphere_iff_norm.2 (by
      push_cast
      rwa [sub_neg_eq_add])))
  · rw [toTorus_chart hz]
    refine re_straighten_le ?_
    rw [h2, hW]
    show 2 + 3 / 2 / z.re ≤ 13 / 19
    nlinarith
  · rw [toTorus_chart hz]
    refine le_re_straighten ?_
    rw [h2, hW]
    show _ ≤ 2 + 3 / 2 / z.re
    nlinarith

/-- The highest point of the left hole. -/
theorem toTorus_top : tall (π, 5 * π / 3) = chartMap (reflect left) := by
  have hπ := Real.pi_pos
  have hn : ‖((reflect left : closedPants) : ℂ) + 1‖ = 1 / 2 := by
    rw [coe_reflect_left]
    simp
  obtain ⟨-, hW⟩ := rawW_left (reflect left).2 hn
  have h2 := congrArg Prod.snd (coords_raw (reflect left).2)
  have hW' : ((raw (reflect left)).2 : ℂ) = ⟨1 / 2, -(√3 / 2)⟩ := by
    refine (h2.trans hW).trans ?_
    rw [coe_reflect_left]
    apply Complex.ext <;> simp <;> ring
  refine injective_toTorus ((toTorus_tall pi_mem).trans (Prod.ext (Circle.ext ?_) (Circle.ext ?_)))
  · rw [exp_pi]
    exact (toTorus_left (reflect left).2 hn).1.symm
  · show _ = ((toTorus (chart (reflect left))).2 : ℂ)
    rw [toTorus_chart (reflect left).2, (straighten_of_outside (.inl ?_)).1, hW',
      show 5 * π / 3 = -(π / 3) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · apply Complex.ext
      · rw [Circle.re_exp, Real.cos_neg, Real.cos_pi_div_three]
      · rw [Circle.im_exp, Real.sin_neg, Real.sin_pi_div_three]
    · rw [hW']
      show -(√3 / 2) ≤ 0
      linarith [Real.sqrt_nonneg 3]

/-- **The circle of the left hole** goes once around the curve. -/
theorem mapClass_leftLoop :
    mapClass chartMap chartMap_left chartMap_left (.mk leftLoop) = coreClass := by
  have hπ := Real.pi_pos
  have hh := height_mem
  have hl : (-1 : ℂ) + (left - -1) * Complex.exp (π * Complex.I) =
      (reflect left : closedPants) := by
    rw [coe_left, coe_reflect_left, Complex.exp_pi_mul_I]
    ring
  have hl' : (-1 : ℂ) + ((reflect left : closedPants) - -1) * Complex.exp (π * Complex.I) =
      left := by
    rw [coe_left, coe_reflect_left, Complex.exp_pi_mul_I]
    ring
  have hn' : ‖((reflect left : closedPants) : ℂ) - -1‖ = 1 / 2 := by
    rw [coe_reflect_left]
    simp
  rw [leftLoop, ← PantsPaths.arc_trans_arc (-1) π (sphere_subset (.inr rfl) norm_left)
    (sphere_subset (.inr rfl) hn') hl hl', Path.Homotopic.Quotient.mk_trans,
    mapClass_trans _ _ toTorus_top.symm]
  have hy : Real.arccos (13 / 20) ≤ π / 2 := Real.arccos_le_pi_div_two.2 (by norm_num)
  have hsin (t : I) : 0 ≤ Real.sin (π * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le t.2.1) (mul_le_of_le_one_right hπ.le t.2.2)
  have hexp (t : I) : Complex.exp ((π * t : ℝ) * Complex.I) =
      ⟨Real.cos (π * t), Real.sin (π * t)⟩ := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
  have hc (x : closedPants) (h : ‖(x : ℂ) - -1‖ = 1 / 2) :=
    toTorus_left x.2 (by rwa [sub_neg_eq_add] at h)
  have harc {p q : closedPants} (hp : ‖(p : ℂ) - -1‖ = 1 / 2) (h) (hq) (t : I) :
      ‖((PantsPaths.arc (-1) π h hq : Path p q) t : ℂ) - -1‖ = 1 / 2 := by
    rw [arc_apply, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hp]
  refine (congrArg₂ _ (mk_eq_tall (y := height) (r := 0) (a := (π, π / 2)) (b := (π, 5 * π / 3))
    ((PantsPaths.arc (-1) π _ hl).map chartMap.continuous |>.cast chartMap_left.symm toTorus_top)
    (fun t => ?_) ⟨hh.1, by linarith [hh.2]⟩ (fun t => ?_) pi_mem pi_mem ?_ ?_ tall_basePoint rfl)
    (mk_eq_tall (y := Real.arccos (13 / 20)) (r := -π) (a := (π, 5 * π / 3))
      (b := (π, π / 2 + 2 * π))
    ((PantsPaths.arc (-1) π _ hl').map chartMap.continuous |>.cast toTorus_top chartMap_left.symm)
    (fun t => ?_) ?_ (fun t => ?_) pi_mem pi_mem ?_ ?_ rfl
      ((tall_add _ _).trans tall_basePoint))).trans (imageClass_trans _ _ _)
  · exact (hc _ (harc norm_left _ _ t)).1.symm ▸ by norm_num
  · rw [Circle.exp_zero, one_mul, cos_height]
    refine (hc _ (harc norm_left _ _ t)).2.1 ?_
    rw [arc_apply, hexp, coe_left]
    simpa using hsin t
  · exact (add_zero (π / 2)).symm ▸ pi_div_two_mem'
  · have : height ≤ π / 3 := by
      rw [height, ← Real.arccos_cos (x := π / 3) (by linarith) (by linarith), Real.cos_pi_div_three]
      exact Real.arccos_le_arccos (by norm_num)
    constructor <;> dsimp only <;> linarith
  · exact (hc _ (harc hn' _ _ t)).1.symm ▸ by norm_num
  · exact ⟨Real.arccos_pos.2 (by norm_num), by linarith⟩
  · rw [Circle.exp_neg, exp_pi, Real.cos_arccos (by norm_num) (by norm_num)]
    have := (hc _ (harc hn' (sphere_subset (.inr rfl) hn') hl' t)).2.2 (by
      rw [arc_apply, hexp, coe_reflect_left]
      simpa using hsin t)
    rw [Circle.coe_mul, Circle.coe_inv, show (negOne : ℂ) = -1 from rfl, inv_neg_one, neg_one_mul,
      Complex.neg_re]
    exact neg_le.1 this
  · constructor <;> dsimp only <;> linarith
  · constructor <;> dsimp only <;> linarith

/-- The mirror matches the holes. -/
theorem chart_mirror {z : ℂ} (hz : z ∈ closedPants) (h : weight z = 2 * |z.re|) :
    chart (mirror z) = chart z := by
  have hr : (mirror z).re = -z.re ∧ (mirror z).im = z.im := by simp [mirror]
  have hW : weight (mirror z) = weight z := by simp [weight, hr]
  have hS : spread (mirror z) = spread z := by simp [spread, hW, hr]
  have hs : spread z = |z.re| := by
    refine (pow_left_inj₀ (spread_pos hz).le (abs_nonneg _) two_ne_zero).1 ?_
    rw [spread_sq hz, h, mul_pow, sq_abs]
    ring
  have hR : radial z = 4 := by
    rw [radial, hs, h]
    have := (hs ▸ spread_pos hz).ne'
    field_simp
    norm_num
  have hR' : radial (mirror z) = 4 := by rw [radial, hW, hS, ← radial, hR]
  have hU : rawU (mirror z) = rawU z := by simp [rawU, hR, hR']
  have hV : rawW (mirror z) = rawW z := by simp [rawW, hW, hS, hr]
  rw [chart, chart, raw, raw, hU, hV]

/-- **The circle of the right hole** goes once around the curve, in the other direction. -/
theorem mapClass_rightLoop :
    mapClass chartMap chartMap_right chartMap_right (.mk rightLoop) = coreClass.symm := by
  rw [← mapClass_leftLoop, ← mapClass_symm, ← Path.Homotopic.Quotient.mk_symm]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  show chart (rightLoop t) = chart (leftLoop (unitInterval.symm t))
  have hm : mirror (rightLoop t) = leftLoop (unitInterval.symm t) := by
    rw [leftLoop, rightLoop, arc_apply, arc_apply, coe_left, coe_right, mirror,
      show ((2 * π * (unitInterval.symm t : ℝ) : ℝ) : ℂ) * Complex.I =
        2 * π * Complex.I - (2 * π * t : ℝ) * Complex.I by
          rw [unitInterval.coe_symm_eq]; push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I,
      map_add, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      Complex.exp_neg]
    simp [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
    ring
  rw [← hm]
  refine (chart_mirror (rightLoop t).2 ((chart_fst_eq_iff (rightLoop t).2).1 ?_)).symm
  refine (chart_hole (.inl rfl)).2.subset (mem_image_of_mem chart (mem_sphere_iff_norm.2 ?_))
  rw [rightLoop, arc_apply, Complex.ofReal_one, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_right]

/-! ### Classes of paths as loops -/

variable {γ γ' : Path.Homotopic.Quotient basePoint (chart outerPoint)}
  {δ δ' : Path.Homotopic.Quotient basePoint basePoint}
  {l : FundamentalGroup Body (chart outerPoint)}

/-- A path from the point of the curve to the marked point, closed up by the right arc. -/
def offset (γ : Path.Homotopic.Quotient basePoint (chart outerPoint)) :
    FundamentalGroup Body (chart outerPoint) :=
  rightArc.symm.trans γ

/-- A loop at the point of the curve, brought to the marked point along the right arc. -/
def carried (δ : Path.Homotopic.Quotient basePoint basePoint) :
    FundamentalGroup Body (chart outerPoint) :=
  rightArc.symm.trans (δ.trans rightArc)

theorem offset_rightArc : offset rightArc = 1 :=
  Path.Homotopic.Quotient.symm_trans _

theorem offset_leftArc : offset leftArc = seamClass :=
  seamClass_eq.symm

theorem offset_trans : offset (δ.trans γ) = offset γ * carried δ := by
  show _ = (rightArc.symm.trans (δ.trans rightArc)).trans (rightArc.symm.trans γ)
  simp only [offset, trans_assoc, trans_symm_trans]

theorem offset_trans_loop : offset (γ.trans l) = l * offset γ :=
  (trans_assoc _ _ _).symm

theorem symm_trans_eq_offset : (γ.symm.trans γ' : FundamentalGroup Body (chart outerPoint)) =
    offset γ' * (offset γ)⁻¹ := by
  show _ = (rightArc.symm.trans γ).symm.trans (rightArc.symm.trans γ')
  simp only [symm_trans_eq, symm_symm_eq, trans_assoc, trans_symm_trans]

theorem carried_coreClass (k : ℤ) :
    carried ((show FundamentalGroup Body basePoint from coreClass) ^ k) = curveClass ^ k :=
  rightArc_coreClass k

theorem conj_eq_offset : (γ.symm.trans (δ.trans γ) : FundamentalGroup Body (chart outerPoint)) =
    offset γ * carried δ * (offset γ)⁻¹ := by
  rw [← offset_trans, ← symm_trans_eq_offset]

/-- Loops in the boundary are fixed. -/
theorem loopAction_of_mem_boundary (h : homeoGroup eSurface.orientation (∅ : Set Body))
    (γ : Path (chart outerPoint) (chart outerPoint)) (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary Body) :
    loopAction h (.mk γ : Path.Homotopic.Quotient (chart outerPoint) (chart outerPoint)) =
      (.mk γ : Path.Homotopic.Quotient (chart outerPoint) (chart outerPoint)) := by
  rw [loopAction_apply]
  exact mapClass_eq_self _ γ (fun t => h.2.2.1 _ (hγ t)) _ _

/-- The product of two loops. -/
theorem product_eq_offset : (γ.symm.trans (δ.trans (γ.trans (γ'.symm.trans (δ'.trans γ')))) :
    FundamentalGroup Body (chart outerPoint)) = offset γ' * carried δ' * (offset γ')⁻¹ *
      (offset γ * carried δ * (offset γ)⁻¹) := by
  rw [← conj_eq_offset, ← conj_eq_offset]
  show _ = (γ.symm.trans (δ.trans γ)).trans (γ'.symm.trans (δ'.trans γ'))
  simp only [trans_assoc]

theorem carried_symm : carried δ.symm = (carried δ)⁻¹ := by
  show _ = (rightArc.symm.trans (δ.trans rightArc)).symm
  simp only [carried, symm_trans_eq, symm_symm_eq, trans_assoc]

/-- **The boundary** is a commutator. -/
theorem mapClass_outerLoop : mapClass chartMap chartMap_outer chartMap_outer (.mk outerLoop) =
    seamClass * curveClass * seamClass⁻¹ * curveClass⁻¹ := by
  have hc : carried coreClass = curveClass := curveClass_eq.symm
  rw [mk_outerLoop, mapClass_trans _ _ chartMap_right, mapClass_trans _ _ chartMap_right,
    mapClass_trans _ _ chartMap_outer, mapClass_trans _ _ chartMap_left,
    mapClass_trans _ _ chartMap_left, mapClass_symm, mapClass_symm, mapClass_leftLoop,
    mapClass_rightLoop]
  refine (product_eq_offset (γ := rightArc) (γ' := leftArc)).trans ?_
  rw [offset_rightArc, offset_leftArc, carried_symm, hc, one_mul, inv_one, mul_one]

/-- The commutator is fixed. -/
theorem loopAction_commutator (h : homeoGroup eSurface.orientation (∅ : Set Body)) :
    loopAction h seamClass * loopAction h curveClass * (loopAction h seamClass)⁻¹ *
      (loopAction h curveClass)⁻¹ = seamClass * curveClass * seamClass⁻¹ * curveClass⁻¹ := by
  rw [← map_mul, ← map_inv, ← map_mul, ← map_inv, ← map_mul, ← mapClass_outerLoop]
  refine loopAction_of_mem_boundary h ((outerLoop.map chartMap.continuous).cast chartMap_outer.symm
    chartMap_outer.symm) fun t => image_chart_outer.subset (mem_image_of_mem chart ?_)
  rw [mem_sphere_zero_iff_norm, outerLoop, arc_apply, zero_add, sub_zero, norm_mul,
    Complex.norm_exp_ofReal_mul_I, norm_outer, mul_one]

/-! ### Exponents -/

/-- The loops as integer matrices. -/
theorem exists_modularHom :
    ∃ Φ : FundamentalGroup Body (chart outerPoint) →* Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Φ curveClass = ModularGroup.T ∧ Φ seamClass = ModularGroup.S := by
  obtain ⟨e, h0, h1⟩ := exists_mulEquiv_freeGroup
  refine ⟨(FreeGroup.lift ![ModularGroup.T, ModularGroup.S]).comp e.symm.toMonoidHom, ?_, ?_⟩
  · simp [← h0]
  · simp [← h1]

open ModularGroup Matrix in
theorem coe_conj_zpow (b : ℤ) : ((S * T ^ b * S⁻¹ : SpecialLinearGroup (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -b, 1] := by
  simp [coe_T_zpow, Matrix.adjugate_fin_two]

open ModularGroup Matrix in
theorem coe_conj_zpow' (b : ℤ) : ((S⁻¹ * T ^ b * S : SpecialLinearGroup (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -b, 1] := by
  simp [coe_T_zpow, Matrix.adjugate_fin_two]

open ModularGroup Matrix in
/-- Upper triangular factors beside a lower triangular matrix. -/
theorem coe_zpow_mul_zpow {A : SpecialLinearGroup (Fin 2) ℤ} {b : ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -b, 1]) (a c : ℤ) :
    ((T ^ a * A * T ^ c : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - a * b, (1 - a * b) * c + a; -b, 1 - b * c] := by
  simp [hA, coe_T_zpow, sub_eq_add_neg, add_comm]

open ModularGroup Matrix in
/-- Equal products determine the exponents. -/
theorem eq_of_conj_eq {a b c : ℤ} (h : curveClass ^ a * (seamClass * curveClass ^ b * seamClass⁻¹) *
    curveClass ^ c = seamClass * curveClass * seamClass⁻¹ * curveClass⁻¹) :
    a = 0 ∧ b = 1 ∧ c = -1 := by
  obtain ⟨Φ, hx, hy⟩ := exists_modularHom
  have h' := congrArg Φ h
  simp only [map_mul, map_zpow, map_inv, hx, hy] at h'
  have e : S * T * S⁻¹ * T⁻¹ = T ^ (0 : ℤ) * (S * T ^ (1 : ℤ) * S⁻¹) * T ^ (-1 : ℤ) := by simp
  have := congrArg Subtype.val (h'.trans e)
  rw [coe_zpow_mul_zpow (coe_conj_zpow b), coe_zpow_mul_zpow (coe_conj_zpow 1)] at this
  have h1 := congrFun (congrFun this 0) 0
  have h2 := congrFun (congrFun this 1) 0
  have h3 := congrFun (congrFun this 1) 1
  simp at h1 h2 h3
  subst h2
  simp at h1 h3
  exact ⟨h1, rfl, by linarith⟩

open ModularGroup Matrix in
/-- Equal products determine the exponents. -/
theorem eq_of_conj_eq' {a b c : ℤ}
    (h : curveClass ^ a * (seamClass⁻¹ * curveClass ^ b * seamClass) * curveClass ^ c =
      curveClass * (seamClass⁻¹ * curveClass⁻¹ * seamClass)) :
    a = 1 ∧ b = -1 ∧ c = 0 := by
  obtain ⟨Φ, hx, hy⟩ := exists_modularHom
  have h' := congrArg Φ h
  simp only [map_mul, map_zpow, map_inv, hx, hy] at h'
  have e : T * (S⁻¹ * T⁻¹ * S) = T ^ (1 : ℤ) * (S⁻¹ * T ^ (-1 : ℤ) * S) * T ^ (0 : ℤ) := by simp
  have := congrArg Subtype.val (h'.trans e)
  rw [coe_zpow_mul_zpow (coe_conj_zpow' b), coe_zpow_mul_zpow (coe_conj_zpow' (-1))] at this
  have h1 := congrFun (congrFun this 0) 0
  have h2 := congrFun (congrFun this 1) 0
  have h3 := congrFun (congrFun this 1) 1
  simp at h1 h2 h3
  obtain rfl : b = -1 := by linarith
  exact ⟨by linarith, rfl, h3.resolve_left (by norm_num)⟩

open ModularGroup Matrix in
/-- Powers of the two curves which do not meet. -/
theorem eq_zero_of_conj_eq {a b : ℤ}
    (h : seamClass * curveClass ^ a * seamClass⁻¹ = curveClass ^ b) : a = 0 := by
  obtain ⟨Φ, hx, hy⟩ := exists_modularHom
  have h' := congrArg Φ h
  simp only [map_mul, map_zpow, map_inv, hx, hy] at h'
  have := congrArg Subtype.val h'
  rw [coe_conj_zpow, coe_T_zpow] at this
  simpa using congrFun (congrFun this 1) 0

end AdditionalLemmas.Lego
