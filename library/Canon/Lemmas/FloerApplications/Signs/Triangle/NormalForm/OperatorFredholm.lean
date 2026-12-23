/-
The normal forms on the triangle are Fredholm.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.OperatorMap
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFramedIndex

/-!
# The normal forms on the triangle are Fredholm

A potential with generic ends has compatible terms in the two charts of the strip without the
origin: cut off at the origin it tends to the ends of the two sides, and read in the coordinate at
the origin and continued by the constant of the middle corner it tends to that constant at both
ends.  So the maps of the charts are Fredholm, and with them the map of the normal form.

## Main definitions

* `FarFloer.Signs.sidePotential`: the term at the origin.

## Main results

* `FarFloer.Signs.isChartCoeff_potential`: the terms are compatible.
* `FarFloer.Signs.isFredholm_triangleModelMap`: the Fredholm property.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Real Topology ENNReal ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A field that converges at an end to a constant is near it far out, uniformly. -/
theorem exists_forall_norm_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : F} {σ : ℤˣ} (h : ConvergesAtEnd f (fun _ => l) σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, 0 ≤ R ∧ ∀ x ∈ strip, R ≤ ((σ : ℤ) : ℝ) * x.2 → ‖f x - l‖ ≤ ε := by
  obtain ⟨δ, hδ, C, R, hC⟩ := h 0
  obtain ⟨R', hR'⟩ := eventually_atTop.1 ((((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul |C|).eventually
      (ge_mem_nhds (by simpa using hε) : Iic ε ∈ 𝓝 (|C| * 0))))
  refine ⟨max (max R R') 0, le_max_right _ _, fun x hx hxR => ?_⟩
  have h0 := hC x hx (((le_max_left _ _).trans (le_max_left _ _)).trans hxR)
  rw [norm_iteratedFDerivWithin_zero] at h0
  have hax : ((σ : ℤ) : ℝ) * x.2 ≤ |x.2| := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  refine h0.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans ?_)
  simpa using hR' |x.2| ((((le_max_right _ _).trans (le_max_left _ _)).trans hxR).trans hax)

/-- An operator of the strip whose term tends uniformly to generic constants is Fredholm. -/
theorem isFredholm_stripOperator_of_limits {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContinuousOn A strip)
    (ha : IsGeneric a) (hb : IsGeneric b)
    (hbot : ∀ ε > 0, ∃ R, ∀ x ∈ strip, x.2 ≤ -R → ‖A x - diagI a‖ ≤ ε)
    (htop : ∀ ε > 0, ∃ R, ∀ x ∈ strip, R ≤ x.2 → ‖A x - diagI b‖ ≤ ε) :
    (∃ B, ∀ x ∈ strip, ‖A x‖ ≤ B) ∧ IsFredholm (Punctured.stripOperator (p := p) A) ∧
      (Punctured.stripOperator (p := p) A).toLinearMap.index =
        ∑ k, ⌊b k / π⌋ - ∑ k, ⌊a k / π⌋ := by
  have hlim : TR.HasEndLimits (fun q : ℝ × ℝ × ℝ => A q.2) (fun _ => diagI b)
      (fun _ => diagI a) := by
    refine ⟨hA.comp continuous_snd.continuousOn fun q hq => hq.2, fun τ _ s _ => ?_,
      fun τ _ s _ => ?_⟩ <;>
      refine (Metric.tendsto_nhds (α := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).2 fun ε hε => ?_
    · obtain ⟨R, hR⟩ := htop (ε / 2) (half_pos hε)
      filter_upwards [Punctured.eventually_end (Ici_mem_atTop R)] with q hq
      rw [dist_eq_norm]
      linarith [hR q.2 ⟨hq.2.1, trivial⟩ hq.2.2]
    · obtain ⟨R, hR⟩ := hbot (ε / 2) (half_pos hε)
      filter_upwards [Punctured.eventually_end (Iic_mem_atBot (-R))] with q hq
      rw [dist_eq_norm]
      linarith [hR q.2 ⟨hq.2.1, trivial⟩ hq.2.2]
  obtain ⟨B, hB⟩ := hlim.exists_bound
  exact ⟨⟨B, fun x hx => hB (0, x) ⟨left_mem_Icc.2 zero_le_one, hx.1, trivial⟩⟩,
    Punctured.isFredholm_index_stripOperator hp hp' (P := fun _ _ => diagI b)
      (M := fun _ _ => diagI a) hlim ha hb (Punctured.constantPath_props hp hp' hb)
      (Punctured.constantPath_props hp hp' ha)⟩

/-- The derivative of the coordinate of the middle corner in the coordinate at the origin. -/
def sideRate (y : ℝ × ℝ) : ℂ :=
  2 / (2 - (halfPlanePoint y)⁻¹)

/-- The potential read in the coordinate at the origin, continued by its limit there. -/
def sidePotential (b : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (y : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  diagI b + endCut Punctured.wide y •
    (conj (sideRate y) • cornerPotential S (holoMap sideCoordinate y) - diagI b)

/-- The potential cut off at the origin. -/
def centrePotential (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mainCut Punctured.core₀ ({0} : Finset ℝ) x • S x

/-- The side rate is near one early on and times the derivative at the middle corner it is the
rate of the coordinate at the origin. -/
theorem sideRate_spec {y : ℝ × ℝ} (hy : y.2 < 0) :
    2 - (halfPlanePoint y)⁻¹ ≠ 0 ∧ ‖sideRate y - 1‖ ≤ Real.exp (π * y.2) ∧
      cornerDerivative (holoMap sideCoordinate y) * sideRate y = Punctured.cornerRate y := by
  set h := halfPlanePoint y with hh
  have hh0 : h ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖h⁻¹‖ = Real.exp (π * y.2) := by
    rw [hh, ← cexp_neg_eq_inv]
    exact Punctured.norm_cexp_neg y
  have hlt : Real.exp (π * y.2) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hden : 1 ≤ ‖2 - h⁻¹‖ := by
    have := norm_sub_norm_le (2 : ℂ) h⁻¹
    rw [Complex.norm_ofNat, hn] at this
    linarith
  have hne : 2 - h⁻¹ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hden)
  refine ⟨hne, ?_, ?_⟩
  · rw [sideRate, ← hh, show 2 / (2 - h⁻¹) - 1 = h⁻¹ / (2 - h⁻¹) by
      rw [div_sub_one hne]; ring_nf, norm_div, hn]
    exact div_le_self (Real.exp_nonneg _) hden
  · set w := equivRealProdCLM.symm y with hw
    have hz : cexp (-(π * I * w)) = h⁻¹ := cexp_neg_eq_inv y
    have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
    have hside : halfPlanePoint (holoMap sideCoordinate y) = 2 * h - 1 := by
      rw [← cornerExp_zero, cornerExp, ofReal_zero, zero_mul, sub_zero, holoMap,
        ContinuousLinearEquiv.symm_apply_apply, sideCoordinate, ← hw, hz, mul_add,
        mul_div_cancel₀ _ hπI, Complex.exp_add, exp_log hne,
        show cexp (π * I * w) = h by
          rw [hh, ← cornerExp_zero, cornerExp, ofReal_zero, zero_mul, sub_zero],
        mul_sub, mul_inv_cancel₀ hh0]
      ring
    have h1 : h - 1 ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e, inv_one, norm_one] at hn
      linarith
    rw [cornerDerivative, hside, sideRate, ← hh, Punctured.cornerRate, ← hw, hz,
      show (2 * h - 1) ^ 2 - 1 = 4 * h * (h - 1) by ring]
    have h2 : (2 : ℂ) * h - 1 ≠ 0 := by
      rw [show 2 * h - 1 = h * (2 - h⁻¹) by field_simp]
      exact mul_ne_zero hh0 hne
    field_simp
    ring

/-- The point of the triangle at a point of the coordinate at the origin. -/
theorem sideCoordinate_mem {y : ℝ × ℝ} (hy : y ∈ strip) (hy0 : y.2 < 0) :
    holoMap sideCoordinate y ∈ strip ∩ {q : ℝ × ℝ | q.2 < 0} :=
  ⟨(sideCoordinate_spec hy hy0).1, lt_of_le_of_lt (sideCoordinate_spec hy hy0).2.1 hy0⟩

/-- The height below which the cutoff at the origin lives is negative. -/
theorem neg_of_exp_le {t : ℝ} (h : Real.exp (2 * π * t) ≤ 2 / 25) : t < 0 := by
  by_contra hlt
  linarith [Real.one_le_exp (show 0 ≤ 2 * π * t by nlinarith [Real.pi_pos, not_lt.1 hlt])]

variable (hS : IsTrianglePotential a b c S)
include hS

/-- The cut potential is continuous and tends to the ends of the two sides. -/
theorem centrePotential_props :
    ContinuousOn (centrePotential S) strip ∧
      (∀ ε > 0, ∃ R, ∀ x ∈ strip, x.2 ≤ -R → ‖centrePotential S x - diagI a‖ ≤ ε) ∧
      ∀ ε > 0, ∃ R, ∀ x ∈ strip, R ≤ x.2 → ‖centrePotential S x - diagI c‖ ≤ ε := by
  have hone : ∀ x : ℝ × ℝ, 1 / 4 < |x.2| →
      mainCut Punctured.core₀ ({0} : Finset ℝ) x = 1 := fun x hx => by
    refine Punctured.mainCut_core₀ fun e he => le_trans (by norm_num) (not_lt.1 fun hlt => ?_ :
      1 / 4 ≤ cornerSize e (equivRealProdCLM.symm x))
    exact absurd (Punctured.abs_le_of_cornerSize_lt (R := 1 / 4)
      (by simp [Finset.mem_singleton.1 he]) hlt) hx.not_ge
  refine ⟨fun x hx => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · by_cases h : cornerSize 0 (equivRealProdCLM.symm x) = 0
    · refine ((continuousAt_const (y := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).congr
        ?_).continuousWithinAt
      filter_upwards [Punctured.mainCut_eventually_eq_zero isSpaced_zero (a := 1 / 512)
        (b := 1 / 256) (by norm_num) (by norm_num) (Finset.mem_singleton_self 0)
        (h.trans_lt (by norm_num))] with z hz
      simp only [centrePotential, Punctured.core₀, hz]
      exact (zero_smul ℝ (S z)).symm
    · have hxT : x ∈ triangleStrip := by
        show x ∈ FloerAnalysis.triangleStrip
        rw [← puncturedStrip_zero]
        exact ⟨hx, fun e he => by rw [Finset.mem_singleton.1 he]; exact h⟩
      have hW : ContinuousWithinAt S strip x :=
        (continuousWithinAt_inter (isOpen_compl_singleton.mem_nhds hxT.2)).1
          (hS.contDiffOn.continuousOn x hxT)
      exact ((contDiff_mainCut (contDiff_profile _ _) _).continuous
        |>.continuousWithinAt).smul hW
  · obtain ⟨R, hR0, hR⟩ := exists_forall_norm_sub_le hS.left hε
    refine ⟨max R 1, fun x hx hxR => ?_⟩
    have h1 := le_max_left R 1
    have h2 := le_max_right R 1
    rw [centrePotential, hone x (by rw [abs_of_neg (by linarith)]; linarith), one_smul]
    exact hR x hx (by simp; linarith)
  · obtain ⟨R, hR0, hR⟩ := exists_forall_norm_sub_le hS.right hε
    refine ⟨max R 1, fun x hx hxR => ?_⟩
    have h1 := le_max_left R 1
    have h2 := le_max_right R 1
    rw [centrePotential, hone x (by rw [abs_of_pos (by linarith)]; linarith), one_smul]
    exact hR x hx (by simp; linarith)

/-- The term at the origin is continuous and tends to the end of the middle corner at both
ends. -/
theorem sidePotential_props :
    ContinuousOn (sidePotential b S) strip ∧
      (∀ ε > 0, ∃ R, ∀ x ∈ strip, x.2 ≤ -R → ‖sidePotential b S x - diagI b‖ ≤ ε) ∧
      ∀ ε > 0, ∃ R, ∀ x ∈ strip, R ≤ x.2 → ‖sidePotential b S x - diagI b‖ ≤ ε := by
  have hoff : ∀ y : ℝ × ℝ, 2 / 25 < Real.exp (2 * π * y.2) →
      sidePotential b S =ᶠ[𝓝 y] fun _ => diagI b := fun y hy => by
    filter_upwards [Punctured.endCut_eventually_eq_zero (a := 5 / 64) (b := 2 / 25) (by norm_num)
      hy] with z hz
    simp only [sidePotential, Punctured.wide, hz]
    exact add_eq_left.2 (zero_smul ℝ (conj (sideRate z) • cornerPotential S
      (holoMap sideCoordinate z) - diagI b))
  refine ⟨fun y hy => ?_, fun ε hε => ?_, fun ε hε => ⟨1, fun x _ hx => ?_⟩⟩
  · by_cases h : 2 / 25 < Real.exp (2 * π * y.2)
    · exact (continuousAt_const.congr (hoff y h).symm).continuousWithinAt
    have hy0 := neg_of_exp_le (not_lt.1 h)
    obtain ⟨-, -, -, k, -, hk⟩ := sideCoordinate_spec hy hy0
    have hne := (sideRate_spec hy0).1
    have hh : ContinuousAt halfPlanePoint y := contDiff_halfPlanePoint.continuous.continuousAt
    have hrate : ContinuousAt (fun z => conj (sideRate z)) y :=
      continuous_conj.continuousAt.comp (continuousAt_const.div
        (continuousAt_const.sub (hh.inv₀ (Complex.exp_ne_zero _))) hne)
    have hP : ContinuousWithinAt (fun z => cornerPotential S (holoMap sideCoordinate z))
      strip y := by
      refine (((contDiffOn_cornerPotential hS.contDiffOn).continuousOn _
        (sideCoordinate_mem hy hy0)).comp hk.continuousAt.continuousWithinAt
          fun z (hz : z ∈ strip ∩ {z : ℝ × ℝ | z.2 < 0}) =>
            sideCoordinate_mem hz.1 hz.2).mono_of_mem_nhdsWithin ?_
      exact inter_mem_nhdsWithin _
        ((isOpen_lt continuous_snd continuous_const).mem_nhds (show y.2 < 0 from hy0))
    exact continuousWithinAt_const.add
      (((contDiff_endCut (contDiff_profile _ _)).continuous
        |>.continuousWithinAt).smul
        ((hrate.continuousWithinAt.smul hP).sub continuousWithinAt_const))
  · obtain ⟨R, hR0, hR⟩ := exists_forall_norm_sub_le hS.corner (ε := ε / 4) (by positivity)
    obtain ⟨R', hR'⟩ := eventually_atBot.1 ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot Real.pi_pos)).eventually (ge_mem_nhds
        (show 0 < min 1 (ε / (2 * (‖diagI b‖ + 1))) by positivity)))
    refine ⟨max R (max 1 (-R')), fun x hx hxR => ?_⟩
    have h1 := le_max_left R (max 1 (-R'))
    have h2 := (le_max_left 1 (-R')).trans (le_max_right R _)
    have h3 := (le_max_right 1 (-R')).trans (le_max_right R _)
    have hx0 : x.2 < 0 := by linarith
    obtain ⟨hq, hle, -⟩ := sideCoordinate_spec hx hx0
    have hP := hR _ hq (by simp; linarith)
    have he : ‖sideRate x - 1‖ ≤ min 1 (ε / (2 * (‖diagI b‖ + 1))) :=
      (sideRate_spec hx0).2.1.trans (by simpa using hR' x.2 (by linarith))
    set P := cornerPotential S (holoMap sideCoordinate x)
    rw [sidePotential, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      show |endCut Punctured.wide x| = endCut Punctured.wide x from
        abs_of_nonneg (profile_mem_Icc _ _ _).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (profile_mem_Icc _ _ _).2).trans ?_
    rw [show conj (sideRate x) • P - diagI b =
      conj (sideRate x) • (P - diagI b) + (conj (sideRate x) - 1) • diagI b by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, RCLike.norm_conj, ← map_one (starRingEnd ℂ), ← map_sub,
      RCLike.norm_conj]
    have hr : ‖sideRate x‖ ≤ 2 := by
      have := norm_sub_norm_le (sideRate x) 1
      rw [norm_one] at this
      linarith [he.trans (min_le_left _ _)]
    calc ‖sideRate x‖ * ‖P - diagI b‖ + ‖sideRate x - 1‖ * ‖diagI b‖
        ≤ 2 * (ε / 4) + ε / (2 * (‖diagI b‖ + 1)) * (‖diagI b‖ + 1) := by
          gcongr
          · exact he.trans (min_le_right _ _)
          · linarith
      _ = ε := by
          field_simp
          ring
  · rw [(hoff x (lt_of_lt_of_le (by norm_num) (Real.one_le_exp (by
      nlinarith [Real.pi_pos])))).eq_of_nhds, sub_self, norm_zero]
    exact hε.le

/-- **The terms are compatible.** -/
theorem isChartCoeff_potential (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) :
    Punctured.IsChartCoeff ({0} : Finset ℝ) (fun x => Punctured.scale ({0} : Finset ℝ) x • S x)
      (centrePotential S) (fun _ => sidePotential b S) where
  term := hS.isPuncturedTerm
  continuousOn_main := (centrePotential_props hS).1
  bounded_main := (isFredholm_stripOperator_of_limits two_lt_four four_ne_top
    (centrePotential_props hS).1 ha hc (centrePotential_props hS).2.1
    (centrePotential_props hS).2.2).1
  continuousOn_corner _ := (sidePotential_props hS).1
  bounded_corner _ := (isFredholm_stripOperator_of_limits two_lt_four four_ne_top
    (sidePotential_props hS).1 hb hb (sidePotential_props hS).2.1
    (sidePotential_props hS).2.2).1
  main_eq x _ hfar := by
    rw [centrePotential, Punctured.mainCut_core₀ hfar, one_smul, smul_smul, mul_comm,
      (Punctured.scale_spec _ x).2.2, one_smul]
  corner_eq e y hy h := by
    obtain ⟨e, he⟩ := e
    obtain rfl := Finset.mem_singleton.1 he
    have hy0 := neg_of_exp_le (h.trans (by norm_num))
    obtain ⟨-, hle, hcp, -⟩ := sideCoordinate_spec (interior_subset hy) hy0
    refine ContinuousLinearMap.ext fun v => ?_
    rw [sidePotential, show endCut Punctured.wide y = 1 from
      profile_of_le (by norm_num) h, one_smul, add_sub_cancel,
      Punctured.deriv_cornerInv_eq_cornerRate hy, ← (sideRate_spec hy0).2.2, ← hcp]
    have hs : (Punctured.scale ({0} : Finset ℝ) (cornerPoint (holoMap sideCoordinate y)) : ℂ) *
        Punctured.unscale ({0} : Finset ℝ) (cornerPoint (holoMap sideCoordinate y)) = 1 := by
      exact_mod_cast (Punctured.scale_spec _ _).2.2
    simp only [smul_apply, cornerPotential, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply,
      ← Complex.coe_smul, smul_smul, map_mul]
    congr 1
    linear_combination
      -(conj (cornerDerivative (holoMap sideCoordinate y)) * conj (sideRate y)) * hs

/-- **The normal forms are Fredholm.** -/
theorem isFredholm_triangleModelMap (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) :
    IsFredholm (triangleModelMap d S) := by
  rw [triangleModelMap_eq hS.isPuncturedTerm]
  exact Punctured.isFredholm_puncturedOperator two_lt_four four_ne_top isSpaced_zero
    (isChartCoeff_potential hS ha hb hc)
    (isFredholm_stripOperator_of_limits two_lt_four four_ne_top
      (centrePotential_props hS).1 ha hc (centrePotential_props hS).2.1
      (centrePotential_props hS).2.2).2.1
    fun _ => (isFredholm_stripOperator_of_limits two_lt_four four_ne_top
      (sidePotential_props hS).1 hb hb (sidePotential_props hS).2.1
      (sidePotential_props hS).2.2).2.1

end FarFloer.Signs
