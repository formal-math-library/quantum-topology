/-
The first cohomology of a coordinate box of space with a curve across it removed.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.KroneckerOne

/-!
# A box without a curve that crosses it

A box of space with the horizontal coordinates in `(0, 1) × (lo, hi)` and the height in an
interval, minus the curve `x = 1 / 2`, `y = c(t)`, retracts on a small horizontal circle around
the curve.  A class of first cohomology which vanishes on that circle is therefore zero.

## Main definitions and results

* `CGP.curveTube`: the box without the curve.
* `CGP.tubeCircle`: a horizontal circle around the curve at a given height.
* `CGP.eq_zero_of_evalLoop_tubeCircle`: the vanishing.
* `CGP.tubeCircle_homotopic`: circles of two admissible radii are homotopic.
-/

open Set AlgebraicTopology
open scoped Topology

noncomputable section

namespace CGP

/-- The offset from the curve. -/
def tubeOffset (c : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℂ :=
  ((q.1 - 1 / 2 : ℝ) : ℂ) + ((q.2.1 - c q.2.2 : ℝ) : ℂ) * Complex.I

/-- The real part of the offset. -/
theorem tubeOffset_re {c : ℝ → ℝ} (q : ℝ × ℝ × ℝ) : (tubeOffset c q).re = q.1 - 1 / 2 := by
  simp [tubeOffset]

/-- The imaginary part of the offset. -/
theorem tubeOffset_im {c : ℝ → ℝ} (q : ℝ × ℝ × ℝ) : (tubeOffset c q).im = q.2.1 - c q.2.2 := by
  simp [tubeOffset]

/-- The box `(0, 1) × (lo, hi) × (a, b)` without the curve `x = 1 / 2`, `y = c(t)`. -/
def curveTube (c : ℝ → ℝ) (lo hi a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | (q.1 ∈ Ioo 0 1 ∧ q.2.1 ∈ Ioo lo hi ∧ q.2.2 ∈ Ioo a b) ∧ tubeOffset c q ≠ 0}

/-- The horizontal circle of radius `ρ` around the curve at the height `t`. -/
def tubePoint (c : ℝ → ℝ) (ρ t : ℝ) (z : ℂ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ρ * z.re, c t + ρ * z.im, t)

variable {c : ℝ → ℝ} {lo hi a b ρ t₀ : ℝ}

/-- The circle lies in the box without the curve, when it fits in the box. -/
theorem tubePoint_mem (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) {t : ℝ} (ht : t ∈ Ioo a b)
    (hlo : lo + ρ < c t) (hhi : c t + ρ < hi) (z : Circle) :
    tubePoint c ρ t z ∈ curveTube c lo hi a b := by
  have hn : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hre : |(z : ℂ).re| ≤ 1 := hn ▸ Complex.abs_re_le_norm _
  have him : |(z : ℂ).im| ≤ 1 := hn ▸ Complex.abs_im_le_norm _
  rw [abs_le] at hre him
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ht⟩, ?_⟩
  · show 0 < 1 / 2 + ρ * (z : ℂ).re
    nlinarith
  · show 1 / 2 + ρ * (z : ℂ).re < 1
    nlinarith
  · show lo < c t + ρ * (z : ℂ).im
    nlinarith
  · show c t + ρ * (z : ℂ).im < hi
    nlinarith
  · have e : (((1 / 2 + ρ * (z : ℂ).re - 1 / 2 : ℝ)) : ℂ) +
        ((c t + ρ * (z : ℂ).im - c t : ℝ) : ℂ) * Complex.I = (ρ : ℂ) * z := by
      refine Complex.ext ?_ ?_ <;> simp
    show (((1 / 2 + ρ * (z : ℂ).re - 1 / 2 : ℝ)) : ℂ) +
      ((c t + ρ * (z : ℂ).im - c t : ℝ) : ℂ) * Complex.I ≠ 0
    rw [e]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero z)

/-- The horizontal circle as a closed curve in the box without the curve. -/
def tubeCircle (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (ht : t₀ ∈ Ioo a b) (hlo : lo + ρ < c t₀)
    (hhi : c t₀ + ρ < hi) : C(Circle, ↥(curveTube c lo hi a b)) :=
  ⟨fun z => ⟨tubePoint c ρ t₀ z, tubePoint_mem hρ hρ' ht hlo hhi z⟩,
    Continuous.subtype_mk (by unfold tubePoint; fun_prop) _⟩

/-- The offset does not vanish on the box without the curve. -/
theorem tubeOffset_ne_zero (q : ↥(curveTube c lo hi a b)) : tubeOffset c q ≠ 0 :=
  q.2.2

/-- The offset is continuous. -/
theorem continuous_tubeOffset (hc : Continuous c) : Continuous (tubeOffset c) := by
  unfold tubeOffset
  fun_prop

/-- The direction from the curve, a map of the box without the curve to the circle. -/
def tubeDirection (hc : Continuous c) : C(↥(curveTube c lo hi a b), Circle) :=
  Circle.unitVectorMap (fun q : ↥(curveTube c lo hi a b) => tubeOffset c q)
    ((continuous_tubeOffset hc).comp continuous_subtype_val) fun q => tubeOffset_ne_zero q

/-- The direction from the curve is the offset divided by its absolute value. -/
theorem coe_tubeDirection (hc : Continuous c) (q : ↥(curveTube c lo hi a b)) :
    (tubeDirection hc q : ℂ) = tubeOffset c q / (‖tubeOffset c q‖ : ℂ) :=
  Circle.coe_unitVector _ (tubeOffset_ne_zero q)

/-- **The retraction.**  The box without the curve is deformed into a small circle around the
curve: first towards the curve at each height, then along the curve. -/
theorem homotopic_tubeCircle_comp (hc : Continuous c) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (ht : t₀ ∈ Ioo a b) (hfit : ∀ t ∈ Ioo a b, lo + ρ < c t ∧ c t + ρ < hi) :
    (ContinuousMap.id ↥(curveTube c lo hi a b)).Homotopic
      ((tubeCircle hρ hρ' ht (hfit t₀ ht).1 (hfit t₀ ht).2).comp (tubeDirection hc)) := by
  let mid : ↥(curveTube c lo hi a b) → ↥(curveTube c lo hi a b) := fun q => ⟨tubePoint c ρ (q : ℝ × ℝ × ℝ).2.2 (tubeDirection hc q : ℂ),
    tubePoint_mem hρ hρ' q.2.1.2.2 (hfit _ q.2.1.2.2).1 (hfit _ q.2.1.2.2).2 _⟩
  have hdir : Continuous fun q : ↥(curveTube c lo hi a b) => (tubeDirection hc q : ℂ) :=
    continuous_subtype_val.comp (tubeDirection hc).continuous
  have hmid : Continuous mid := by
    refine Continuous.subtype_mk ?_ _
    unfold tubePoint
    fun_prop
  -- the radial stage
  have hpos : ∀ (s : unitInterval) (q : ↥(curveTube c lo hi a b)),
      0 < (1 - (s : ℝ)) + (s : ℝ) * ρ / ‖tubeOffset c q‖ := by
    intro s q
    have hn : 0 < ‖tubeOffset c q‖ := norm_pos_iff.2 (tubeOffset_ne_zero q)
    rcases eq_or_lt_of_le s.2.1 with h | h
    · rw [← h]; simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 s.2.2) (div_pos (mul_pos h hρ) hn)
  let rad : unitInterval × ↥(curveTube c lo hi a b) → ℝ × ℝ × ℝ := fun p =>
    (1 - (p.1 : ℝ)) • (p.2 : ℝ × ℝ × ℝ) + (p.1 : ℝ) • (mid p.2 : ℝ × ℝ × ℝ)
  have hrad : ∀ p, rad p ∈ curveTube c lo hi a b := by
    rintro ⟨s, q⟩
    have hconv : Convex ℝ ({x : ℝ × ℝ × ℝ | x.1 ∈ Ioo 0 1 ∧ x.2.1 ∈ Ioo lo hi ∧
        x.2.2 ∈ Ioo a b}) :=
      (convex_Ioo (0 : ℝ) 1).prod ((convex_Ioo lo hi).prod (convex_Ioo a b))
    refine ⟨hconv q.2.1 (mid q).2.1 (sub_nonneg.2 s.2.2) s.2.1 (by ring), ?_⟩
    show tubeOffset c (rad (s, q)) ≠ 0
    have hh : (rad (s, q)).2.2 = (q : ℝ × ℝ × ℝ).2.2 := by
      simp [rad, mid, tubePoint]
      ring
    have e : tubeOffset c (rad (s, q)) =
        (((1 - (s : ℝ)) + (s : ℝ) * ρ / ‖tubeOffset c q‖ : ℝ) : ℂ) * tubeOffset c q := by
      refine Complex.ext ?_ ?_
      · rw [tubeOffset_re, Complex.re_ofReal_mul, tubeOffset_re]
        simp [rad, mid, tubePoint, coe_tubeDirection, tubeOffset_re]
        ring
      · rw [tubeOffset_im, Complex.im_ofReal_mul, tubeOffset_im, hh]
        simp [rad, mid, tubePoint, coe_tubeDirection, tubeOffset_im]
        ring
    rw [e]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos s q).ne') (tubeOffset_ne_zero q)
  have hF : Continuous rad := by
    have hm : Continuous fun p : unitInterval × ↥(curveTube c lo hi a b) => (mid p.2 : ℝ × ℝ × ℝ) :=
      continuous_subtype_val.comp (hmid.comp continuous_snd)
    fun_prop
  have h1 : (ContinuousMap.id ↥(curveTube c lo hi a b)).Homotopic ⟨mid, hmid⟩ := ⟨
    { toFun := fun p => ⟨rad p, hrad p⟩
      continuous_toFun := hF.subtype_mk _
      map_zero_left := fun q => Subtype.ext (by simp [rad])
      map_one_left := fun q => Subtype.ext (by simp [rad]) }⟩
  -- the stage along the curve
  let height : unitInterval × ↥(curveTube c lo hi a b) → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (p.2 : ℝ × ℝ × ℝ).2.2 + (p.1 : ℝ) * t₀
  have hheight : ∀ p, height p ∈ Ioo a b := fun p =>
    convex_Ioo a b p.2.2.1.2.2 ht (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  have h2 : ContinuousMap.Homotopic (⟨mid, hmid⟩ : C(↥(curveTube c lo hi a b), ↥(curveTube c lo hi a b)))
      ((tubeCircle hρ hρ' ht (hfit t₀ ht).1 (hfit t₀ ht).2).comp (tubeDirection hc)) := ⟨
    { toFun := fun p => ⟨tubePoint c ρ (height p) (tubeDirection hc p.2 : ℂ),
        tubePoint_mem hρ hρ' (hheight p) (hfit _ (hheight p)).1 (hfit _ (hheight p)).2 _⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hd : Continuous fun p : unitInterval × ↥(curveTube c lo hi a b) => (tubeDirection hc p.2 : ℂ) :=
          hdir.comp continuous_snd
        unfold tubePoint
        fun_prop
      map_zero_left := fun q => Subtype.ext (by simp [height, mid])
      map_one_left := fun q => Subtype.ext (by simp [height, tubeCircle]) }⟩
  exact h1.trans h2

variable {A : Type*} [AddCommGroup A]

/-- A class of the circle which vanishes on the loop once around the circle is zero. -/
theorem eq_zero_of_evalLoop_circleLoop (e : singularCohomologyB ℤ Circle A 1)
    (he : singularCohomologyB.evalLoop ℤ A
      (FundamentalGroup.circleLoop (ContinuousMap.id Circle)) e = 0) : e = 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq e
  refine (singularCohomologyOneCircle ℤ A).map_eq_zero_iff.1 ?_
  rw [singularCohomologyOneCircle_mk]
  refine Eq.trans ?_ he
  change (φ : singularCochain Circle A 1) _ = (φ : singularCochain Circle A 1) _
  rw [← SingularSimplex.ofPath_cast (Circle.loop 0 1) (a' := (1 : Circle)) (b' := (1 : Circle))
    (Circle.exp_zero).symm (Circle.exp_zero).symm]
  have e : (Circle.loop 0 1).cast (Circle.exp_zero).symm (Circle.exp_zero).symm =
      FundamentalGroup.circleLoop (ContinuousMap.id Circle) := by
    ext u
    simp [Circle.loop, FundamentalGroup.circleLoop, mul_comm]
  exact congrArg (fun γ : Path (1 : Circle) 1 =>
    (φ : singularCochain Circle A 1) (SingularSimplex.ofPath γ)) e

/-- **A class which vanishes on the circle around the curve is zero.** -/
theorem eq_zero_of_evalLoop_tubeCircle (hc : Continuous c) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (ht : t₀ ∈ Ioo a b) (hfit : ∀ t ∈ Ioo a b, lo + ρ < c t ∧ c t + ρ < hi)
    (e : singularCohomologyB ℤ ↥(curveTube c lo hi a b) A 1)
    (he : singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop
      (tubeCircle hρ hρ' ht (hfit t₀ ht).1 (hfit t₀ ht).2)) e = 0) : e = 0 := by
  have h0 : singularCohomologyB.map ℤ A 1
      (tubeCircle hρ hρ' ht (hfit t₀ ht).1 (hfit t₀ ht).2) e = 0 := by
    refine eq_zero_of_evalLoop_circleLoop _ ?_
    rw [singularCohomologyB.evalLoop_map]
    exact he
  have h1 := LinearMap.congr_fun (singularCohomologyB.map_eq_of_homotopic ℤ A 1
    (homotopic_tubeCircle_comp hc hρ hρ' ht hfit)) e
  rw [singularCohomologyB.map_comp, LinearMap.comp_apply, h0, map_zero,
    singularCohomologyB.map_id, LinearMap.id_apply] at h1
  exact h1

/-- Two circles around the curve at the same height are homotopic. -/
theorem tubeCircle_homotopic {ρ' : ℝ} (hρ : 0 < ρ) (hρh : ρ < 1 / 2) (hρ' : 0 < ρ')
    (hρ'h : ρ' < 1 / 2) (ht : t₀ ∈ Ioo a b) (hlo : lo + ρ < c t₀) (hhi : c t₀ + ρ < hi)
    (hlo' : lo + ρ' < c t₀) (hhi' : c t₀ + ρ' < hi) :
    (tubeCircle hρ hρh ht hlo hhi).Homotopic (tubeCircle hρ' hρ'h ht hlo' hhi') := by
  let r : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * ρ + (s : ℝ) * ρ'
  have hr : ∀ s, r s ∈ Icc (min ρ ρ') (max ρ ρ') := fun s =>
    convex_Icc _ _ ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  have h : ∀ p : unitInterval × Circle, tubePoint c (r p.1) t₀ p.2 ∈ curveTube c lo hi a b := by
    intro p
    have h1 := hr p.1
    refine tubePoint_mem ((lt_min hρ hρ').trans_le h1.1) (h1.2.trans_lt (max_lt hρh hρ'h)) ht
      ?_ ?_ _
    · rcases max_choice ρ ρ' with h2 | h2 <;> linarith [h1.2]
    · rcases max_choice ρ ρ' with h2 | h2 <;> linarith [h1.2]
  exact ⟨
    { toFun := fun p => ⟨tubePoint c (r p.1) t₀ p.2, h p⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        unfold tubePoint
        fun_prop
      map_zero_left := fun z => Subtype.ext (by simp [r, tubeCircle])
      map_one_left := fun z => Subtype.ext (by simp [r, tubeCircle]) }⟩

end CGP
