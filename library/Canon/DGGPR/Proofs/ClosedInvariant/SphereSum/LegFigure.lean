/-
The figures of the coupons with radial legs, element by element.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CouponFigure
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The elements of the figures of a cut

The legs of the figure of a coupon in a ball run along the rays through `(legPlace n j - 1/2, -1,
0)` from the radius `coneRadius (1/4)` to the radius four.  Their directions are along the rays
and their normals on one side of the plane `z = 0`, up to multiples of the rays.  The coupon lies
in that plane, between the radii `coneRadius (1/8)` and `coneRadius (1/4)`.

## Main definitions

* `DGGPR.SphereSum.legRay`: the point of the plane `y = -1` on a leg.

## Main results

* `DGGPR.SphereSum.mem_legFigure_fst_iff`, `mem_capFigure_fst_iff`, `mem_cupFigure_fst_iff`
* `DGGPR.SphereSum.legFigure_snd`, `DGGPR.SphereSum.capFigure_snd`, `cupFigure_snd`
* `DGGPR.SphereSum.coneTime_couponHeight`, `DGGPR.SphereSum.strictMonoOn_coneRadius`
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR.Spanning

noncomputable section

universe v u

namespace DGGPR.SphereSum

/-- The point of the plane `y = -1` on the leg of the end `j` of a row of `n`. -/
def legRay (n : ℕ) (j : Fin n) : ℝ × ℝ × ℝ := (legPlace n j - 1 / 2, -1, 0)

/-- The radius of the cone grows with the distance from the apex. -/
theorem strictMonoOn_coneRadius : StrictMonoOn coneRadius (Ico 0 1) := by
  rintro a ⟨ha, ha'⟩ b ⟨-, hb⟩ hab
  have h1 : 0 < 1 - a ^ 2 := by nlinarith
  have h2 : 0 < 1 - b ^ 2 := by nlinarith
  rw [coneRadius, coneRadius, div_lt_div_iff₀ (Real.sqrt_pos.2 h1) (Real.sqrt_pos.2 h2)]
  calc a * √(1 - b ^ 2) ≤ a * √(1 - a ^ 2) := by
        gcongr
    _ < b * √(1 - a ^ 2) := mul_lt_mul_of_pos_right hab (Real.sqrt_pos.2 h1)

/-- The radius of the cone is positive inside the interval. -/
theorem coneRadius_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < coneRadius t :=
  div_pos ht.1 (Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2]))

/-- The coupon lies inside the unit ball. -/
theorem coneRadius_quarter_lt_one : coneRadius (1 / 4) < 1 := by
  rw [coneRadius, div_lt_one (Real.sqrt_pos.2 (by norm_num))]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Every radius is one of the cone. -/
theorem coneRadius_div_sqrt {R : ℝ} (hR : 0 ≤ R) :
    R / √(1 + R ^ 2) ∈ Ico (0 : ℝ) 1 ∧ coneRadius (R / √(1 + R ^ 2)) = R := by
  have h : 0 < 1 + R ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h
  refine ⟨⟨by positivity, (div_lt_one hs).2 (Real.lt_sqrt_of_sq_lt (by linarith))⟩, ?_⟩
  have e : 1 - (R / √(1 + R ^ 2)) ^ 2 = (1 + R ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  rw [coneRadius, e, Real.sqrt_inv]
  field_simp

/-- The radius of the cone has a positive derivative. -/
private theorem exists_hasDerivAt_coneRadius {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ d, 0 < d ∧ HasDerivAt coneRadius d t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hd := (hasDerivAt_id' t).fun_div (((hasDerivAt_pow 2 t).const_sub 1).sqrt hpos.ne')
    (Real.sqrt_pos.2 hpos).ne'
  refine ⟨_, ?_, hd⟩
  have hs := Real.sqrt_pos.2 hpos
  refine div_pos ?_ (by positivity)
  have h2 : t * (-(2 * t) / (2 * √(1 - t ^ 2))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht.1.le
      (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (by positivity))
  simp only [one_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linarith

variable {C : Type u}

private theorem hasDerivAt_coneTime (out : Bool) (t : ℝ) :
    HasDerivAt (coneTime out) (outward out) t := by
  cases out
  · have h := (hasDerivAt_id' t).const_sub 1
    exact h
  · exact hasDerivAt_id' t

private theorem sqrt_leg_pos (x : ℝ) : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- The cone at the points over a leg. -/
private theorem spaceCone_leg (n : ℕ) (j : Fin n) (out : Bool) (t : ℝ) :
    spaceCone out (legPlace n j, 1 / 2, t) =
      (coneRadius (coneTime out t) / √(1 + (legPlace n j - 1 / 2) ^ 2)) • legRay n j := by
  simp [spaceCone, legRay]

private theorem differentiableAt_spaceCone {out : Bool} {p : ℝ × ℝ × ℝ}
    (hp : coneTime out p.2.2 ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (spaceCone out) p := by
  obtain ⟨d, -, hd⟩ := exists_hasDerivAt_coneRadius hp
  have hl : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => q.2.2) p := by fun_prop
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => coneRadius (coneTime out q.2.2)) p :=
    hd.differentiableAt.comp (f := fun q : ℝ × ℝ × ℝ => coneTime out q.2.2) p
      ((hasDerivAt_coneTime out _).differentiableAt.comp p hl)
  have h2 : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ => √(1 + (q.1 - 1 / 2) ^ 2 + (q.2.1 - 1 / 2) ^ 2)) p :=
    DifferentiableAt.sqrt (by fun_prop) (by positivity)
  have h3 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => coneRadius (coneTime out q.2.2) /
      √(1 + (q.1 - 1 / 2) ^ 2 + (q.2.1 - 1 / 2) ^ 2)) p :=
    DifferentiableAt.fun_mul h1 (h2.inv (Real.sqrt_pos.2 (by positivity)).ne')
  exact h3.fun_smul (by fun_prop)

/-- The differential of the cone at the points of a leg: upwards along the ray, forwards normal to
the plane `z = 0`. -/
private theorem fderiv_spaceCone_leg (n : ℕ) (j : Fin n) (out : Bool) {t : ℝ}
    (ht : coneTime out t ∈ Ioo (0 : ℝ) 1) : ∃ d, 0 < d ∧
      fderiv ℝ (spaceCone out) (legPlace n j, 1 / 2, t) (0, 0, 1) =
        (d * outward out) • legRay n j ∧
      fderiv ℝ (spaceCone out) (legPlace n j, 1 / 2, t) (0, 1, 0) =
        (coneRadius (coneTime out t) / √(1 + (legPlace n j - 1 / 2) ^ 2)) •
          ((0, 0, outward out) : ℝ × ℝ × ℝ) := by
  set a := legPlace n j - 1 / 2 with ha
  have hN := sqrt_leg_pos a
  obtain ⟨d, hd, hR⟩ := exists_hasDerivAt_coneRadius ht
  have hF := differentiableAt_spaceCone (out := out) (p := (legPlace n j, 1 / 2, t)) ht
  refine ⟨d / √(1 + a ^ 2), div_pos hd hN, ?_, ?_⟩
  · refine (hF.hasFDerivAt.hasLineDerivAt ((0, 0, 1) : ℝ × ℝ × ℝ)).unique ?_
    have h1 : HasDerivAt (fun h : ℝ => coneRadius (coneTime out (t + h))) (d * outward out) 0 := by
      have hc : HasDerivAt (fun h : ℝ => coneTime out (t + h)) (outward out) 0 :=
        (hasDerivAt_coneTime out (t + 0)).comp_const_add t 0
      rw [← add_zero t] at hR
      exact hR.comp 0 hc
    have h2 : HasDerivAt (fun h : ℝ => spaceCone out
        (((legPlace n j, 1 / 2, t) : ℝ × ℝ × ℝ) + h • (0, 0, 1)))
        ((d * outward out / √(1 + a ^ 2)) • legRay n j) 0 := by
      refine ((h1.div_const √(1 + a ^ 2)).smul_const (legRay n j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun h => ?_)
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero]
      exact spaceCone_leg n j out (t + h)
    rw [div_mul_eq_mul_div]
    exact h2
  · refine (hF.hasFDerivAt.hasLineDerivAt ((0, 1, 0) : ℝ × ℝ × ℝ)).unique ?_
    set R := coneRadius (coneTime out t)
    have hc : HasDerivAt (fun h : ℝ => R / √(1 + a ^ 2 + h ^ 2)) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) R).fun_div
        (((hasDerivAt_pow 2 (0 : ℝ)).const_add (1 + a ^ 2)).sqrt (by positivity))
        (Real.sqrt_pos.2 (by positivity)).ne').congr_deriv (by simp)
    have hv : HasDerivAt (fun h : ℝ => ((a, -1, outward out * h) : ℝ × ℝ × ℝ))
        ((0 : ℝ), (0 : ℝ), outward out) 0 :=
      (hasDerivAt_const (0 : ℝ) a).prodMk ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).prodMk
        (((hasDerivAt_id' (0 : ℝ)).const_mul (outward out)).congr_deriv (mul_one _)))
    have h := (hc.smul hv).congr_deriv (show _ = (R / √(1 + a ^ 2)) •
      ((0, 0, outward out) : ℝ × ℝ × ℝ) by simp)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
    simp [spaceCone, R, a]

/-- The time of a leg in the cone. -/
private theorem coneTime_legHeight (out : Bool) (s : ℝ) :
    coneTime out (legHeight out s) = if out then 1 / 4 + 3 / 4 * s else 1 - 3 / 4 * s := by
  cases out <;> simp [coneTime, legHeight]

/-- The time of the coupon in the cone: from `1/8` to the base `1/4` at the legs. -/
theorem coneTime_couponHeight (out : Bool) (q : ℝ) :
    coneTime out (couponHeight out q) = if out then 1 / 8 + q / 8 else 1 / 4 - q / 8 := by
  cases out <;> simp [coneTime, couponHeight]
  ring

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {row : List (C × Bool)}
  {hrow : row ≠ []} {out : Bool}
  {φ : (if false = out then rowObj row else 𝟙_ C) ⟶ (if true = out then rowObj row else 𝟙_ C)}

/-- **The legs of the figure.** -/
theorem mem_legFigure_fst_iff (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (legFigure row hrow out φ).1 ↔
      ∃ (j : Fin row.length) (s ρ a l : ℝ), 0 < ρ ∧ 0 < a ∧
        s * √(1 + (legPlace row.length j - 1 / 2) ^ 2) ∈ Icc (coneRadius (1 / 4)) 4 ∧
        z = (s • legRay row.length j,
          (outward out * outward (row.get j).2 * ρ) • legRay row.length j,
          (-outward out * a) • ((0, 0, 1) : ℝ × ℝ × ℝ) + l • legRay row.length j,
          (row.get j).1) := by
  have ho : outward out * outward out = 1 := by cases out <;> simp [outward]
  have hball : ∀ j (R : ℝ), 0 ≤ R →
      ((R / √(1 + (legPlace row.length j - 1 / 2) ^ 2)) • legRay row.length j ∈ spaceBall 4 ↔
        R ≤ 4) := fun j R hR => by
    set x := legPlace row.length j - 1 / 2 with hx
    have hN := sqrt_leg_pos x
    have e : sqRadius ((R / √(1 + x ^ 2)) • legRay row.length j) = R ^ 2 := by
      have hq := Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)
      simp only [sqRadius, legRay, ← hx, Prod.smul_mk, smul_eq_mul]
      field_simp
      nlinarith
    show sqRadius _ ≤ 4 ^ 2 ↔ _
    rw [e, sq_le_sq₀ hR (by norm_num)]
  constructor
  · rintro ⟨w, ⟨⟨(j : Fin row.length), s, hs, a, ha, b, hb, c, rfl⟩, hcube, hw⟩, rfl⟩
    change legStrand row out j s ∈ openCube at hcube
    change spaceCone out (legStrand row out j s) ∈ spaceBall 4 at hw
    set t := legHeight out s with ht
    have hct : coneTime out t ∈ Ico (1 / 4 : ℝ) 1 := by
      obtain ⟨-, h1, h2⟩ := hcube
      change (0 : ℝ) < t at h1
      change t < 1 at h2
      rw [ht, coneTime_legHeight]
      cases out <;> simp [legHeight, ht] at h1 h2 ⊢ <;> constructor <;> linarith [hs.1, hs.2]
    obtain ⟨d, hd, hu, hy⟩ := fderiv_spaceCone_leg row.length j out
      (t := t) ⟨by linarith [hct.1], hct.2⟩
    rw [show legStrand row out j s = (legPlace row.length j, 1 / 2, t) from rfl,
      spaceCone_leg row.length j] at hw
    set N := √(1 + (legPlace row.length j - 1 / 2) ^ 2)
    set R := coneRadius (coneTime out t)
    have hN : 0 < N := sqrt_leg_pos _
    have hR : 0 < R := coneRadius_pos ⟨by linarith [hct.1], hct.2⟩
    refine ⟨j, R / N, a * (3 / 4) * d, b * (R / N), c * (3 / 4) * (d * outward out),
      by positivity, by positivity, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hN.ne']
      exact ⟨strictMonoOn_coneRadius.monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hct.1], hct.2⟩ hct.1, (hball j R hR.le).1 hw⟩
    · show (spaceCone out (legStrand row out j s),
        fderiv ℝ (spaceCone out) (legStrand row out j s)
          ((a * outward (row.get j).2) • deriv (legStrand row out j) s),
        fderiv ℝ (spaceCone out) (legStrand row out j s)
          (b • ((0, -1, 0) : ℝ × ℝ × ℝ) + c • deriv (legStrand row out j) s), (row.get j).1) = _
      rw [deriv_legStrand, show legStrand row out j s = (legPlace row.length j, 1 / 2, t) from rfl,
        spaceCone_leg row.length j,
        show ((0, 0, 3 / 4) : ℝ × ℝ × ℝ) = (3 / 4 : ℝ) • (0, 0, 1) by simp,
        show ((0, -1, 0) : ℝ × ℝ × ℝ) = (-1 : ℝ) • (0, 1, 0) by simp]
      simp only [map_add, map_smul, hu, hy]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
        simp [legRay] <;> ring_nf <;> trivial
  · rintro ⟨j, s, ρ, a, l, hρ, ha, ⟨h1, h2⟩, rfl⟩
    set N := √(1 + (legPlace row.length j - 1 / 2) ^ 2) with hNdef
    have hN : 0 < N := sqrt_leg_pos _
    have hR0 : 0 < s * N := (coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le h1
    obtain ⟨htR, htR'⟩ := coneRadius_div_sqrt hR0.le
    set τ := s * N / √(1 + (s * N) ^ 2)
    have hτ : 1 / 4 ≤ τ := le_of_not_gt fun hlt => by
      have := strictMonoOn_coneRadius htR ⟨by norm_num, by norm_num⟩ hlt
      linarith
    set σ : ℝ := if out then 4 / 3 * (τ - 1 / 4) else 4 / 3 * (1 - τ) with hσ
    have hσm : σ ∈ Icc (0 : ℝ) 1 := by
      cases out <;> simp [hσ] <;> constructor <;> linarith [htR.2]
    set t := legHeight out σ with ht
    have hct : coneTime out t = τ := by
      rw [ht, coneTime_legHeight]
      cases out <;> simp [hσ] <;> ring
    obtain ⟨d, hd, hu, hy⟩ := fderiv_spaceCone_leg row.length j out
      (t := t) ⟨by rw [hct]; linarith, hct.symm ▸ htR.2⟩
    rw [hct, htR', ← hNdef, mul_div_assoc, div_self hN.ne', mul_one] at hy
    have hp : spaceCone out (legPlace row.length j, 1 / 2, t) = s • legRay row.length j := by
      rw [spaceCone_leg, hct, htR', ← hNdef, mul_div_assoc, div_self hN.ne', mul_one]
    have hs0 : 0 < s := pos_of_mul_pos_left hR0 hN.le
    refine ⟨(legStrand row out j σ,
      ((4 * ρ / (3 * d)) * outward (row.get j).2) • deriv (legStrand row out j) σ,
      (a / s) • ((0, -1, 0) : ℝ × ℝ × ℝ) +
        (4 * l * outward out / (3 * d)) • deriv (legStrand row out j) σ, (row.get j).1),
      ⟨⟨j, σ, hσm, _, by positivity, _, div_pos ha hs0, _, rfl⟩, ?_, ?_⟩, ?_⟩
    · refine ⟨⟨legPlace_mem_Ioo _ j, by norm_num [legStrand], by norm_num [legStrand]⟩, ?_⟩
      show t ∈ Ioo (0 : ℝ) 1
      cases out <;> simp [coneTime] at hct <;> constructor <;> linarith [htR.2]
    · show spaceCone out (legPlace row.length j, 1 / 2, t) ∈ spaceBall 4
      rw [hp, show s = s * N / N from (mul_div_cancel_right₀ s hN.ne').symm]
      exact (hball j _ hR0.le).2 h2
    · show (spaceCone out (legPlace row.length j, 1 / 2, t), fderiv ℝ (spaceCone out)
          (legPlace row.length j, 1 / 2, t) _, fderiv ℝ (spaceCone out)
          (legPlace row.length j, 1 / 2, t) _, (row.get j).1) = _
      rw [deriv_legStrand, hp,
        show ((0, 0, 3 / 4) : ℝ × ℝ × ℝ) = (3 / 4 : ℝ) • (0, 0, 1) by simp,
        show ((0, -1, 0) : ℝ × ℝ × ℝ) = (-1 : ℝ) • (0, 1, 0) by simp]
      simp only [map_add, map_smul, hu, hy]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
        cases out <;> simp [legRay, outward] <;> field_simp <;> trivial

/-- **The coupon of the figure.** -/
theorem legFigure_snd :
    (legFigure row hrow out φ).2 =
      {((fun q : unitSquare => (coneRadius (coneTime out (couponHeight out q.1.2)) /
          √(1 + (couponMargin row.length +
            q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2) ^ 2)) •
        ((couponMargin row.length + q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2, -1, 0) :
          ℝ × ℝ × ℝ)), Arrow.mk φ)} := by
  show (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (spaceCone out ∘ w.1, w.2)) '' range _ = _
  rw [← range_comp]
  refine (range_eq_singleton_iff (ι := Fin 1)).2 fun c =>
    Prod.ext (funext fun q => ?_) (arrow_legColouring φ c)
  simp [spaceCone, legDrawing, couponSquare]

/-- The legs of the figure at the incoming end: they point inwards when the end points up. -/
theorem mem_capFigure_fst_iff (f : rowObj row ⟶ 𝟙_ C)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (capFigure row hrow f).1 ↔
      ∃ (j : Fin row.length) (s ρ a l : ℝ), 0 < ρ ∧ 0 < a ∧
        s * √(1 + (legPlace row.length j - 1 / 2) ^ 2) ∈ Icc (coneRadius (1 / 4)) 4 ∧
        z = (s • legRay row.length j, (-(outward (row.get j).2 * ρ)) • legRay row.length j,
          a • ((0, 0, 1) : ℝ × ℝ × ℝ) + l • legRay row.length j, (row.get j).1) := by
  rw [capFigure, mem_legFigure_fst_iff]
  simp only [show outward false = -1 from rfl, neg_neg, one_mul, neg_mul]

/-- The legs of the figure at the outgoing end: they point outwards when the end points up. -/
theorem mem_cupFigure_fst_iff (g : 𝟙_ C ⟶ rowObj row)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (cupFigure row hrow g).1 ↔
      ∃ (j : Fin row.length) (s ρ a l : ℝ), 0 < ρ ∧ 0 < a ∧
        s * √(1 + (legPlace row.length j - 1 / 2) ^ 2) ∈ Icc (coneRadius (1 / 4)) 4 ∧
        z = (s • legRay row.length j, (outward (row.get j).2 * ρ) • legRay row.length j,
          (-a) • ((0, 0, 1) : ℝ × ℝ × ℝ) + l • legRay row.length j, (row.get j).1) := by
  rw [cupFigure, mem_legFigure_fst_iff]
  simp only [show outward true = 1 from rfl, one_mul, neg_mul]

/-- The coupon at the incoming end. -/
theorem capFigure_snd (f : rowObj row ⟶ 𝟙_ C) :
    (capFigure row hrow f).2 =
      {((fun q : unitSquare => (coneRadius (coneTime false (couponHeight false q.1.2)) /
          √(1 + (couponMargin row.length +
            q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2) ^ 2)) •
        ((couponMargin row.length + q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2, -1, 0) :
          ℝ × ℝ × ℝ)), Arrow.mk f)} :=
  legFigure_snd

/-- The coupon at the outgoing end. -/
theorem cupFigure_snd (g : 𝟙_ C ⟶ rowObj row) :
    (cupFigure row hrow g).2 =
      {((fun q : unitSquare => (coneRadius (coneTime true (couponHeight true q.1.2)) /
          √(1 + (couponMargin row.length +
            q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2) ^ 2)) •
        ((couponMargin row.length + q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2, -1, 0) :
          ℝ × ℝ × ℝ)), Arrow.mk g)} :=
  legFigure_snd

end DGGPR.SphereSum

end
