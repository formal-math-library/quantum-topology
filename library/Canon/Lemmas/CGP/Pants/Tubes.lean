/-
The tubes of the pants in space, around its three ribbons on the first axis.
-/
import Canon.Lemmas.CGP.UnitBall.Tube

/-!
# The tubes of the pants in space

The pants of space is the closed ball of radius `4` minus the open unit balls around
`(-2, 0, 0)` and `(2, 0, 0)`.  Its three ribbons lie on the first axis: two of them join an
inner sphere to the outer sphere, and one joins the two inner spheres.  Each of them has a tube
around it which is radial near the spheres, as the collars of the pants are.

## Main definitions

* `CGP.Pants.lineTube`, `CGP.Pants.lineTubeR`: the tubes around the segments from `(-3, 0, 0)`
  to `(-4, 0, 0)` and from `(3, 0, 0)` to `(4, 0, 0)`, on the domain `CGP.Pants.lineDomain`.
* `CGP.Pants.segTube`: the tube around the segment from `(1, 0, 0)` to `(-1, 0, 0)`, on the
  domain `CGP.UnitBall.tubeDomain`.
* `CGP.Pants.capChart`: the chart of the cap, from the tube `CGP.Pants.capNhd` of the cap in the
  cube onto the tube around the middle segment.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set

noncomputable section

namespace CGP.Pants

open CGP.UnitBall

/-! ### The straight tubes between an inner sphere and the outer sphere -/

/-- The profile which moves the centre of the tube from an inner sphere to the origin: `0`
for `z ≤ 1/4`, `1` for `z ≥ 3/4`. -/
def lineStep (z : ℝ) : ℝ :=
  smoothStep (1 / 4) (3 / 4) z

/-- The domain of the straight tubes: points `(ξ, η, z)` with `ξ² + η² < 1/256` and
`0 < z < 1`. -/
def lineDomain : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 < (1 / 16) ^ 2 ∧ 0 < p.2.2 ∧ p.2.2 < 1}

/-- The straight tube around the segment from `(-3, 0, 0)` to `(-4, 0, 0)`: the point
`c z + ρ z • (-√(1 - ξ² - η²), η, ξ)` with the centre `c z = (-2 + 2 lineStep z, 0, 0)` and
the radius `ρ z = 1 + z + 2 lineStep z`.  It is radial around `(-2, 0, 0)` for `z ≤ 1/4` and
around the origin for `z ≥ 3/4`. -/
def lineTube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-2 + 2 * lineStep p.2.2 -
      (1 + p.2.2 + 2 * lineStep p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2),
    (1 + p.2.2 + 2 * lineStep p.2.2) * p.2.1, (1 + p.2.2 + 2 * lineStep p.2.2) * p.1)

/-- The straight tube around the segment from `(3, 0, 0)` to `(4, 0, 0)`: the mirror image of
`lineTube`. -/
def lineTubeR (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(lineTube (-p.1, p.2.1, p.2.2)).1, (lineTube (-p.1, p.2.1, p.2.2)).2.1,
    (lineTube (-p.1, p.2.1, p.2.2)).2.2)

/-- The profile `lineStep` is smooth. -/
theorem contDiff_lineStep : ContDiff ℝ ∞ lineStep :=
  contDiff_smoothStep _ _

/-- The profile `lineStep` vanishes up to `1/4`. -/
theorem lineStep_of_le {z : ℝ} (h : z ≤ 1 / 4) : lineStep z = 0 :=
  smoothStep_of_le (by norm_num) h

/-- The profile `lineStep` is `1` from `3/4` on. -/
theorem lineStep_of_ge {z : ℝ} (h : 3 / 4 ≤ z) : lineStep z = 1 :=
  smoothStep_of_ge (by norm_num) h

/-- The profile `lineStep` is nonnegative. -/
theorem lineStep_nonneg (z : ℝ) : 0 ≤ lineStep z :=
  smoothStep_nonneg _ _ _

/-- The profile `lineStep` is at most `1`. -/
theorem lineStep_le_one (z : ℝ) : lineStep z ≤ 1 :=
  smoothStep_le_one _ _ _

/-- The profile `lineStep` is nondecreasing. -/
theorem monotone_lineStep : Monotone lineStep :=
  monotone_smoothStep (by norm_num)

/-- The derivative of the profile `lineStep` is nonnegative. -/
theorem deriv_lineStep_nonneg (z : ℝ) : 0 ≤ deriv lineStep z :=
  monotone_lineStep.deriv_nonneg

/-- On the domain of the straight tubes the quantity under the square root is positive. -/
theorem one_sub_sq_sub_sq_pos_of_mem_lineDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ lineDomain) :
    0 < 1 - p.1 ^ 2 - p.2.1 ^ 2 := by
  have h : p.1 ^ 2 + p.2.1 ^ 2 < (1 / 16) ^ 2 := hp.1
  norm_num at h
  linarith

/-- The square root in the straight tubes is at most `1`. -/
theorem sqrt_one_sub_sq_sub_sq_le_one (p : ℝ × ℝ × ℝ) :
    Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) ≤ 1 :=
  Real.sqrt_le_one.2 (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])

/-- On the domain of the straight tubes the square root is more than `255/256`. -/
theorem lt_sqrt_of_mem_lineDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ lineDomain) :
    255 / 256 < Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) := by
  have h : p.1 ^ 2 + p.2.1 ^ 2 < (1 / 16) ^ 2 := hp.1
  refine (Real.lt_sqrt (by norm_num)).2 ?_
  norm_num at h ⊢
  linarith

/-- The radius of the straight tubes is positive at positive heights. -/
theorem lineRadius_pos {z : ℝ} (hz : 0 < z) : 0 < 1 + z + 2 * lineStep z := by
  have := lineStep_nonneg z
  linarith

/-- The domain of the straight tubes is open. -/
theorem isOpen_lineDomain : IsOpen lineDomain := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))

/-- The left straight tube is smooth on its domain. -/
theorem contDiffOn_lineTube : ContDiffOn ℝ ∞ lineTube lineDomain := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => lineStep p.2.2 := contDiff_lineStep.comp h3
  have hρ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 + p.2.2 + 2 * lineStep p.2.2 :=
    (contDiff_const.add h3).add (contDiff_const.mul hs)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => -2 + 2 * lineStep p.2.2 :=
    contDiff_const.add (contDiff_const.mul hs)
  have hr : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2)) lineDomain :=
    ((contDiff_const.sub (h1.pow 2)).sub (h2.pow 2)).contDiffOn.sqrt
      fun p hp => (one_sub_sq_sub_sq_pos_of_mem_lineDomain hp).ne'
  exact (hc.contDiffOn.sub (hρ.contDiffOn.mul hr)).prodMk
    ((hρ.mul h2).contDiffOn.prodMk (hρ.mul h1).contDiffOn)

/-- Two points of the domain with the same image under `lineTube` cannot have
`p.2.2 < q.2.2`: the radius grows faster than the centre moves. -/
theorem snd_snd_le_of_lineTube_eq {p q : ℝ × ℝ × ℝ} (hp : p ∈ lineDomain)
    (hq : q ∈ lineDomain) (h : lineTube p = lineTube q) (hpq : p.2.2 ≤ q.2.2) :
    q.2.2 ≤ p.2.2 := by
  have hsp := Real.sq_sqrt (one_sub_sq_sub_sq_pos_of_mem_lineDomain hp).le
  have hsq := Real.sq_sqrt (one_sub_sq_sub_sq_pos_of_mem_lineDomain hq).le
  have hwp1 := sqrt_one_sub_sq_sub_sq_le_one p
  have hwq1 := sqrt_one_sub_sq_sub_sq_le_one q
  have hwp0 := Real.sqrt_pos.2 (one_sub_sq_sub_sq_pos_of_mem_lineDomain hp)
  have hwq0 := Real.sqrt_pos.2 (one_sub_sq_sub_sq_pos_of_mem_lineDomain hq)
  have hL : lineStep p.2.2 ≤ lineStep q.2.2 := monotone_lineStep hpq
  have hρp := lineRadius_pos hp.2.1
  have hρq := lineRadius_pos hq.2.1
  have h1 : -2 + 2 * lineStep p.2.2 -
        (1 + p.2.2 + 2 * lineStep p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) =
      -2 + 2 * lineStep q.2.2 -
        (1 + q.2.2 + 2 * lineStep q.2.2) * Real.sqrt (1 - q.1 ^ 2 - q.2.1 ^ 2) :=
    congrArg Prod.fst h
  have h2 : (1 + p.2.2 + 2 * lineStep p.2.2) * p.2.1 =
      (1 + q.2.2 + 2 * lineStep q.2.2) * q.2.1 := congrArg (fun x => x.2.1) h
  have h3 : (1 + p.2.2 + 2 * lineStep p.2.2) * p.1 =
      (1 + q.2.2 + 2 * lineStep q.2.2) * q.1 := congrArg (fun x => x.2.2) h
  obtain ⟨ρp, hρpe⟩ : ∃ ρp, ρp = 1 + p.2.2 + 2 * lineStep p.2.2 := ⟨_, rfl⟩
  obtain ⟨ρq, hρqe⟩ : ∃ ρq, ρq = 1 + q.2.2 + 2 * lineStep q.2.2 := ⟨_, rfl⟩
  obtain ⟨wp, hwpe⟩ : ∃ wp, wp = Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) := ⟨_, rfl⟩
  obtain ⟨wq, hwqe⟩ : ∃ wq, wq = Real.sqrt (1 - q.1 ^ 2 - q.2.1 ^ 2) := ⟨_, rfl⟩
  rw [← hρpe, ← hρqe, ← hwpe, ← hwqe] at h1
  rw [← hρpe, ← hρqe] at h2 h3
  rw [← hwpe] at hsp hwp1 hwp0
  rw [← hwqe] at hsq hwq1 hwq0
  rw [← hρpe] at hρp
  rw [← hρqe] at hρq
  have ep : (ρp * wp) ^ 2 = ρp ^ 2 - (ρp * p.1) ^ 2 - (ρp * p.2.1) ^ 2 := by
    rw [mul_pow, hsp]
    ring
  have eq : (ρq * wq) ^ 2 = ρq ^ 2 - (ρq * q.1) ^ 2 - (ρq * q.2.1) ^ 2 := by
    rw [mul_pow, hsq]
    ring
  have hprod : (ρq * wq - ρp * wp) * (ρq * wq + ρp * wp) = (ρq - ρp) * (ρq + ρp) := by
    have e : (ρq * wq) ^ 2 - (ρp * wp) ^ 2 = ρq ^ 2 - ρp ^ 2 := by
      rw [ep, eq, h2, h3]
      ring
    linear_combination e
  have hD : ρq - ρp = (q.2.2 - p.2.2) + (ρq * wq - ρp * wp) := by
    rw [hρpe, hρqe] at h1 ⊢
    linarith
  have hS : ρq * wq + ρp * wp ≤ ρq + ρp := by nlinarith
  have hSpos : 0 < ρq * wq + ρp * wp := by positivity
  by_contra hlt
  rw [not_le] at hlt
  have hge : 0 ≤ ρq - ρp := by
    rw [hρpe, hρqe]
    linarith
  have h4 : (ρq - ρp) * (ρq * wq + ρp * wp) ≤ (ρq - ρp) * (ρq + ρp) :=
    mul_le_mul_of_nonneg_left hS hge
  have h5 : 0 < (q.2.2 - p.2.2) * (ρq * wq + ρp * wp) := mul_pos (by linarith) hSpos
  have h6 : (ρq - ρp) * (ρq * wq + ρp * wp) =
      (q.2.2 - p.2.2) * (ρq * wq + ρp * wp) +
        (ρq * wq - ρp * wp) * (ρq * wq + ρp * wp) := by
    rw [hD]
    ring
  linarith

/-- The left straight tube is injective on its domain. -/
theorem injOn_lineTube : InjOn lineTube lineDomain := by
  intro p hp q hq h
  have hz : p.2.2 = q.2.2 := by
    rcases le_total p.2.2 q.2.2 with hpq | hpq
    · exact le_antisymm hpq (snd_snd_le_of_lineTube_eq hp hq h hpq)
    · exact le_antisymm (snd_snd_le_of_lineTube_eq hq hp h.symm hpq) hpq
  have hρ := lineRadius_pos hp.2.1
  have h2 : (1 + p.2.2 + 2 * lineStep p.2.2) * p.2.1 =
      (1 + q.2.2 + 2 * lineStep q.2.2) * q.2.1 := congrArg (fun x => x.2.1) h
  have h3 : (1 + p.2.2 + 2 * lineStep p.2.2) * p.1 =
      (1 + q.2.2 + 2 * lineStep q.2.2) * q.1 := congrArg (fun x => x.2.2) h
  rw [← hz] at h2 h3
  exact Prod.ext (mul_left_cancel₀ hρ.ne' h3) (Prod.ext (mul_left_cancel₀ hρ.ne' h2) hz)

/-- The straight tube is differentiable at the points `(ξ, η, z)` with `ξ² + η² < 1`. -/
theorem differentiableAt_lineTube {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.1 ^ 2 - p.2.1 ^ 2) :
    DifferentiableAt ℝ lineTube p := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.1) p := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.2) p :=
    differentiableAt_snd.comp p differentiableAt_snd
  have hs : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => lineStep p.2.2) p :=
    (contDiff_lineStep.differentiable (by simp)).differentiableAt.comp p h3
  have hρ : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => 1 + p.2.2 + 2 * lineStep p.2.2) p :=
    ((differentiableAt_const 1).add h3).add ((differentiableAt_const 2).mul hs)
  have hc : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => -2 + 2 * lineStep p.2.2) p :=
    (differentiableAt_const (-2)).add ((differentiableAt_const 2).mul hs)
  have hr : DifferentiableAt ℝ
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2)) p :=
    (((differentiableAt_const 1).sub (h1.pow 2)).sub (h2.pow 2)).sqrt hp.ne'
  exact (hc.sub (hρ.mul hr)).prodMk ((hρ.mul h2).prodMk (hρ.mul h1))

/-- The derivative of `lineTube` along a vector is its derivative along the line. -/
theorem fderiv_lineTube_eq_of_hasDerivAt {p v d : ℝ × ℝ × ℝ}
    (hp : 0 < 1 - p.1 ^ 2 - p.2.1 ^ 2)
    (h : HasDerivAt (fun s : ℝ => lineTube (p + s • v)) d 0) : fderiv ℝ lineTube p v = d := by
  have hf : HasFDerivAt lineTube (fderiv ℝ lineTube p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (differentiableAt_lineTube hp).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hc : HasDerivAt (lineTube ∘ fun s : ℝ => p + s • v) (fderiv ℝ lineTube p v) 0 :=
    hf.comp_hasDerivAt (0 : ℝ) hl
  exact hc.unique h

/-- The derivative of the straight tube in the first direction across the tube. -/
theorem fderiv_lineTube_one {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.1 ^ 2 - p.2.1 ^ 2) :
    fderiv ℝ lineTube p (1, 0, 0) =
      ((1 + p.2.2 + 2 * lineStep p.2.2) * p.1 / Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2), 0,
        1 + p.2.2 + 2 * lineStep p.2.2) := by
  refine fderiv_lineTube_eq_of_hasDerivAt hp ?_
  have hw : Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have ha : HasDerivAt (fun s : ℝ => p.1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add p.1
  have hq : HasDerivAt (fun s : ℝ => 1 - (p.1 + s) ^ 2 - p.2.1 ^ 2) (-(2 * p.1)) 0 := by
    have h := ((ha.pow 2).const_sub 1).sub_const (p.2.1 ^ 2)
    simpa using h
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (1 - (p.1 + s) ^ 2 - p.2.1 ^ 2))
      (-(2 * p.1) / (2 * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2))) 0 := by
    have h := hq.sqrt (by simpa using hp.ne')
    simpa using h
  have h := ((hr.const_mul (1 + p.2.2 + 2 * lineStep p.2.2)).const_sub
      (-2 + 2 * lineStep p.2.2)).prodMk
    ((hasDerivAt_const (0 : ℝ) ((1 + p.2.2 + 2 * lineStep p.2.2) * p.2.1)).prodMk
      (ha.const_mul (1 + p.2.2 + 2 * lineStep p.2.2)))
  convert h using 1
  · funext s
    simp [lineTube]
  · refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show (1 + p.2.2 + 2 * lineStep p.2.2) * p.1 / Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) =
        -((1 + p.2.2 + 2 * lineStep p.2.2) *
          (-(2 * p.1) / (2 * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2))))
      field_simp
    · show 1 + p.2.2 + 2 * lineStep p.2.2 = (1 + p.2.2 + 2 * lineStep p.2.2) * 1
      ring

/-- The derivative of the straight tube in the second direction across the tube. -/
theorem fderiv_lineTube_two {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.1 ^ 2 - p.2.1 ^ 2) :
    fderiv ℝ lineTube p (0, 1, 0) =
      ((1 + p.2.2 + 2 * lineStep p.2.2) * p.2.1 / Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2),
        1 + p.2.2 + 2 * lineStep p.2.2, 0) := by
  refine fderiv_lineTube_eq_of_hasDerivAt hp ?_
  have hw : Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hb : HasDerivAt (fun s : ℝ => p.2.1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add p.2.1
  have hq : HasDerivAt (fun s : ℝ => 1 - p.1 ^ 2 - (p.2.1 + s) ^ 2) (-(2 * p.2.1)) 0 := by
    have h := (hb.pow 2).const_sub (1 - p.1 ^ 2)
    simpa using h
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (1 - p.1 ^ 2 - (p.2.1 + s) ^ 2))
      (-(2 * p.2.1) / (2 * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2))) 0 := by
    have h := hq.sqrt (by simpa using hp.ne')
    simpa using h
  have h := ((hr.const_mul (1 + p.2.2 + 2 * lineStep p.2.2)).const_sub
      (-2 + 2 * lineStep p.2.2)).prodMk
    ((hb.const_mul (1 + p.2.2 + 2 * lineStep p.2.2)).prodMk
      (hasDerivAt_const (0 : ℝ) ((1 + p.2.2 + 2 * lineStep p.2.2) * p.1)))
  convert h using 1
  · funext s
    simp [lineTube]
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show (1 + p.2.2 + 2 * lineStep p.2.2) * p.2.1 / Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) =
        -((1 + p.2.2 + 2 * lineStep p.2.2) *
          (-(2 * p.2.1) / (2 * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2))))
      field_simp
    · show 1 + p.2.2 + 2 * lineStep p.2.2 = (1 + p.2.2 + 2 * lineStep p.2.2) * 1
      ring

/-- The derivative of the straight tube along the tube. -/
theorem fderiv_lineTube_three {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.1 ^ 2 - p.2.1 ^ 2) :
    fderiv ℝ lineTube p (0, 0, 1) =
      (2 * deriv lineStep p.2.2 -
          (1 + 2 * deriv lineStep p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2),
        (1 + 2 * deriv lineStep p.2.2) * p.2.1, (1 + 2 * deriv lineStep p.2.2) * p.1) := by
  refine fderiv_lineTube_eq_of_hasDerivAt hp ?_
  have hz : HasDerivAt (fun s : ℝ => p.2.2 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add p.2.2
  have hL : HasDerivAt (fun s : ℝ => lineStep (p.2.2 + s)) (deriv lineStep p.2.2) 0 := by
    have h : HasDerivAt lineStep (deriv lineStep (p.2.2 + 0)) (p.2.2 + 0) :=
      (contDiff_lineStep.differentiable (by simp)).differentiableAt.hasDerivAt
    simpa using h.comp_const_add p.2.2 0
  have hρ : HasDerivAt (fun s : ℝ => 1 + (p.2.2 + s) + 2 * lineStep (p.2.2 + s))
      (1 + 2 * deriv lineStep p.2.2) 0 := (hz.const_add 1).add (hL.const_mul 2)
  have hc : HasDerivAt (fun s : ℝ => -2 + 2 * lineStep (p.2.2 + s))
      (2 * deriv lineStep p.2.2) 0 := (hL.const_mul 2).const_add (-2)
  have h := (hc.sub (hρ.mul_const (Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2)))).prodMk
    ((hρ.mul_const p.2.1).prodMk (hρ.mul_const p.1))
  convert h using 1
  funext s
  simp [lineTube]

/-- The left straight tube has positive Jacobian on its domain. -/
theorem det3_fderiv_lineTube_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ lineDomain) :
    0 < det3 (fderiv ℝ lineTube p (1, 0, 0)) (fderiv ℝ lineTube p (0, 1, 0))
      (fderiv ℝ lineTube p (0, 0, 1)) := by
  have hw := one_sub_sq_sub_sq_pos_of_mem_lineDomain hp
  rw [fderiv_lineTube_one hw, fderiv_lineTube_two hw, fderiv_lineTube_three hw]
  have hw0 : 0 < Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) := Real.sqrt_pos.2 hw
  have hw1 := sqrt_one_sub_sq_sub_sq_le_one p
  have hsq := Real.sq_sqrt hw.le
  have hρ := lineRadius_pos hp.2.1
  have hd := deriv_lineStep_nonneg p.2.2
  have hi : (Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2))⁻¹ * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) = 1 :=
    inv_mul_cancel₀ hw0.ne'
  have key : det3 ((1 + p.2.2 + 2 * lineStep p.2.2) * p.1 /
          Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2), 0, 1 + p.2.2 + 2 * lineStep p.2.2)
      ((1 + p.2.2 + 2 * lineStep p.2.2) * p.2.1 / Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2),
        1 + p.2.2 + 2 * lineStep p.2.2, 0)
      (2 * deriv lineStep p.2.2 -
          (1 + 2 * deriv lineStep p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2),
        (1 + 2 * deriv lineStep p.2.2) * p.2.1, (1 + 2 * deriv lineStep p.2.2) * p.1) =
      (1 + p.2.2 + 2 * lineStep p.2.2) ^ 2 *
        ((1 + 2 * deriv lineStep p.2.2) / Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) -
          2 * deriv lineStep p.2.2) := by
    simp only [det3, div_eq_mul_inv]
    linear_combination
      ((1 + p.2.2 + 2 * lineStep p.2.2) ^ 2 * (1 + 2 * deriv lineStep p.2.2) *
        (Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2))⁻¹) * hsq -
      ((1 + p.2.2 + 2 * lineStep p.2.2) ^ 2 * (1 + 2 * deriv lineStep p.2.2) *
        Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2)) * hi
  rw [key]
  have h1 : 1 + 2 * deriv lineStep p.2.2 ≤
      (1 + 2 * deriv lineStep p.2.2) / Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) := by
    rw [le_div_iff₀ hw0]
    exact mul_le_of_le_one_right (by linarith) hw1
  exact mul_pos (pow_pos hρ 2) (by linarith)

/-- The straight tube lies in the interior of the pants, on the left. -/
theorem lineTube_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ lineDomain) :
    (lineTube p).1 ^ 2 + (lineTube p).2.1 ^ 2 + (lineTube p).2.2 ^ 2 < 4 ^ 2 ∧
      1 < ((lineTube p).1 + 2) ^ 2 + (lineTube p).2.1 ^ 2 + (lineTube p).2.2 ^ 2 ∧
      (lineTube p).1 < -2 := by
  have hw := one_sub_sq_sub_sq_pos_of_mem_lineDomain hp
  have hw0 : 0 < Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) := Real.sqrt_pos.2 hw
  have hw1 := sqrt_one_sub_sq_sub_sq_le_one p
  have hw2 := lt_sqrt_of_mem_lineDomain hp
  have hsq := Real.sq_sqrt hw.le
  have hs0 := lineStep_nonneg p.2.2
  have hs1 := lineStep_le_one p.2.2
  have hz0 : 0 < p.2.2 := hp.2.1
  have hz1 : p.2.2 < 1 := hp.2.2
  obtain ⟨w, hwe⟩ : ∃ w, w = Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2) := ⟨_, rfl⟩
  obtain ⟨s, hse⟩ : ∃ s, s = lineStep p.2.2 := ⟨_, rfl⟩
  have e1 : (lineTube p).1 = -2 + 2 * s - (1 + p.2.2 + 2 * s) * w := by rw [hwe, hse]; rfl
  have e2 : (lineTube p).2.1 = (1 + p.2.2 + 2 * s) * p.2.1 := by rw [hse]; rfl
  have e3 : (lineTube p).2.2 = (1 + p.2.2 + 2 * s) * p.1 := by rw [hse]; rfl
  rw [← hwe] at hw0 hw1 hw2 hsq
  rw [← hse] at hs0 hs1
  rw [e1, e2, e3]
  have hρ : 0 < 1 + p.2.2 + 2 * s := by linarith
  have hnn : 0 ≤ (1 + p.2.2 + 2 * s) * (1 - w) := mul_nonneg hρ.le (by linarith)
  have hxi : (1 + p.2.2 + 2 * s) ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) =
      (1 + p.2.2 + 2 * s) ^ 2 * (1 - w ^ 2) := by rw [hsq]; ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (-2 + 2 * s - (1 + p.2.2 + 2 * s) * w) ^ 2 + ((1 + p.2.2 + 2 * s) * p.2.1) ^ 2 +
        ((1 + p.2.2 + 2 * s) * p.1) ^ 2 =
        (3 + p.2.2) ^ 2 - 2 * (2 - 2 * s) * ((1 + p.2.2 + 2 * s) * (1 - w)) := by
      linear_combination hxi
    rw [h1]
    have h2 : 0 ≤ 2 * (2 - 2 * s) * ((1 + p.2.2 + 2 * s) * (1 - w)) :=
      mul_nonneg (by linarith) hnn
    nlinarith
  · have h1 : (-2 + 2 * s - (1 + p.2.2 + 2 * s) * w + 2) ^ 2 +
        ((1 + p.2.2 + 2 * s) * p.2.1) ^ 2 + ((1 + p.2.2 + 2 * s) * p.1) ^ 2 =
        (1 + p.2.2) ^ 2 + 4 * s * ((1 + p.2.2 + 2 * s) * (1 - w)) := by
      linear_combination hxi
    rw [h1]
    have h2 : 0 ≤ 4 * s * ((1 + p.2.2 + 2 * s) * (1 - w)) := mul_nonneg (by linarith) hnn
    nlinarith
  · have h1 : (1 + p.2.2 + 2 * s) * (255 / 256) < (1 + p.2.2 + 2 * s) * w :=
      mul_lt_mul_of_pos_left hw2 hρ
    linarith

/-- Near its lower end, the left straight tube is radial around `(-2, 0, 0)`. -/
theorem lineTube_of_le {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 1 / 4) :
    lineTube p = (-2 - (1 + p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2),
      (1 + p.2.2) * p.2.1, (1 + p.2.2) * p.1) := by
  simp only [lineTube, lineStep_of_le h, mul_zero, add_zero]

/-- Near its upper end, the left straight tube is radial around the origin. -/
theorem lineTube_of_ge {p : ℝ × ℝ × ℝ} (h : 3 / 4 ≤ p.2.2) :
    lineTube p = (-(3 + p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2),
      (3 + p.2.2) * p.2.1, (3 + p.2.2) * p.1) := by
  simp only [lineTube, lineStep_of_ge h, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- The axis of the left straight tube runs from `(-3, 0, 0)` to `(-4, 0, 0)`. -/
theorem lineTube_axis (z : ℝ) : lineTube (0, 0, z) = (-3 - z, 0, 0) := by
  have hw : Real.sqrt (1 - (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2) = 1 := by norm_num
  simp only [lineTube, hw, mul_zero, mul_one]
  refine Prod.ext ?_ rfl
  show -2 + 2 * lineStep z - (1 + z + 2 * lineStep z) = -3 - z
  ring

/-- On its axis, the derivative of the left straight tube along the axis. -/
theorem fderiv_lineTube_axis_three (z : ℝ) :
    fderiv ℝ lineTube (0, 0, z) (0, 0, 1) = (-1, 0, 0) := by
  rw [fderiv_lineTube_three (by norm_num)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- On its axis, the derivative of the left straight tube scales the second vector. -/
theorem fderiv_lineTube_axis_two (z : ℝ) :
    fderiv ℝ lineTube (0, 0, z) (0, 1, 0) = (0, 1 + z + 2 * lineStep z, 0) := by
  rw [fderiv_lineTube_two (by norm_num)]
  simp

/-- The reflection `(x, y, z) ↦ (-x, y, z)` of space in the plane `x = 0`. -/
def mirror : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (-(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The formula for the reflection `mirror`. -/
theorem mirror_apply (p : ℝ × ℝ × ℝ) : mirror p = (-p.1, p.2.1, p.2.2) :=
  rfl

/-- The mirror tube is the straight tube between two reflections. -/
theorem lineTubeR_eq_mirror (p : ℝ × ℝ × ℝ) : lineTubeR p = mirror (lineTube (mirror p)) :=
  rfl

/-- The reflection preserves the domain of the straight tubes. -/
theorem mirror_mem_lineDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ lineDomain) : mirror p ∈ lineDomain := by
  refine ⟨?_, hp.2⟩
  show (-p.1) ^ 2 + p.2.1 ^ 2 < (1 / 16) ^ 2
  rw [neg_sq]
  exact hp.1

/-- The reflection is injective. -/
theorem mirror_injective : Function.Injective mirror := by
  intro p q h
  rw [mirror_apply, mirror_apply] at h
  exact Prod.ext (neg_injective (congrArg Prod.fst h))
    (Prod.ext (congrArg (fun x => x.2.1) h) (congrArg (fun x => x.2.2) h))

/-- The derivative of the mirror tube is the derivative of the straight tube between two
reflections. -/
theorem fderiv_lineTubeR {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.1 ^ 2 - p.2.1 ^ 2) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ lineTubeR p v = mirror (fderiv ℝ lineTube (mirror p) (mirror v)) := by
  have hp' : 0 < 1 - (mirror p).1 ^ 2 - (mirror p).2.1 ^ 2 := by
    show 0 < 1 - (-p.1) ^ 2 - p.2.1 ^ 2
    rw [neg_sq]
    exact hp
  have h1 : HasFDerivAt lineTube (fderiv ℝ lineTube (mirror p)) (mirror p) :=
    (differentiableAt_lineTube hp').hasFDerivAt
  have h2 : HasFDerivAt (fun q => mirror (lineTube (mirror q)))
      (mirror.comp ((fderiv ℝ lineTube (mirror p)).comp mirror)) p :=
    mirror.hasFDerivAt.comp p (h1.comp p mirror.hasFDerivAt)
  have h3 : lineTubeR = fun q => mirror (lineTube (mirror q)) := funext lineTubeR_eq_mirror
  rw [h3, h2.fderiv]
  rfl

/-- The right straight tube is smooth on its domain. -/
theorem contDiffOn_lineTubeR : ContDiffOn ℝ ∞ lineTubeR lineDomain := by
  have h3 : lineTubeR = fun q => mirror (lineTube (mirror q)) := funext lineTubeR_eq_mirror
  rw [h3]
  exact mirror.contDiff.comp_contDiffOn
    (contDiffOn_lineTube.comp mirror.contDiff.contDiffOn fun p hp => mirror_mem_lineDomain hp)

/-- The right straight tube is injective on its domain. -/
theorem injOn_lineTubeR : InjOn lineTubeR lineDomain := by
  intro p hp q hq h
  rw [lineTubeR_eq_mirror, lineTubeR_eq_mirror] at h
  exact mirror_injective (injOn_lineTube (mirror_mem_lineDomain hp) (mirror_mem_lineDomain hq)
    (mirror_injective h))

/-- The right straight tube has positive Jacobian on its domain. -/
theorem det3_fderiv_lineTubeR_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ lineDomain) :
    0 < det3 (fderiv ℝ lineTubeR p (1, 0, 0)) (fderiv ℝ lineTubeR p (0, 1, 0))
      (fderiv ℝ lineTubeR p (0, 0, 1)) := by
  have hw := one_sub_sq_sub_sq_pos_of_mem_lineDomain hp
  have h := det3_fderiv_lineTube_pos (mirror_mem_lineDomain hp)
  rw [fderiv_lineTubeR hw, fderiv_lineTubeR hw, fderiv_lineTubeR hw]
  have e1 : mirror ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    rw [mirror_apply]
    simp
  have e2 : mirror ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    rw [mirror_apply]
    simp
  have e3 : mirror ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    rw [mirror_apply]
    simp
  rw [e1, e2, e3, map_neg]
  have key : ∀ a b c : ℝ × ℝ × ℝ, det3 (mirror (-a)) (mirror b) (mirror c) = det3 a b c := by
    intro a b c
    simp only [det3, mirror_apply, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [key]
  exact h

/-- The mirror tube lies in the interior of the pants, on the right. -/
theorem lineTubeR_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ lineDomain) :
    (lineTubeR p).1 ^ 2 + (lineTubeR p).2.1 ^ 2 + (lineTubeR p).2.2 ^ 2 < 4 ^ 2 ∧
      1 < ((lineTubeR p).1 - 2) ^ 2 + (lineTubeR p).2.1 ^ 2 + (lineTubeR p).2.2 ^ 2 ∧
      2 < (lineTubeR p).1 := by
  obtain ⟨h1, h2, h3⟩ := lineTube_mem (mirror_mem_lineDomain hp)
  have e1 : (lineTubeR p).1 = -(lineTube (mirror p)).1 := rfl
  have e2 : (lineTubeR p).2.1 = (lineTube (mirror p)).2.1 := rfl
  have e3 : (lineTubeR p).2.2 = (lineTube (mirror p)).2.2 := rfl
  rw [e1, e2, e3]
  refine ⟨by rw [neg_sq]; exact h1, ?_, by linarith⟩
  have e : (-(lineTube (mirror p)).1 - 2) ^ 2 = ((lineTube (mirror p)).1 + 2) ^ 2 := by ring
  rw [e]
  exact h2

/-- Near its lower end, the right straight tube is radial around `(2, 0, 0)`. -/
theorem lineTubeR_of_le {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 1 / 4) :
    lineTubeR p = (2 + (1 + p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2),
      (1 + p.2.2) * p.2.1, (1 + p.2.2) * -p.1) := by
  have h' : (mirror p).2.2 ≤ 1 / 4 := h
  rw [lineTubeR_eq_mirror, lineTube_of_le h', mirror_apply, mirror_apply]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  show -(-2 - (1 + p.2.2) * Real.sqrt (1 - (-p.1) ^ 2 - p.2.1 ^ 2)) =
    2 + (1 + p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2)
  rw [neg_sq]
  ring

/-- Near its upper end, the right straight tube is radial around the origin. -/
theorem lineTubeR_of_ge {p : ℝ × ℝ × ℝ} (h : 3 / 4 ≤ p.2.2) :
    lineTubeR p = ((3 + p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2),
      (3 + p.2.2) * p.2.1, (3 + p.2.2) * -p.1) := by
  have h' : 3 / 4 ≤ (mirror p).2.2 := h
  rw [lineTubeR_eq_mirror, lineTube_of_ge h', mirror_apply, mirror_apply]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  show -(-(3 + p.2.2) * Real.sqrt (1 - (-p.1) ^ 2 - p.2.1 ^ 2)) =
    (3 + p.2.2) * Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2)
  rw [neg_sq]
  ring

/-- The axis of the right straight tube runs from `(3, 0, 0)` to `(4, 0, 0)`. -/
theorem lineTubeR_axis (z : ℝ) : lineTubeR (0, 0, z) = (3 + z, 0, 0) := by
  have e : mirror ((0 : ℝ), (0 : ℝ), z) = (0, 0, z) := by
    rw [mirror_apply]
    simp
  rw [lineTubeR_eq_mirror, e, lineTube_axis, mirror_apply]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  show -(-3 - z) = 3 + z
  ring

/-- On its axis, the derivative of the right straight tube along the axis. -/
theorem fderiv_lineTubeR_axis_three (z : ℝ) :
    fderiv ℝ lineTubeR (0, 0, z) (0, 0, 1) = (1, 0, 0) := by
  have e : mirror ((0 : ℝ), (0 : ℝ), z) = (0, 0, z) := by
    rw [mirror_apply]
    simp
  have e3 : mirror ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    rw [mirror_apply]
    simp
  rw [fderiv_lineTubeR (by norm_num), e, e3, fderiv_lineTube_axis_three z, mirror_apply]
  simp

/-- On its axis, the derivative of the right straight tube scales the second vector. -/
theorem fderiv_lineTubeR_axis_two (z : ℝ) :
    fderiv ℝ lineTubeR (0, 0, z) (0, 1, 0) = (0, 1 + z + 2 * lineStep z, 0) := by
  have e : mirror ((0 : ℝ), (0 : ℝ), z) = (0, 0, z) := by
    rw [mirror_apply]
    simp
  have e2 : mirror ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    rw [mirror_apply]
    simp
  rw [fderiv_lineTubeR (by norm_num), e, e2, fderiv_lineTube_axis_two z, mirror_apply]
  simp

/-! ### The tube around the middle segment -/

/-- The straight tube around the segment from `(1, 0, 0)` to `(-1, 0, 0)`, on the domain
`CGP.UnitBall.tubeDomain`: with `S t = 2 - ballScale t` and `w = √(1 - (a² + b²) / 4)`, the
point `(t + bendSide t * S t * (1 - w), S t * a / 2, S t * b / 2)`.  It is radial around
`(2, 0, 0)` for `t ≥ 1/2` and around `(-2, 0, 0)` for `t ≤ -1/2`. -/
def segTube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + bendSide p.1 * (2 - ballScale p.1) *
      (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)),
    (2 - ballScale p.1) * p.2.1 / 2, (2 - ballScale p.1) * p.2.2 / 2)

/-- On the tube domain the quantity under the square root of `segTube` is positive. -/
theorem one_sub_div_four_pos_of_mem_tubeDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < 1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4 := by
  have h : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 8) ^ 2 := hp.2
  norm_num at h
  linarith

/-- On the tube domain the square root `w` of `segTube` satisfies `0 < w ≤ 1` and
`1 - w < 1/256`. -/
theorem sqrt_bounds_of_mem_tubeDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) ∧
      Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) ≤ 1 ∧
      1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) < 1 / 256 := by
  have h : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 8) ^ 2 := hp.2
  have h0 : 0 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
  have hx := one_sub_div_four_pos_of_mem_tubeDomain hp
  have hw0 : 0 < Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) := Real.sqrt_pos.2 hx
  have hw1 : Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith)).trans Real.sqrt_one.le
  have hsq : Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) ^ 2 =
      1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4 := Real.sq_sqrt hx.le
  refine ⟨hw0, hw1, ?_⟩
  norm_num at h
  nlinarith

/-- For `|t| < 1` the scale `B` is less than one. -/
theorem ballScale_lt_one {t : ℝ} (ht : |t| < 1) : ballScale t < 1 := by
  rcases le_total |t| (1 / 4) with h | h
  · linarith [ballScale_le_of_abs_le h]
  · rw [ballScale_of_le_abs h]
    exact ht

/-- The side profile is nondecreasing on the whole line. -/
theorem monotone_bendSide : Monotone bendSide := by
  intro a b hab
  rcases le_total 0 a with ha | ha
  · exact monotoneOn_bendSide (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  · rcases le_total 0 b with hb | hb
    · have h1 := bendSide_nonneg (neg_nonneg.2 ha)
      rw [bendSide_neg] at h1
      linarith [bendSide_nonneg hb]
    · have h1 := monotoneOn_bendSide (mem_Ici.2 (neg_nonneg.2 hb)) (mem_Ici.2 (neg_nonneg.2 ha))
        (neg_le_neg hab)
      rw [bendSide_neg, bendSide_neg] at h1
      linarith

/-- The derivative of the side profile is nonnegative. -/
theorem deriv_bendSide_nonneg (t : ℝ) : 0 ≤ deriv bendSide t :=
  monotone_bendSide.deriv_nonneg

/-- The side profile and the derivative of the scale have the same sign. -/
theorem bendSide_mul_deriv_ballScale_nonneg (t : ℝ) : 0 ≤ bendSide t * deriv ballScale t := by
  have h := mul_deriv_ballScale_nonneg t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 := bendSide_nonneg (neg_nonneg.2 ht.le)
    rw [bendSide_neg] at h1
    have h2 : deriv ballScale t ≤ 0 := by
      by_contra hc
      have := mul_neg_of_neg_of_pos ht (not_le.1 hc)
      linarith
    nlinarith
  · rw [bendSide_of_abs_le (by norm_num)]
    simp
  · exact mul_nonneg (bendSide_nonneg ht.le) (deriv_ballScale_nonneg_of_pos ht)

/-- The middle tube is smooth on its domain. -/
theorem contDiffOn_segTube : ContDiffOn ℝ ∞ segTube tubeDomain := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => bendSide p.1 := contDiff_bendSide.comp h1
  have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 - ballScale p.1 :=
    contDiff_const.sub (contDiff_ballScale.comp h1)
  have hr : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) tubeDomain :=
    (contDiff_const.sub (((h2.pow 2).add (h3.pow 2)).div_const 4)).contDiffOn.sqrt
      fun p hp => (one_sub_div_four_pos_of_mem_tubeDomain hp).ne'
  exact (h1.contDiffOn.add ((hσ.mul hS).contDiffOn.mul (contDiffOn_const.sub hr))).prodMk
    (((hS.mul h2).div_const 2).contDiffOn.prodMk ((hS.mul h3).div_const 2).contDiffOn)

/-- The middle tube is the identity on the first axis. -/
theorem segTube_axis (t : ℝ) : segTube (t, 0, 0) = (t, 0, 0) := by
  simp [segTube]

/-- Near its positive end, the middle tube is radial around `(2, 0, 0)`. -/
theorem segTube_of_ge {p : ℝ × ℝ × ℝ} (h : 1 / 2 ≤ p.1) :
    segTube p = (2 - (2 - p.1) * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4),
      (2 - p.1) * p.2.1 / 2, (2 - p.1) * p.2.2 / 2) := by
  have h0 : 0 ≤ p.1 := by linarith
  have hB : ballScale p.1 = p.1 := by
    rw [ballScale_of_le_abs (by rw [abs_of_nonneg h0]; linarith), abs_of_nonneg h0]
  rw [segTube, hB, bendSide_of_ge h]
  congr 1
  ring

/-- Near its negative end, the middle tube is radial around `(-2, 0, 0)`. -/
theorem segTube_of_le {p : ℝ × ℝ × ℝ} (h : p.1 ≤ -1 / 2) :
    segTube p = (-2 + (2 + p.1) * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4),
      (2 + p.1) * p.2.1 / 2, (2 + p.1) * p.2.2 / 2) := by
  have h0 : p.1 ≤ 0 := by linarith
  have hB : ballScale p.1 = -p.1 := by
    rw [ballScale_of_le_abs (by rw [abs_of_nonpos h0]; linarith), abs_of_nonpos h0]
  rw [segTube, hB, bendSide_of_le h, sub_neg_eq_add]
  congr 1
  ring

/-- The middle tube lies in the interior of the pants, between the two inner spheres and
near the first axis. -/
theorem segTube_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    1 < ((segTube p).1 + 2) ^ 2 + (segTube p).2.1 ^ 2 + (segTube p).2.2 ^ 2 ∧
      1 < ((segTube p).1 - 2) ^ 2 + (segTube p).2.1 ^ 2 + (segTube p).2.2 ^ 2 ∧
      |(segTube p).1| < 3 / 2 ∧ |(segTube p).2.2| < 1 := by
  obtain ⟨hw0, hw1, hw⟩ := sqrt_bounds_of_mem_tubeDomain hp
  have hx := one_sub_div_four_pos_of_mem_tubeDomain hp
  have hsq : Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) ^ 2 =
      1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4 := Real.sq_sqrt hx.le
  have ht := abs_lt.1 hp.1
  have hB1 := ballScale_lt_one hp.1
  have hB8 := one_eighth_le_ballScale p.1
  have hσ := abs_le.1 (abs_bendSide_le_one p.1)
  have hab : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 8) ^ 2 := hp.2
  have hb : -(1 / 8) < p.2.2 ∧ p.2.2 < 1 / 8 :=
    abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg p.2.1]) (by norm_num)
  -- the shift of the first coordinate is small
  have hshift : |bendSide p.1 * (2 - ballScale p.1) *
      (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))| < 1 / 100 := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 - ballScale p.1),
      abs_of_nonneg (by linarith :
        (0 : ℝ) ≤ 1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))]
    have h1 : |bendSide p.1| ≤ 1 := abs_bendSide_le_one p.1
    have h2 : |bendSide p.1| * (2 - ballScale p.1) ≤ 1 * (15 / 8) :=
      mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
    have h3 : |bendSide p.1| * (2 - ballScale p.1) *
        (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) ≤
        1 * (15 / 8) * (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith
  have hs := abs_lt.1 hshift
  have hfst : (segTube p).1 = p.1 + bendSide p.1 * (2 - ballScale p.1) *
      (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) := rfl
  have htrd : (segTube p).2.2 = (2 - ballScale p.1) * p.2.2 / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_total p.1 (-1 / 2) with h | h
    · -- the radial part around `(-2, 0, 0)`: the distance is `2 + t`
      rw [segTube_of_le h]
      have key : (-2 + (2 + p.1) * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) + 2) ^ 2 +
          ((2 + p.1) * p.2.1 / 2) ^ 2 + ((2 + p.1) * p.2.2 / 2) ^ 2 = (2 + p.1) ^ 2 := by
        linear_combination (2 + p.1) ^ 2 * hsq
      rw [key]
      nlinarith
    · have h1 : 1 < (segTube p).1 + 2 := by rw [hfst]; linarith
      nlinarith [sq_nonneg (segTube p).2.1, sq_nonneg (segTube p).2.2]
  · rcases le_total (1 / 2) p.1 with h | h
    · -- the radial part around `(2, 0, 0)`: the distance is `2 - t`
      rw [segTube_of_ge h]
      have key : (2 - (2 - p.1) * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) - 2) ^ 2 +
          ((2 - p.1) * p.2.1 / 2) ^ 2 + ((2 - p.1) * p.2.2 / 2) ^ 2 = (2 - p.1) ^ 2 := by
        linear_combination (2 - p.1) ^ 2 * hsq
      rw [key]
      nlinarith
    · have h1 : 1 < 2 - (segTube p).1 := by rw [hfst]; linarith
      nlinarith [sq_nonneg (segTube p).2.1, sq_nonneg (segTube p).2.2]
  · rw [hfst, abs_lt]
    constructor <;> linarith
  · rw [htrd, abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 - ballScale p.1),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb' : |p.2.2| < 1 / 8 := abs_lt.2 hb
    have h4 : (2 - ballScale p.1) * |p.2.2| ≤ 15 / 8 * |p.2.2| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith

/-- The middle tube is differentiable at the points `(t, a, b)` with `a² + b² < 4`. -/
theorem differentiableAt_segTube {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) :
    DifferentiableAt ℝ segTube p := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.1) p := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.2) p :=
    differentiableAt_snd.comp p differentiableAt_snd
  have hσ : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => bendSide p.1) p :=
    (contDiff_bendSide.differentiable (by simp)).differentiableAt.comp p h1
  have hS : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => 2 - ballScale p.1) p :=
    (differentiableAt_const 2).sub
      ((contDiff_ballScale.differentiable (by simp)).differentiableAt.comp p h1)
  have hr : DifferentiableAt ℝ
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) p := by
    fun_prop (disch := exact hp.ne')
  have hy : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => (2 - ballScale p.1) * p.2.1 / 2) p := by
    simpa [div_eq_mul_inv] using (hS.mul h2).mul_const (2 : ℝ)⁻¹
  have hz : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => (2 - ballScale p.1) * p.2.2 / 2) p := by
    simpa [div_eq_mul_inv] using (hS.mul h3).mul_const (2 : ℝ)⁻¹
  exact (h1.add ((hσ.mul hS).mul ((differentiableAt_const 1).sub hr))).prodMk (hy.prodMk hz)

/-- The derivative of `segTube` along a vector is its derivative along the line. -/
theorem fderiv_segTube_eq_of_hasDerivAt {p v d : ℝ × ℝ × ℝ}
    (hp : 0 < 1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)
    (h : HasDerivAt (fun s : ℝ => segTube (p + s • v)) d 0) : fderiv ℝ segTube p v = d := by
  have hf : HasFDerivAt segTube (fderiv ℝ segTube p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (differentiableAt_segTube hp).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hc : HasDerivAt (segTube ∘ fun s : ℝ => p + s • v) (fderiv ℝ segTube p v) 0 :=
    hf.comp_hasDerivAt (0 : ℝ) hl
  exact hc.unique h

/-- The derivative of the middle tube in the direction of the axis. -/
theorem fderiv_segTube_one {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) :
    fderiv ℝ segTube p (1, 0, 0) =
      (1 + (deriv bendSide p.1 * (2 - ballScale p.1) + bendSide p.1 * -deriv ballScale p.1) *
          (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)),
        -deriv ballScale p.1 * p.2.1 / 2, -deriv ballScale p.1 * p.2.2 / 2) := by
  refine fderiv_segTube_eq_of_hasDerivAt hp ?_
  have hσ : HasDerivAt (fun s : ℝ => bendSide (p.1 + s)) (deriv bendSide p.1) 0 := by
    have h : HasDerivAt bendSide (deriv bendSide (p.1 + 0)) (p.1 + 0) :=
      (contDiff_bendSide.differentiable (by simp)).differentiableAt.hasDerivAt
    simpa using h.comp_const_add p.1 0
  have hB : HasDerivAt (fun s : ℝ => ballScale (p.1 + s)) (deriv ballScale p.1) 0 := by
    have h : HasDerivAt ballScale (deriv ballScale (p.1 + 0)) (p.1 + 0) :=
      (contDiff_ballScale.differentiable (by simp)).differentiableAt.hasDerivAt
    simpa using h.comp_const_add p.1 0
  have hS : HasDerivAt (fun s : ℝ => 2 - ballScale (p.1 + s)) (-deriv ballScale p.1) 0 :=
    hB.const_sub 2
  have h1 : HasDerivAt (fun s : ℝ => p.1 + s + bendSide (p.1 + s) * (2 - ballScale (p.1 + s)) *
        (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)))
      (1 + (deriv bendSide p.1 * (2 - ballScale p.1) + bendSide p.1 * -deriv ballScale p.1) *
        (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add p.1).add
      ((hσ.mul hS).mul_const (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)))
    simp only [add_zero] at h
    exact h
  have h := h1.prodMk
    (((hS.mul_const p.2.1).div_const 2).prodMk ((hS.mul_const p.2.2).div_const 2))
  convert h using 1
  funext s
  simp [segTube]

/-- The derivative of the middle tube in the first direction across the tube. -/
theorem fderiv_segTube_two {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) :
    fderiv ℝ segTube p (0, 1, 0) =
      (bendSide p.1 * (2 - ballScale p.1) * p.2.1 /
          (4 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)), (2 - ballScale p.1) / 2, 0) := by
  refine fderiv_segTube_eq_of_hasDerivAt hp ?_
  have hw : Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have ha : HasDerivAt (fun s : ℝ => p.2.1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add p.2.1
  have hq : HasDerivAt (fun s : ℝ => 1 - ((p.2.1 + s) ^ 2 + p.2.2 ^ 2) / 4)
      (-(2 * p.2.1 / 4)) 0 := by
    have h := (((ha.pow 2).add_const (p.2.2 ^ 2)).div_const 4).const_sub 1
    simpa using h
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (1 - ((p.2.1 + s) ^ 2 + p.2.2 ^ 2) / 4))
      (-(2 * p.2.1 / 4) / (2 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))) 0 := by
    have h := hq.sqrt (by simpa using hp.ne')
    simpa using h
  have h1 : HasDerivAt (fun s : ℝ => p.1 + bendSide p.1 * (2 - ballScale p.1) *
        (1 - Real.sqrt (1 - ((p.2.1 + s) ^ 2 + p.2.2 ^ 2) / 4)))
      (bendSide p.1 * (2 - ballScale p.1) *
        -(-(2 * p.2.1 / 4) / (2 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)))) 0 :=
    ((hr.const_sub 1).const_mul (bendSide p.1 * (2 - ballScale p.1))).const_add p.1
  have h := h1.prodMk
    (((ha.const_mul (2 - ballScale p.1)).div_const 2).prodMk
      (hasDerivAt_const (0 : ℝ) ((2 - ballScale p.1) * p.2.2 / 2)))
  convert h using 1
  · funext s
    simp [segTube]
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show bendSide p.1 * (2 - ballScale p.1) * p.2.1 /
          (4 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) =
        bendSide p.1 * (2 - ballScale p.1) *
          -(-(2 * p.2.1 / 4) / (2 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)))
      field_simp
    · show (2 - ballScale p.1) / 2 = (2 - ballScale p.1) * 1 / 2
      ring

/-- The derivative of the middle tube in the second direction across the tube. -/
theorem fderiv_segTube_three {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) :
    fderiv ℝ segTube p (0, 0, 1) =
      (bendSide p.1 * (2 - ballScale p.1) * p.2.2 /
          (4 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)), 0, (2 - ballScale p.1) / 2) := by
  refine fderiv_segTube_eq_of_hasDerivAt hp ?_
  have hw : Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hb : HasDerivAt (fun s : ℝ => p.2.2 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add p.2.2
  have hq : HasDerivAt (fun s : ℝ => 1 - (p.2.1 ^ 2 + (p.2.2 + s) ^ 2) / 4)
      (-(2 * p.2.2 / 4)) 0 := by
    have h := (((hb.pow 2).const_add (p.2.1 ^ 2)).div_const 4).const_sub 1
    simpa using h
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (1 - (p.2.1 ^ 2 + (p.2.2 + s) ^ 2) / 4))
      (-(2 * p.2.2 / 4) / (2 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))) 0 := by
    have h := hq.sqrt (by simpa using hp.ne')
    simpa using h
  have h1 : HasDerivAt (fun s : ℝ => p.1 + bendSide p.1 * (2 - ballScale p.1) *
        (1 - Real.sqrt (1 - (p.2.1 ^ 2 + (p.2.2 + s) ^ 2) / 4)))
      (bendSide p.1 * (2 - ballScale p.1) *
        -(-(2 * p.2.2 / 4) / (2 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)))) 0 :=
    ((hr.const_sub 1).const_mul (bendSide p.1 * (2 - ballScale p.1))).const_add p.1
  have h := h1.prodMk
    ((hasDerivAt_const (0 : ℝ) ((2 - ballScale p.1) * p.2.1 / 2)).prodMk
      ((hb.const_mul (2 - ballScale p.1)).div_const 2))
  convert h using 1
  · funext s
    simp [segTube]
  · refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show bendSide p.1 * (2 - ballScale p.1) * p.2.2 /
          (4 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) =
        bendSide p.1 * (2 - ballScale p.1) *
          -(-(2 * p.2.2 / 4) / (2 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)))
      field_simp
    · show (2 - ballScale p.1) / 2 = (2 - ballScale p.1) * 1 / 2
      ring

/-- On the first axis, the derivative of the middle tube fixes the first vector. -/
theorem fderiv_segTube_axis_one {t : ℝ} (ht : |t| < 1) :
    fderiv ℝ segTube (t, 0, 0) (1, 0, 0) = (1, 0, 0) := by
  have hmem : (t, 0, 0) ∈ tubeDomain := ⟨ht, by norm_num⟩
  rw [fderiv_segTube_one (one_sub_div_four_pos_of_mem_tubeDomain hmem)]
  simp

/-- On the first axis, the derivative of the middle tube scales the second vector. -/
theorem fderiv_segTube_axis_two {t : ℝ} (ht : |t| < 1) :
    fderiv ℝ segTube (t, 0, 0) (0, 1, 0) = (0, (2 - ballScale t) / 2, 0) := by
  have hmem : (t, 0, 0) ∈ tubeDomain := ⟨ht, by norm_num⟩
  rw [fderiv_segTube_two (one_sub_div_four_pos_of_mem_tubeDomain hmem)]
  simp

/-- The middle tube has positive Jacobian on its domain. -/
theorem det3_fderiv_segTube_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < det3 (fderiv ℝ segTube p (1, 0, 0)) (fderiv ℝ segTube p (0, 1, 0))
      (fderiv ℝ segTube p (0, 0, 1)) := by
  have hx := one_sub_div_four_pos_of_mem_tubeDomain hp
  obtain ⟨hw0, hw1, -⟩ := sqrt_bounds_of_mem_tubeDomain hp
  rw [fderiv_segTube_one hx, fderiv_segTube_two hx, fderiv_segTube_three hx]
  have hsq : Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) ^ 2 =
      1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4 := Real.sq_sqrt hx.le
  have hu : Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) *
      (Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))⁻¹ = 1 := mul_inv_cancel₀ hw0.ne'
  have hS : 0 < 2 - ballScale p.1 := by linarith [ballScale_lt_one hp.1]
  have hσ' := deriv_bendSide_nonneg p.1
  have hσB := bendSide_mul_deriv_ballScale_nonneg p.1
  have key : det3
      (1 + (deriv bendSide p.1 * (2 - ballScale p.1) + bendSide p.1 * -deriv ballScale p.1) *
          (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)),
        -deriv ballScale p.1 * p.2.1 / 2, -deriv ballScale p.1 * p.2.2 / 2)
      (bendSide p.1 * (2 - ballScale p.1) * p.2.1 /
          (4 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)), (2 - ballScale p.1) / 2, 0)
      (bendSide p.1 * (2 - ballScale p.1) * p.2.2 /
          (4 * Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)), 0, (2 - ballScale p.1) / 2) =
      (2 - ballScale p.1) ^ 2 / 4 *
        (1 + deriv bendSide p.1 * (2 - ballScale p.1) *
            (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) +
          bendSide p.1 * deriv ballScale p.1 *
            (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) *
            (Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))⁻¹) := by
    unfold det3
    linear_combination
      ((2 - ballScale p.1) ^ 2 / 4 * bendSide p.1 * deriv ballScale p.1 *
        (Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))⁻¹) * hsq +
      ((2 - ballScale p.1) ^ 2 / 4 * bendSide p.1 * deriv ballScale p.1 *
        (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))) * hu
  rw [key]
  have h1 : 0 ≤ deriv bendSide p.1 * (2 - ballScale p.1) *
      (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) :=
    mul_nonneg (mul_nonneg hσ' hS.le) (by linarith)
  have h2 : 0 ≤ bendSide p.1 * deriv ballScale p.1 *
      (1 - Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4)) *
      (Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4))⁻¹ :=
    mul_nonneg (mul_nonneg hσB (by linarith)) (inv_nonneg.2 hw0.le)
  have h3 : 0 < (2 - ballScale p.1) ^ 2 / 4 := by positivity
  exact mul_pos h3 (by linarith)

/-- The first coordinate of the middle tube in terms of the squared distance of the point to
the first axis: `t + σ t (S t - √(S t² - m))`. -/
theorem segTube_fst_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    (segTube p).1 = p.1 + bendSide p.1 * ((2 - ballScale p.1) -
      Real.sqrt ((2 - ballScale p.1) ^ 2 - ((segTube p).2.1 ^ 2 + (segTube p).2.2 ^ 2))) := by
  have hS : 0 ≤ 2 - ballScale p.1 := by linarith [ballScale_lt_one hp.1]
  have e : (2 - ballScale p.1) ^ 2 - ((segTube p).2.1 ^ 2 + (segTube p).2.2 ^ 2) =
      (2 - ballScale p.1) ^ 2 * (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / 4) := by
    simp only [segTube]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hS]
  simp only [segTube]
  ring

/-- For `0 ≤ m ≤ S₁²` and `0 < S₁ ≤ S₂` the defect `S - √(S² - m)` is nonnegative at `S₂`
and not larger there than at `S₁`. -/
theorem sub_sqrt_antitone {m S₁ S₂ : ℝ} (hm : 0 ≤ m) (h1 : m ≤ S₁ ^ 2) (hS1 : 0 < S₁)
    (h12 : S₁ ≤ S₂) :
    0 ≤ S₂ - Real.sqrt (S₂ ^ 2 - m) ∧
      S₂ - Real.sqrt (S₂ ^ 2 - m) ≤ S₁ - Real.sqrt (S₁ ^ 2 - m) := by
  have h2 : m ≤ S₂ ^ 2 := by nlinarith
  have hr2 := Real.sqrt_nonneg (S₂ ^ 2 - m)
  have e1 : Real.sqrt (S₁ ^ 2 - m) ^ 2 = S₁ ^ 2 - m := Real.sq_sqrt (by linarith)
  have e2 : Real.sqrt (S₂ ^ 2 - m) ^ 2 = S₂ ^ 2 - m := Real.sq_sqrt (by linarith)
  have hle : Real.sqrt (S₁ ^ 2 - m) ≤ Real.sqrt (S₂ ^ 2 - m) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hr1S : Real.sqrt (S₁ ^ 2 - m) ≤ S₁ :=
    (Real.sqrt_le_sqrt (by linarith)).trans (Real.sqrt_sq hS1.le).le
  have hr2S : Real.sqrt (S₂ ^ 2 - m) ≤ S₂ :=
    (Real.sqrt_le_sqrt (by linarith)).trans (Real.sqrt_sq (hS1.le.trans h12)).le
  refine ⟨by linarith, ?_⟩
  have hy : 0 < S₂ + Real.sqrt (S₂ ^ 2 - m) := by linarith
  have hmul : (S₂ - Real.sqrt (S₂ ^ 2 - m)) * (S₂ + Real.sqrt (S₂ ^ 2 - m)) ≤
      (S₁ - Real.sqrt (S₁ ^ 2 - m)) * (S₂ + Real.sqrt (S₂ ^ 2 - m)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1S)
      (by linarith : (0 : ℝ) ≤ S₂ + Real.sqrt (S₂ ^ 2 - m) - (S₁ + Real.sqrt (S₁ ^ 2 - m)))]
  exact le_of_mul_le_mul_right hmul hy

/-- For `0 ≤ m ≤ 1` the function `t ↦ σ t (S t - √(S t² - m))` is nondecreasing on
`[0, 1)`. -/
theorem bendSide_mul_defect_mono {m s t : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t < 1) :
    bendSide s * ((2 - ballScale s) - Real.sqrt ((2 - ballScale s) ^ 2 - m)) ≤
      bendSide t * ((2 - ballScale t) - Real.sqrt ((2 - ballScale t) ^ 2 - m)) := by
  have hBt : ballScale t < 1 :=
    ballScale_lt_one (by rw [abs_of_nonneg (hs.trans hst)]; exact ht)
  have hB : ballScale s ≤ ballScale t :=
    monotoneOn_ballScale (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst
  obtain ⟨h0, h1⟩ := sub_sqrt_antitone hm (S₁ := 2 - ballScale t) (S₂ := 2 - ballScale s)
    (by nlinarith) (by linarith) (by linarith)
  have hσ := monotoneOn_bendSide (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst
  exact mul_le_mul hσ h1 h0 ((bendSide_nonneg hs).trans hσ)

/-- For `0 ≤ m ≤ 1` the function `t ↦ σ t (S t - √(S t² - m))` is nondecreasing on
`(-1, 1)`. -/
theorem bendSide_mul_defect_le {m s t : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (hs : -1 < s)
    (hst : s ≤ t) (ht : t < 1) :
    bendSide s * ((2 - ballScale s) - Real.sqrt ((2 - ballScale s) ^ 2 - m)) ≤
      bendSide t * ((2 - ballScale t) - Real.sqrt ((2 - ballScale t) ^ 2 - m)) := by
  have h0 : bendSide 0 = 0 := by
    rw [bendSide_of_abs_le (by norm_num)]
    norm_num
  rcases le_total 0 s with h | h
  · exact bendSide_mul_defect_mono hm hm1 h hst ht
  · rcases le_total 0 t with h' | h'
    · have h1 := bendSide_mul_defect_mono hm hm1 le_rfl (neg_nonneg.2 h) (by linarith : -s < 1)
      have h2 := bendSide_mul_defect_mono hm hm1 le_rfl h' ht
      simp only [bendSide_neg, ballScale_neg, h0, zero_mul] at h1 h2
      linarith
    · have h1 := bendSide_mul_defect_mono hm hm1 (neg_nonneg.2 h') (neg_le_neg hst)
        (by linarith : -s < 1)
      simp only [bendSide_neg, ballScale_neg] at h1
      linarith

/-- The middle tube is injective on its domain. -/
theorem injOn_segTube : InjOn segTube tubeDomain := by
  intro p hp q hq h
  have h1 : (segTube p).1 = (segTube q).1 := congrArg Prod.fst h
  have h2 : (segTube p).2.1 = (segTube q).2.1 := congrArg (fun x => x.2.1) h
  have h3 : (segTube p).2.2 = (segTube q).2.2 := congrArg (fun x => x.2.2) h
  rw [segTube_fst_eq hp, segTube_fst_eq hq, ← h2, ← h3] at h1
  have hBp := ballScale_lt_one hp.1
  have hB8 := one_eighth_le_ballScale p.1
  have hm0 : 0 ≤ (segTube p).2.1 ^ 2 + (segTube p).2.2 ^ 2 := by positivity
  have hm1 : (segTube p).2.1 ^ 2 + (segTube p).2.2 ^ 2 ≤ 1 := by
    have e : (segTube p).2.1 ^ 2 + (segTube p).2.2 ^ 2 =
        (2 - ballScale p.1) ^ 2 * ((p.2.1 ^ 2 + p.2.2 ^ 2) / 4) := by
      simp only [segTube]
      ring
    have hab : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 8) ^ 2 := hp.2
    have hS2 : (2 - ballScale p.1) ^ 2 ≤ 4 := by nlinarith
    have hq4 : (p.2.1 ^ 2 + p.2.2 ^ 2) / 4 ≤ 1 / 4 := by
      norm_num at hab
      linarith
    rw [e]
    nlinarith [mul_le_mul hS2 hq4 (by positivity) (by norm_num : (0 : ℝ) ≤ 4)]
  have htp := abs_lt.1 hp.1
  have htq := abs_lt.1 hq.1
  have ht : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · have := bendSide_mul_defect_le hm0 hm1 htp.1 hlt.le htq.2
      linarith
    · exact heq
    · have := bendSide_mul_defect_le hm0 hm1 htq.1 hgt.le htp.2
      linarith
  have hS : 0 < 2 - ballScale p.1 := by linarith
  have e2 : (2 - ballScale p.1) * p.2.1 / 2 = (2 - ballScale q.1) * q.2.1 / 2 := h2
  have e3 : (2 - ballScale p.1) * p.2.2 / 2 = (2 - ballScale q.1) * q.2.2 / 2 := h3
  rw [← ht] at e2 e3
  have ha : p.2.1 = q.2.1 :=
    mul_left_cancel₀ hS.ne'
      (by linarith : (2 - ballScale p.1) * p.2.1 = (2 - ballScale p.1) * q.2.1)
  have hb : p.2.2 = q.2.2 :=
    mul_left_cancel₀ hS.ne'
      (by linarith : (2 - ballScale p.1) * p.2.2 = (2 - ballScale p.1) * q.2.2)
  exact Prod.ext ht (Prod.ext ha hb)

/-! ### The chart of the cap -/

/-- The image of the tube of the unit ball in the cube lies in the open cube. -/
theorem tubeNhd_subset_openCube : tubeNhd ⊆ openCube := by
  rintro _ ⟨p, hp, rfl⟩
  exact cubeTube_mem_openCube hp

/-- The affine map of space which turns the cup of the cube into a cap standing on the bottom
face, between the points `(5/8, 1/2)` and `(3/8, 1/2)`. -/
def capMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 / 4 - p.1 / 2, 1 / 4 + p.2.1 / 2, (1 - p.2.2) / 2)

/-- The inverse of `capMap`. -/
def capInv (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 / 2 - 2 * q.1, 2 * q.2.1 - 1 / 2, 1 - 2 * q.2.2)

/-- The tube of the cap in the cube. -/
def capNhd : Set (ℝ × ℝ × ℝ) :=
  capMap '' tubeNhd

/-- The chart of the cap: the tube of the cap in the cube onto the middle tube of space. -/
def capChart (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  segTube (Function.invFunOn cubeTube tubeDomain (capInv q))

/-- The map `capInv` undoes `capMap`. -/
theorem capInv_capMap (p : ℝ × ℝ × ℝ) : capInv (capMap p) = p := by
  obtain ⟨a, b, c⟩ := p
  simp only [capInv, capMap, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- The map `capMap` undoes `capInv`. -/
theorem capMap_capInv (q : ℝ × ℝ × ℝ) : capMap (capInv q) = q := by
  obtain ⟨a, b, c⟩ := q
  simp only [capInv, capMap, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- The chart of the cap carries the tube of the cap in the cube to the middle tube. -/
theorem capChart_capMap_cubeTube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    capChart (capMap (cubeTube p)) = segTube p := by
  rw [capChart, capInv_capMap, invFunOn_cubeTube hp]

/-- The tube of the cap is the preimage of the tube of the cube under `capInv`. -/
theorem capNhd_eq_preimage : capNhd = capInv ⁻¹' tubeNhd := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_preimage, capInv_capMap]
    exact hx
  · intro hq
    exact ⟨capInv q, hq, capMap_capInv q⟩

/-- The map `capInv` is smooth. -/
theorem contDiff_capInv : ContDiff ℝ ∞ capInv := by
  unfold capInv
  fun_prop

/-- The tube of the cap in the cube is open. -/
theorem isOpen_capNhd : IsOpen capNhd := by
  rw [capNhd_eq_preimage]
  exact isOpen_tubeNhd.preimage contDiff_capInv.continuous

/-- The tube of the cap lies in the lower middle part of the open cube. -/
theorem capNhd_subset :
    capNhd ⊆ {q | 1 / 4 < q.1 ∧ q.1 < 3 / 4 ∧ 1 / 4 < q.2.1 ∧ q.2.1 < 3 / 4 ∧ 0 < q.2.2 ∧
      q.2.2 < 1 / 2} := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := tubeNhd_subset_openCube hx
  simp only at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [capMap] <;> linarith

/-- The chart of the cap is smooth at every point of the tube of the cap. -/
theorem contDiffAt_capChart {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    ContDiffAt ℝ ∞ capChart (capMap (cubeTube p)) := by
  have hi : ContDiffAt ℝ ∞ (Function.invFunOn cubeTube tubeDomain)
      (capInv (capMap (cubeTube p))) := by
    rw [capInv_capMap]
    exact contDiffAt_invFunOn_cubeTube hp
  have hs : ContDiffAt ℝ ∞ segTube
      (Function.invFunOn cubeTube tubeDomain (capInv (capMap (cubeTube p)))) := by
    rw [capInv_capMap, invFunOn_cubeTube hp]
    exact contDiffOn_segTube.contDiffAt (isOpen_tubeDomain.mem_nhds hp)
  exact hs.comp (capMap (cubeTube p)) (hi.comp (capMap (cubeTube p)) contDiff_capInv.contDiffAt)

/-- The chart of the cap is smooth. -/
theorem contDiffOn_capChart : ContDiffOn ℝ ∞ capChart capNhd := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact (contDiffAt_capChart hp).contDiffWithinAt

/-- The chart of the cap is injective. -/
theorem injOn_capChart : InjOn capChart capNhd := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨p', hp', rfl⟩, rfl⟩ h
  rw [capChart_capMap_cubeTube hp, capChart_capMap_cubeTube hp'] at h
  rw [injOn_segTube hp hp' h]

/-- The linear part of `capMap`: the map `u ↦ (-u.1 / 2, u.2.1 / 2, -u.2.2 / 2)`. -/
def capLin : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((-(1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((((1 / 2 : ℝ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((-(1 / 2 : ℝ)) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The values of the linear part of `capMap`. -/
theorem capLin_apply (u : ℝ × ℝ × ℝ) : capLin u = (-u.1 / 2, u.2.1 / 2, -u.2.2 / 2) := by
  simp only [capLin, ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
    smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- The map `capMap` is affine, with linear part `capLin`. -/
theorem hasFDerivAt_capMap (x : ℝ × ℝ × ℝ) : HasFDerivAt capMap capLin x := by
  have h : capMap = fun y => ((3 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) + capLin y := by
    funext y
    rw [capLin_apply]
    simp only [capMap, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, trivial, by ring⟩
  rw [h]
  exact capLin.hasFDerivAt.const_add _

/-- The linear part of `capMap` multiplies the determinant of three vectors by `1/8`. -/
theorem det3_capLin (a b c : ℝ × ℝ × ℝ) :
    det3 (capLin a) (capLin b) (capLin c) = 1 / 8 * det3 a b c := by
  simp only [capLin_apply, det3]
  ring

/-- The chain rule along the cap. -/
theorem fderiv_capChart_comp {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ capChart (capMap (cubeTube p))
        (-(fderiv ℝ cubeTube p v).1 / 2, (fderiv ℝ cubeTube p v).2.1 / 2,
          -(fderiv ℝ cubeTube p v).2.2 / 2) =
      fderiv ℝ segTube p v := by
  have hc : HasFDerivAt cubeTube (fderiv ℝ cubeTube p) p :=
    (contDiff_cubeTube.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hm : HasFDerivAt (capMap ∘ cubeTube) (capLin.comp (fderiv ℝ cubeTube p)) p :=
    (hasFDerivAt_capMap (cubeTube p)).comp p hc
  have hk : HasFDerivAt capChart (fderiv ℝ capChart (capMap (cubeTube p)))
      (capMap (cubeTube p)) :=
    ((contDiffAt_capChart hp).differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (capChart ∘ (capMap ∘ cubeTube))
      ((fderiv ℝ capChart (capMap (cubeTube p))).comp (capLin.comp (fderiv ℝ cubeTube p))) p :=
    hk.comp p hm
  have heq : capChart ∘ (capMap ∘ cubeTube) =ᶠ[𝓝 p] segTube := by
    filter_upwards [isOpen_tubeDomain.mem_nhds hp] with p' hp'
    exact capChart_capMap_cubeTube hp'
  rw [← heq.fderiv_eq, hcomp.fderiv, ← capLin_apply]
  rfl

/-- The derivative of the chart of the cap has positive determinant. -/
theorem det3_fderiv_capChart_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < det3 (fderiv ℝ capChart (capMap (cubeTube p)) (1, 0, 0))
      (fderiv ℝ capChart (capMap (cubeTube p)) (0, 1, 0))
      (fderiv ℝ capChart (capMap (cubeTube p)) (0, 0, 1)) := by
  have h := det3_map (fderiv ℝ capChart (capMap (cubeTube p)))
    (capLin (fderiv ℝ cubeTube p (1, 0, 0))) (capLin (fderiv ℝ cubeTube p (0, 1, 0)))
    (capLin (fderiv ℝ cubeTube p (0, 0, 1)))
  rw [capLin_apply, capLin_apply, capLin_apply, fderiv_capChart_comp hp,
    fderiv_capChart_comp hp, fderiv_capChart_comp hp, ← capLin_apply, ← capLin_apply,
    ← capLin_apply, det3_capLin] at h
  have hb := det3_fderiv_segTube_pos hp
  rw [h] at hb
  have hc : 0 < 1 / 8 * det3 (fderiv ℝ cubeTube p (1, 0, 0)) (fderiv ℝ cubeTube p (0, 1, 0))
      (fderiv ℝ cubeTube p (0, 0, 1)) :=
    mul_pos (by norm_num) (det3_fderiv_cubeTube_pos hp)
  exact (mul_pos_iff_of_pos_right hc).1 hb

/-- The chart of the cap preserves the orientation of space. -/
theorem preservesAt_capChart {q : ℝ × ℝ × ℝ} (hq : q ∈ capNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) capChart q := by
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hq
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) capChart
      (capMap (cubeTube p)) ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ capChart (capMap (cubeTube p))
        ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have h := det_spaceCoord_eq_det3 fun i =>
    fderiv ℝ capChart (capMap (cubeTube p)) ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [ofEquivFun_spaceCoord_apply.1, ofEquivFun_spaceCoord_apply.2.1,
    ofEquivFun_spaceCoord_apply.2.2] at h
  refine lt_of_lt_of_eq (det3_fderiv_capChart_pos hp) ?_
  exact h.symm.trans (congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun.symm)

end CGP.Pants
