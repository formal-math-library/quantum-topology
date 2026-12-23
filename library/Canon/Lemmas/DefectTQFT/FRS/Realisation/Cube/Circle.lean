/-
A circle of the plane opened to the top edge of the unit square.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Polar
import Canon.Lemmas.DefectTQFT.FRS.OrientedPlane
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Order.Field

/-!
# Opening a circle to the top edge of the square

A closed set of the plane meets a circle in finitely many points, at each of them along one arc
across the circle.  The fractional linear map which takes the line to the circle without a gap,
followed by a shear which makes the arcs vertical near the line and a change of the scales, is an
embedding of the plane `(y, t)` under which the part of the set in the disc lies in the unit square
and leaves it upwards along straight lines.

## Main results

* `DefectTQFT.FRS.exists_circleMap`: the embedding.
-/

open Set Filter Metric Function
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane dir)

/-! ### The map of the half planes to the disc -/

/-- The denominator of the fractional linear map. -/
def discDenom (w : ℝ × ℝ) : ℝ :=
  w.1 ^ 2 + (w.2 - 1) ^ 2

/-- The fractional linear map from the lower half plane onto the unit disc, the upper one going
outside, followed by the scaling `r` and the turn `φ` about `c`; for `σ = -1` the line is run
backwards. -/
def discMap (c : Plane) (r φ σ : ℝ) (w : ℝ × ℝ) : Plane :=
  c + (r * ((w.1 ^ 2 + w.2 ^ 2 - 1) / discDenom w)) • dir φ +
    (r * (2 * σ * w.1 / discDenom w)) • dir (φ + Real.pi / 2)

/-- The inverse of the map. -/
def discInv (c : Plane) (r φ σ : ℝ) (z : Plane) : ℝ × ℝ :=
  let m₁ := ((z - c) 0 * Real.cos φ + (z - c) 1 * Real.sin φ) / r
  let m₂ := (-((z - c) 0) * Real.sin φ + (z - c) 1 * Real.cos φ) / r
  (2 * σ * m₂ / ((m₁ - 1) ^ 2 + m₂ ^ 2), (m₁ ^ 2 + m₂ ^ 2 - 1) / ((m₁ - 1) ^ 2 + m₂ ^ 2))

variable {c : Plane} {r φ σ : ℝ}

/-- The first coordinate of the map. -/
theorem discMap_zero (w : ℝ × ℝ) : (discMap c r φ σ w - c) 0 =
    r * ((w.1 ^ 2 + w.2 ^ 2 - 1) / discDenom w) * Real.cos φ -
      r * (2 * σ * w.1 / discDenom w) * Real.sin φ := by
  simp [discMap, Real.cos_add_pi_div_two]
  ring

/-- The second coordinate of the map. -/
theorem discMap_one (w : ℝ × ℝ) : (discMap c r φ σ w - c) 1 =
    r * ((w.1 ^ 2 + w.2 ^ 2 - 1) / discDenom w) * Real.sin φ +
      r * (2 * σ * w.1 / discDenom w) * Real.cos φ := by
  simp [discMap, Real.sin_add_pi_div_two]
  ring

/-- The denominator is positive below height `1`. -/
theorem discDenom_pos {w : ℝ × ℝ} (h : w.2 < 1) : 0 < discDenom w := by
  have : 0 < (w.2 - 1) ^ 2 := by nlinarith
  rw [discDenom]
  nlinarith [sq_nonneg w.1]

/-- The square of the distance from the centre. -/
theorem dist_sq_discMap (hσ : σ ^ 2 = 1) {w : ℝ × ℝ} (h : w.2 < 1) :
    dist (discMap c r φ σ w) c ^ 2 = r ^ 2 * (1 + 4 * w.2 / discDenom w) := by
  have hD := (discDenom_pos h).ne'
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, discMap_zero, discMap_one]
  have hcs := Real.sin_sq_add_cos_sq φ
  field_simp
  rw [discDenom]
  linear_combination r ^ 2 * ((w.1 ^ 2 + w.2 ^ 2 - 1) ^ 2 + 4 * σ ^ 2 * w.1 ^ 2) * hcs +
    4 * r ^ 2 * w.1 ^ 2 * hσ

/-- The inverse undoes the map. -/
theorem discInv_discMap (hr : r ≠ 0) (hσ : σ ^ 2 = 1) {w : ℝ × ℝ} (h : w.2 < 1) :
    discInv c r φ σ (discMap c r φ σ w) = w := by
  have hD := (discDenom_pos h).ne'
  have hcs := Real.sin_sq_add_cos_sq φ
  simp only [discInv, discMap_zero, discMap_one]
  set f := (w.1 ^ 2 + w.2 ^ 2 - 1) / discDenom w with hf
  set g := 2 * σ * w.1 / discDenom w with hg
  rw [show ((r * f * Real.cos φ - r * g * Real.sin φ) * Real.cos φ +
      (r * f * Real.sin φ + r * g * Real.cos φ) * Real.sin φ) / r = f by
    rw [div_eq_iff hr]; linear_combination r * f * hcs,
    show (-(r * f * Real.cos φ - r * g * Real.sin φ) * Real.sin φ +
      (r * f * Real.sin φ + r * g * Real.cos φ) * Real.cos φ) / r = g by
    rw [div_eq_iff hr]; linear_combination r * g * hcs]
  have hf1 : f - 1 = 2 * (w.2 - 1) / discDenom w := by
    rw [hf, div_sub_one hD, discDenom]; ring
  have hsum : (f - 1) ^ 2 + g ^ 2 = 4 / discDenom w := by
    rw [hf1, hg]
    field_simp
    rw [discDenom]
    linear_combination 4 * w.1 ^ 2 * hσ
  have hnum : f ^ 2 + g ^ 2 - 1 = 4 * w.2 / discDenom w := by
    rw [hf, hg]
    field_simp
    rw [discDenom]
    linear_combination 4 * w.1 ^ 2 * hσ
  rw [hsum, hnum, hg]
  refine Prod.ext ?_ ?_ <;> field_simp
  linear_combination 4 * w.1 * hσ

/-- The inverse is smooth away from the gap. -/
theorem contDiffAt_discInv (hr : r ≠ 0) {z : Plane} (hz : z ≠ c + r • dir φ) :
    ContDiffAt ℝ ∞ (discInv c r φ σ) z := by
  set m₁ := ((z - c) 0 * Real.cos φ + (z - c) 1 * Real.sin φ) / r with h₁
  set m₂ := (-((z - c) 0) * Real.sin φ + (z - c) 1 * Real.cos φ) / r with h₂
  have hcs := Real.sin_sq_add_cos_sq φ
  have hne : (m₁ - 1) ^ 2 + m₂ ^ 2 ≠ 0 := fun e => hz <| by
    have e1 : m₁ = 1 := by nlinarith [sq_nonneg (m₁ - 1), sq_nonneg m₂]
    have e2 : m₂ = 0 := by nlinarith [sq_nonneg (m₁ - 1), sq_nonneg m₂]
    rw [h₁, div_eq_iff hr, one_mul] at e1
    rw [h₂, div_eq_iff hr, zero_mul] at e2
    have x0 : (z - c) 0 = r * Real.cos φ := by
      linear_combination Real.cos φ * e1 - Real.sin φ * e2 - (z - c) 0 * hcs
    have x1 : (z - c) 1 = r * Real.sin φ := by
      linear_combination Real.sin φ * e1 + Real.cos φ * e2 - (z - c) 1 * hcs
    rw [← sub_eq_iff_eq_add']
    ext i
    fin_cases i
    · simpa using x0
    · simpa using x1
  have hc0 : ∀ i, ContDiff ℝ ∞ fun z : Plane => (z - c) i := fun i =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).comp (contDiff_id.sub contDiff_const)
  have k1 : ContDiff ℝ ∞ fun z : Plane =>
      ((z - c) 0 * Real.cos φ + (z - c) 1 * Real.sin φ) / r :=
    (((hc0 0).mul contDiff_const).add ((hc0 1).mul contDiff_const)).div_const r
  have k2 : ContDiff ℝ ∞ fun z : Plane =>
      (-((z - c) 0) * Real.sin φ + (z - c) 1 * Real.cos φ) / r :=
    (((hc0 0).neg.mul contDiff_const).add ((hc0 1).mul contDiff_const)).div_const r
  have kD := (((k1.sub (contDiff_const (c := (1 : ℝ)))).pow 2).add (k2.pow 2)).contDiffAt (x := z)
  exact ((contDiff_const.mul k2).contDiffAt.div kD hne).prodMk
    ((((k1.pow 2).add (k2.pow 2)).sub contDiff_const).contDiffAt.div kD hne)

/-- The map undoes the inverse away from the gap, below height `1`. -/
theorem discMap_discInv (hr : r ≠ 0) (hσ : σ ^ 2 = 1) {z : Plane} (hz : z ≠ c + r • dir φ) :
    discMap c r φ σ (discInv c r φ σ z) = z := by
  set m₁ := ((z - c) 0 * Real.cos φ + (z - c) 1 * Real.sin φ) / r with h₁
  set m₂ := (-((z - c) 0) * Real.sin φ + (z - c) 1 * Real.cos φ) / r with h₂
  have hcs := Real.sin_sq_add_cos_sq φ
  have hne : (m₁ - 1) ^ 2 + m₂ ^ 2 ≠ 0 := fun e => hz <| by
    have e1 : m₁ = 1 := by nlinarith [sq_nonneg (m₁ - 1), sq_nonneg m₂]
    have e2 : m₂ = 0 := by nlinarith [sq_nonneg (m₁ - 1), sq_nonneg m₂]
    rw [h₁, div_eq_iff hr, one_mul] at e1
    rw [h₂, div_eq_iff hr, zero_mul] at e2
    have x0 : (z - c) 0 = r * Real.cos φ := by
      linear_combination Real.cos φ * e1 - Real.sin φ * e2 - (z - c) 0 * hcs
    have x1 : (z - c) 1 = r * Real.sin φ := by
      linear_combination Real.sin φ * e1 + Real.cos φ * e2 - (z - c) 1 * hcs
    rw [← sub_eq_iff_eq_add']
    ext i
    fin_cases i
    · simpa using x0
    · simpa using x1
  set D := (m₁ - 1) ^ 2 + m₂ ^ 2 with hD
  have hw : discInv c r φ σ z = (2 * σ * m₂ / D, (m₁ ^ 2 + m₂ ^ 2 - 1) / D) := rfl
  have hden : discDenom (discInv c r φ σ z) = 4 / D := by
    rw [hw, discDenom]
    field_simp
    rw [hD]
    linear_combination 4 * m₂ ^ 2 * hσ
  have hf : ((discInv c r φ σ z).1 ^ 2 + (discInv c r φ σ z).2 ^ 2 - 1) /
      discDenom (discInv c r φ σ z) = m₁ := by
    rw [hden, hw]
    field_simp
    rw [hD]
    linear_combination 4 * m₂ ^ 2 * hσ
  have hg : 2 * σ * (discInv c r φ σ z).1 / discDenom (discInv c r φ σ z) = m₂ := by
    rw [hden, hw]
    field_simp
    linear_combination 4 * m₂ * hσ
  refine sub_left_injective (b := c) ?_
  ext i
  fin_cases i
  · show (discMap c r φ σ _ - c) 0 = (z - c) 0
    rw [discMap_zero, hf, hg, h₁, h₂]
    field_simp
    linear_combination (z - c) 0 * hcs
  · show (discMap c r φ σ _ - c) 1 = (z - c) 1
    rw [discMap_one, hf, hg, h₁, h₂]
    field_simp
    linear_combination (z - c) 1 * hcs

/-- Below height `1` the map is smooth, and its derivative multiplies areas by a factor whose
sign is that of `σ`. -/
theorem discMap_area (hr : r ≠ 0) {w : ℝ × ℝ} (h : w.2 < 1) :
    ContDiffAt ℝ ∞ (discMap c r φ σ) w ∧ ∃ μ > (0 : ℝ), ∀ u v : ℝ × ℝ,
      area (fderiv ℝ (discMap c r φ σ) w u) (fderiv ℝ (discMap c r φ σ) w v) =
        σ * μ * (u.1 * v.2 - u.2 * v.1) := by
  have hD := (discDenom_pos h).ne'
  have hden : HasFDerivAt discDenom ((2 * w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * (w.2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
    have := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).pow 2).add
      (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).sub_const 1).pow 2)
    refine this.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  have hA : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2 - 1)
      ((2 * w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      w := by
    have := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).pow 2)).sub_const 1
    refine this.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  have hB : HasFDerivAt (fun w : ℝ × ℝ => 2 * σ * w.1)
      ((2 * σ) • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    hasFDerivAt_fst.const_mul (2 * σ)
  have hi := (hasDerivAt_inv hD).comp_hasFDerivAt w hden
  have hf := hA.fun_mul hi
  have hg := hB.fun_mul hi
  have hM := (((hf.const_mul r).smul_const (dir φ)).const_add c).add
    ((hg.const_mul r).smul_const (dir (φ + Real.pi / 2)))
  refine ⟨?_, 4 * r ^ 2 / discDenom w ^ 2, by positivity, fun u v => ?_⟩
  · have hd : ContDiff ℝ ∞ discDenom := by unfold discDenom; fun_prop
    exact ((contDiffAt_const.add ((contDiffAt_const.mul ((ContDiff.contDiffAt (by fun_prop)).div
      hd.contDiffAt hD)).smul contDiffAt_const)).add
      ((contDiffAt_const.mul ((ContDiff.contDiffAt (by fun_prop)).div hd.contDiffAt hD)).smul
        contDiffAt_const))
  · have hM' : HasFDerivAt (discMap c r φ σ) _ w :=
      hM.congr_of_eventuallyEq (Eventually.of_forall fun w => by
        simp [discMap, div_eq_mul_inv])
    rw [hM'.fderiv]
    simp [area, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    field_simp
    have hcs := Real.sin_sq_add_cos_sq φ
    rw [discDenom]
    linear_combination (4 * σ * (u.1 * v.2 - u.2 * v.1) *
      (w.1 ^ 2 + (w.2 - 1) ^ 2) ^ 2) * hcs

/-- The distance of a point of height below `1` from the gap. -/
theorem dist_sq_discMap_gap (hσ : σ ^ 2 = 1) {w : ℝ × ℝ} (h : w.2 < 1) :
    dist (discMap c r φ σ w) (c + r • dir φ) ^ 2 = r ^ 2 * (4 / discDenom w) := by
  have hD := (discDenom_pos h).ne'
  have e : ∀ i, (discMap c r φ σ w - (c + r • dir φ)) i =
      (discMap c r φ σ w - c) i - r * dir φ i := fun i => by simp [sub_sub]
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, e, e, discMap_zero, discMap_one,
    Net.dir_zero_apply, Net.dir_one_apply]
  have hcs := Real.sin_sq_add_cos_sq φ
  field_simp
  rw [discDenom]
  linear_combination r ^ 2 * (4 * (w.2 - 1) ^ 2 + 4 * σ ^ 2 * w.1 ^ 2) * hcs +
    4 * r ^ 2 * w.1 ^ 2 * hσ

/-- Points of height below `1` go apart from the gap. -/
theorem discMap_ne_gap (hr : r ≠ 0) (hσ : σ ^ 2 = 1) {w : ℝ × ℝ} (h : w.2 < 1) :
    discMap c r φ σ w ≠ c + r • dir φ := fun e => by
  have h' := dist_sq_discMap_gap (c := c) (r := r) (φ := φ) hσ h
  rw [e, dist_self, zero_pow two_ne_zero] at h'
  exact (mul_ne_zero (pow_ne_zero 2 hr) (div_ne_zero four_ne_zero (discDenom_pos h).ne')) h'.symm

/-- A point of the closed disc other than the gap has height at most `0`. -/
theorem discInv_nonpos (hr : 0 < r) {z : Plane} (hz : dist z c ≤ r) :
    (discInv c r φ σ z).2 ≤ 0 := by
  have hcs := Real.sin_sq_add_cos_sq φ
  have hd : dist z c ^ 2 = (z - c) 0 ^ 2 + (z - c) 1 ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  rw [div_pow, div_pow, ← add_div, sub_nonpos, div_le_one (by positivity)]
  refine le_of_eq_of_le ?_ (pow_le_pow_left₀ dist_nonneg hz 2)
  linear_combination ((z - c) 0 ^ 2 + (z - c) 1 ^ 2) * hcs - hd

/-! ### An arc across the circle -/

/-- An arc across the circle is, in the coordinates below height `1`, a graph over the height near
its point on the line. -/
theorem exists_graph_of_crossing (hr : r ≠ 0) (hσ : σ ^ 2 = 1) {G : Set Plane} {a : ℝ}
    {γ : ℝ → Plane} (hγev : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) (hγ0 : γ 0 = discMap c r φ σ (a, 0))
    (hout : 0 < ⟪deriv γ 0, γ 0 - c⟫)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hloc : ∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 (γ 0), z ∈ G ↔ ∃ s, |s| < η ∧ γ s = z) :
    ∃ h : ℝ → ℝ, (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ h t) ∧ h 0 = a ∧
      ∀ᶠ w in 𝓝 (a, (0 : ℝ)), discMap c r φ σ w ∈ G ↔ w.1 = h w.2 := by
  have hγ := hγev.self_of_nhds
  have h1 : (a, (0 : ℝ)).2 < 1 := zero_lt_one
  have hne : γ 0 ≠ c + r • dir φ := hγ0 ▸ discMap_ne_gap hr hσ h1
  set Φ : ℝ → ℝ × ℝ := discInv c r φ σ ∘ γ with hΦdef
  have hΦ0 : Φ 0 = (a, 0) := by
    simp [hΦdef, hγ0, discInv_discMap hr hσ h1]
  have hΦ : ContDiffAt ℝ ∞ Φ 0 := (contDiffAt_discInv hr hne).comp 0 hγ
  have hT : ContDiffAt ℝ ∞ (fun s => (Φ s).2) 0 := contDiff_snd.contDiffAt.comp 0 hΦ
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ≠ c + r • dir φ ∧ (Φ s).2 < 1 :=
    (hγ.continuousAt.eventually_ne hne).and
      (hT.continuousAt.eventually_lt continuousAt_const (by simp [hΦ0]))
  have hdist : ∀ᶠ s in 𝓝 (0 : ℝ),
      ‖γ s - c‖ ^ 2 = r ^ 2 * (1 + 4 * (Φ s).2 / discDenom (Φ s)) := by
    filter_upwards [hev] with s hs
    rw [← dist_eq_norm, ← dist_sq_discMap (c := c) (φ := φ) hσ hs.2]
    simp [hΦdef, discMap_discInv hr hσ hs.1]
  set m := deriv (fun s => (Φ s).2) 0 with hm
  have hd1 : HasDerivAt (fun s => (Φ s).2) m 0 := (hT.differentiableAt (by simp)).hasDerivAt
  have hdc : ContDiff ℝ ∞ discDenom := by unfold discDenom; fun_prop
  have hd2 := ((hdc.contDiffAt.comp 0 hΦ).differentiableAt (by simp)).hasDerivAt
  have hD0 : discDenom (Φ 0) ≠ 0 := by rw [hΦ0]; exact (discDenom_pos h1).ne'
  have hright := (((hd1.const_mul 4).fun_div hd2 hD0).const_add 1).const_mul (r ^ 2)
  have hleft := ((hγ.differentiableAt (by simp)).hasDerivAt.sub_const c).norm_sq
  have hm0 := (hleft.congr_of_eventuallyEq
    (hdist.mono fun s hs => (by simpa [Function.comp_apply] using hs.symm))).unique hright
  have hmne : m ≠ 0 := fun e => by
    rw [e, real_inner_comm] at hm0
    simp [hΦ0] at hm0
    linarith [hout]
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 m hmne)
  have hf' : HasFDerivAt (fun s => (Φ s).2) (f' : ℝ →L[ℝ] ℝ) 0 := by
    refine hd1.hasFDerivAt.congr_fderiv ?_
    ext
    simp [f']
  set e := hT.toOpenPartialHomeomorph _ hf' (by simp) with he
  have h0 : (0 : ℝ) ∈ e.source := hT.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hinv : ContDiffAt ℝ ∞ e.symm ((fun s => (Φ s).2) 0) := hT.to_localInverse hf' (by simp)
  have hee : ∀ s, e s = (Φ s).2 := fun s => by rw [he]; rfl
  have hsymm0 : e.symm 0 = 0 := by
    have := e.left_inv h0
    rwa [hee, hΦ0] at this
  rw [show (fun s => (Φ s).2) 0 = 0 by simp [hΦ0]] at hinv
  refine ⟨fun t => (Φ (e.symm t)).1, ?_, by simp [hsymm0, hΦ0], ?_⟩
  · have hderiv : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (fun s => (Φ s).2) s ≠ 0 := by
      have hc : ContinuousAt (fun s => fderiv ℝ (fun s => (Φ s).2) s 1) 0 :=
        ((hT.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
      simpa [fderiv_apply_one_eq_deriv] using hc.eventually_ne (by simpa [fderiv_apply_one_eq_deriv] using hmne)
    have hgood : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ Φ s ∧ deriv (fun s => (Φ s).2) s ≠ 0 := by
      filter_upwards [hγev, hev, hderiv] with s h1 h2 h3
      exact ⟨(contDiffAt_discInv hr h2.1).comp s h1, h3⟩
    have hc : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa [hsymm0] using hinv.continuousAt.tendsto
    filter_upwards [hc.eventually hgood, e.open_target.eventually_mem
      (by simpa [hee, hΦ0] using e.map_source h0)] with t ⟨h1, h2⟩ ht
    have h1T : ContDiffAt ℝ ∞ e (e.symm t) := by
      rw [show (e : ℝ → ℝ) = _ from funext hee]
      exact contDiff_snd.contDiffAt.comp _ h1
    refine contDiff_fst.contDiffAt.comp t (h1.comp t (e.contDiffAt_symm ht
      (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h2)) ?_ h1T))
    rw [show (e : ℝ → ℝ) = _ from funext hee]
    refine ((contDiff_snd.contDiffAt.comp _ h1).differentiableAt
      (by simp)).hasDerivAt.hasFDerivAt.congr_fderiv ?_
    ext
    simp
    rfl
  obtain ⟨η₁, hη₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hev.and (e.open_source.eventually_mem h0))
  set η := min η₁ (η₀ / 2)
  have hη : η ∈ Ioo 0 η₀ :=
    ⟨lt_min hη₁ (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hM : ContinuousAt (discMap c r φ σ) (a, 0) := (discMap_area hr h1).1.continuousAt
  have hz := hloc η hη
  rw [hγ0] at hz
  have h0t : (0 : ℝ) ∈ e.target := by
    have := e.map_source h0
    rwa [hee, hΦ0] at this
  have hs : ∀ᶠ w in 𝓝 (a, (0 : ℝ)), w.2 < 1 ∧ w.2 ∈ e.target ∧ |e.symm w.2| < η := by
    have hc : ContinuousAt (fun w : ℝ × ℝ => e.symm w.2) (a, 0) :=
      ContinuousAt.comp (g := e.symm) hinv.continuousAt continuousAt_snd
    refine (continuousAt_snd.eventually_lt continuousAt_const h1).and
      (((continuousAt_snd (p := (a, (0 : ℝ)))).eventually (e.open_target.eventually_mem h0t)).and
        (hc.abs.eventually_lt continuousAt_const ?_))
    simp [hsymm0, hη.1]
  filter_upwards [hM.eventually hz, hs] with w hw ⟨hw1, hwt, hwη⟩
  rw [hw]
  have hmem : ∀ s, |s| < η → (γ s ≠ c + r • dir φ ∧ (Φ s).2 < 1) ∧ s ∈ e.source := fun s hs =>
    hball s (by simpa using hs.trans_le (min_le_left _ _))
  constructor
  · rintro ⟨s, hs, hsw⟩
    have hΦs : Φ s = w := by rw [hΦdef, Function.comp_apply, hsw, discInv_discMap hr hσ hw1]
    have : e.symm w.2 = s := by rw [← hΦs, ← hee, e.left_inv (hmem s hs).2]
    simp [this, hΦs]
  · intro h
    refine ⟨e.symm w.2, hwη, ?_⟩
    have hΦs : Φ (e.symm w.2) = w := by
      refine Prod.ext h.symm ?_
      rw [← hee, e.right_inv hwt]
    rw [← discMap_discInv hr hσ (hmem _ hwη).1.1]
    exact congrArg _ hΦs

/-! ### The shear -/

/-- The shear of the line: the sum of the shifts `e i t` cut off around the places. -/
def shear {n : ℕ} (β e : Fin n → ℝ → ℝ) (y t : ℝ) : ℝ :=
  y + ∑ i, β i y * e i t

/-- With small shifts the shear is increasing and has positive derivative. -/
theorem shear_hasDerivAt {n : ℕ} {β e : Fin n → ℝ → ℝ} (hβ : ∀ i, ContDiff ℝ ∞ (β i)) {B : ℝ}
    (hB : ∀ i y, |deriv (β i) y| ≤ B) (he : ∀ i t, |e i t| * ((n + 1) * (B + 1)) ≤ 1 / 2)
    (t : ℝ) : StrictMono (fun y => shear β e y t) ∧
      ∀ y, ∃ d > (0 : ℝ), HasDerivAt (fun y => shear β e y t) d y := by
  have hd : ∀ y, HasDerivAt (fun y => shear β e y t)
      (1 + ∑ i, deriv (β i) y * e i t) y := fun y =>
    (hasDerivAt_id y).fun_add (HasDerivAt.fun_sum fun i _ =>
      (((hβ i).differentiable (by simp)).differentiableAt.hasDerivAt.mul_const (e i t)))
  have hpos : ∀ y, 0 < 1 + ∑ i, deriv (β i) y * e i t := fun y => by
    have h1 : |∑ i, deriv (β i) y * e i t| ≤ ∑ _i : Fin n, (1 / 2) / ((n : ℝ) + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, le_div_iff₀ (by positivity)]
      have hB' : |deriv (β i) y| ≤ B + 1 := (hB i y).trans (by linarith)
      calc |deriv (β i) y| * |e i t| * ((n : ℝ) + 1)
          ≤ (B + 1) * |e i t| * ((n : ℝ) + 1) := by gcongr
        _ = |e i t| * ((n + 1) * (B + 1)) := by ring
        _ ≤ 1 / 2 := he i t
    have h2 : ∑ _i : Fin n, (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
        div_le_iff₀ (by positivity)]
      linarith
    linarith [neg_abs_le (∑ i, deriv (β i) y * e i t)]
  exact ⟨strictMono_of_deriv_pos fun y => (hd y).deriv ▸ hpos y, fun y => ⟨_, hpos y, hd y⟩⟩

/-- Points of height at most `0` go to the closed disc, those of negative height to the open
one. -/
theorem dist_discMap_le (hr : 0 < r) (hσ : σ ^ 2 = 1) {w : ℝ × ℝ} (hw : w.2 ≤ 0) :
    dist (discMap c r φ σ w) c ≤ r ∧ (w.2 < 0 → dist (discMap c r φ σ w) c < r) ∧
      (w.2 = 0 → dist (discMap c r φ σ w) c = r) := by
  have hD := discDenom_pos (hw.trans_lt one_pos)
  have h := dist_sq_discMap (c := c) (r := r) (φ := φ) hσ (hw.trans_lt one_pos)
  have h4 : 4 * w.2 / discDenom w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
  refine ⟨(pow_le_pow_iff_left₀ dist_nonneg hr.le two_ne_zero).1 (by rw [h]; nlinarith),
    fun hlt => (pow_lt_pow_iff_left₀ dist_nonneg hr.le two_ne_zero).1 ?_, fun h0 => ?_⟩
  · have : 4 * w.2 / discDenom w < 0 := div_neg_of_neg_of_pos (by linarith) hD
    rw [h]
    nlinarith [pow_pos hr 2]
  · rw [h0, mul_zero, zero_div, add_zero, mul_one] at h
    exact (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 h

/-- Points near the line go near the circle. -/
theorem dist_sq_discMap_mem (hσ : σ ^ 2 = 1) {w : ℝ × ℝ} (hw : |w.2| < 1 / 2) :
    dist (discMap c r φ σ w) c ^ 2 ∈
      Icc (r ^ 2 * (1 - 16 * |w.2|)) (r ^ 2 * (1 + 16 * |w.2|)) := by
  obtain ⟨ht1, ht2⟩ := abs_lt.1 hw
  have hlt : w.2 < 1 := by linarith
  have hD : 1 / 4 ≤ discDenom w := by rw [discDenom]; nlinarith [sq_nonneg w.1]
  rw [dist_sq_discMap hσ hlt]
  have h4 : |4 * w.2 / discDenom w| ≤ 16 * |w.2| := by
    rw [abs_div, abs_of_pos (discDenom_pos hlt), abs_mul, abs_of_pos four_pos,
      div_le_iff₀ (discDenom_pos hlt)]
    nlinarith [abs_nonneg w.2]
  obtain ⟨h4a, h4b⟩ := abs_le.1 h4
  constructor <;> nlinarith [sq_nonneg r]

/-- A shear of the line, depending on the height, which makes given graphs over the height the
verticals near height `0` and is the identity away from their places. -/
theorem exists_straightShear {n : ℕ} {b : Fin n → ℝ} (hb : Injective b) {h : Fin n → ℝ → ℝ}
    (hh : ∀ i, ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ (h i) t) (hh0 : ∀ i, h i 0 = b i) {κ₀ ρ₀ : ℝ}
    (hκ₀ : 0 < κ₀) (hρ₀ : 0 < ρ₀) :
    ∃ (S : ℝ → ℝ → ℝ) (κ : ℝ), 0 < κ ∧ κ ≤ κ₀ ∧ ContDiff ℝ ∞ (uncurry S) ∧
      (∀ t, StrictMono (fun y => S y t) ∧
        ∀ y, ∃ d > (0 : ℝ), HasDerivAt (fun y => S y t) d y) ∧
      (∀ y t, (∀ i, ρ₀ ≤ |y - b i|) → S y t = y) ∧
      ∀ i t, |t| ≤ κ → S (b i) t = h i t := by
  classical
  obtain ⟨ρ, ⟨hρ, hρle⟩, hρsep⟩ : ∃ ρ : ℝ, (0 < ρ ∧ 2 * ρ ≤ ρ₀) ∧
      ∀ i j, i ≠ j → 2 * ρ ≤ |b j - b i| := by
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ |b j - b i| := by
      simp only [eventually_all]
      intro i j hij
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      refine ((continuous_const_mul (2 : ℝ)).continuousAt.eventually_lt continuousAt_const ?_).mono
        fun _ h => h.le
      simpa using sub_ne_zero.2 fun e => hij (hb e).symm
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ 2 * ρ ≤ ρ₀ := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (half_pos hρ₀)] with ρ h h'
      exact ⟨h, by linarith [h'.2]⟩
    exact (h1.and hev).exists
  let bump : ContDiffBump (0 : ℝ) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  set β : Fin n → ℝ → ℝ := fun i y => bump (y - b i) with hβ
  have hβs : ∀ i, ContDiff ℝ ∞ (β i) := fun i =>
    bump.contDiff.comp (contDiff_id.sub contDiff_const)
  have hβzero : ∀ i y, 2 * ρ ≤ |y - b i| → β i y = 0 := fun i y hy =>
    bump.zero_of_le_dist (by simpa [dist_eq_norm] using hy)
  have hβone : ∀ i j, β i (b j) = if i = j then 1 else 0 := fun i j => by
    split_ifs with hij
    · rw [hij]
      exact bump.one_of_mem_closedBall (by simp [bump, hρ.le])
    · exact hβzero _ _ (hρsep i j hij)
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ i y, |deriv (β i) y| ≤ B := by
    have hcs : ∀ i, HasCompactSupport (β i) := fun i => by
      refine HasCompactSupport.intro (isCompact_Icc (a := b i - 2 * ρ) (b := b i + 2 * ρ))
        fun y hy => hβzero i y (le_of_not_gt fun h => hy ?_)
      have := abs_lt.1 h
      constructor <;> linarith
    have hex : ∀ i, ∃ B, ∀ y, ‖deriv (β i) y‖ ≤ B := fun i =>
      (hcs i).deriv.exists_bound_of_continuous ((hβs i).continuous_deriv (by simp))
    choose B hB using hex
    exact ⟨∑ i, |B i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i y =>
      ((hB i y).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i))⟩
  set C := ((n : ℝ) + 1) * (B + 1) with hC
  have harcs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ContDiffAt ℝ ∞ (h i) t ∧ |h i t - b i| * C < 1 / 2 := by
    refine eventually_all.2 fun i => (hh i).and ?_
    exact ((((hh i).self_of_nhds.continuousAt.sub continuousAt_const).abs.mul
      continuousAt_const).eventually_lt continuousAt_const (by simp [hh0]))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 harcs
  set δ := min δ₀ (3 * κ₀) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have harc : ∀ t, |t| < δ → ∀ i, ContDiffAt ℝ ∞ (h i) t ∧ |h i t - b i| * C < 1 / 2 :=
    fun t ht => hball t (by simpa using ht.trans_le (min_le_left _ _))
  set κ := δ / 3 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκle : κ ≤ κ₀ := by rw [hκ, hδdef]; linarith [min_le_right δ₀ (3 * κ₀)]
  -- the shifts
  let χ : ContDiffBump (0 : ℝ) := ⟨κ, 2 * κ, hκ0, by linarith⟩
  set e : Fin n → ℝ → ℝ := fun i t => χ t * (h i t - b i) with he
  have hχ0 : ∀ t, 2 * κ ≤ |t| → χ t = 0 := fun t ht => χ.zero_of_le_dist (by simpa using ht)
  have hes : ∀ i, ContDiff ℝ ∞ (e i) := fun i => contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : |t| < δ
    · exact χ.contDiff.contDiffAt.mul ((harc t ht i).1.sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 2 * κ < |t| by rw [hκ]; linarith))] with u hu
      simp [he, hχ0 u (le_of_lt hu)]
  have hesmall : ∀ i t, |e i t| * C ≤ 1 / 2 := fun i t => by
    by_cases ht : |t| < δ
    · refine le_trans ?_ (harc t ht i).2.le
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [he, abs_mul, abs_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
    · simp [he, hχ0 t (by rw [hκ]; linarith)]
  have heq : ∀ i t, |t| ≤ κ → e i t = h i t - b i := fun i t ht => by
    rw [he]
    dsimp only
    rw [χ.one_of_mem_closedBall (by simpa using ht), one_mul]
  refine ⟨shear β e, κ, hκ0, hκle, ?_, shear_hasDerivAt hβs hB hesmall, fun y t hy => ?_,
    fun i t ht => ?_⟩
  · exact contDiff_fst.add (ContDiff.sum fun i _ =>
      ((hβs i).comp contDiff_fst).mul ((hes i).comp contDiff_snd))
  · refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    rw [hβzero i y (hρle.trans (hy i)), zero_mul]
  · rw [shear, Finset.sum_eq_single i (fun j _ hj => by rw [hβone, if_neg hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), hβone, if_pos rfl, one_mul, heq i t ht,
      add_sub_cancel]

/-- A chart of the lower half plane in which given graphs over the height are straight lines near
the top edge of the square. -/
theorem exists_planeMap {n : ℕ} {b : Fin n → ℝ} (hb : StrictMono b) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hbL : ∀ i, |b i| ≤ L₀) {h : Fin n → ℝ → ℝ}
    (hh : ∀ i, ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ (h i) t) (hh0 : ∀ i, h i 0 = b i) {κ₀ : ℝ}
    (hκ₀ : 0 < κ₀) :
    ∃ (P : ℝ × ℝ → ℝ × ℝ) (a : Fin n → ℝ),
      ContDiff ℝ ∞ P ∧ Injective P ∧
      (∀ q, 0 < (fderiv ℝ P q (1, 0)).1 * (fderiv ℝ P q (0, 1)).2 ∧
        (fderiv ℝ P q (1, 0)).2 = 0) ∧
      StrictMono a ∧ (∀ i, a i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ q, (P q).2 < κ₀ ∧ (q.2 ≤ 1 → (P q).2 ≤ 0) ∧ (q.2 < 1 → (P q).2 < 0) ∧
        (q.2 ≤ 0 → (P q).2 ≤ -L₀) ∧ (q.1 ∉ Ioo (0 : ℝ) 1 → L₀ < |(P q).1|)) ∧
      (∀ w : ℝ × ℝ, |w.1| ≤ L₀ → w.2 ∈ Ioc (-L₀) 0 →
        ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, P q = w ∧ (w.2 < 0 → q.2 < 1)) ∧
      ∃ ε > 0, ∀ q, 1 - ε ≤ q.2 → |(P q).2| < κ₀ ∧
        ((∃ i, (P q).1 = h i (P q).2) ↔ q.1 ∈ range a) := by
  classical
  obtain ⟨S, κ, hκ0, hκle, hSs, hSd, hSfix, hSb⟩ :=
    exists_straightShear hb.injective hh hh0 hκ₀ (ρ₀ := 2) two_pos
  set L := L₀ + 3 with hL
  have hL0 : 0 < L := by positivity
  have hSL : ∀ y t, L ≤ |y| → S y t = y := fun y t hy =>
    hSfix y t fun i => by linarith [abs_sub_abs_le_abs_sub y (b i), hbL i]
  have hSp : ∀ t, S L t = L := fun t => hSL L t (le_abs_self L)
  have hSm : ∀ t, S (-L) t = -L := fun t => hSL (-L) t (by rw [abs_neg]; exact le_abs_self L)
  have hScont : ∀ t, Continuous fun y => S y t := fun t =>
    continuous_iff_continuousAt.2 fun y => by
      obtain ⟨d, -, hd⟩ := (hSd t).2 y
      exact hd.continuousAt
  -- the change of heights
  set l := Real.log (1 + L₀ / κ) with hl
  have hl0 : 0 < l := Real.log_pos (by linarith [div_pos hL₀ hκ0])
  set τ : ℝ → ℝ := fun t => κ * (1 - Real.exp (-(l * (t - 1)))) with hτ
  have hτd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt τ d t := fun t => by
    refine ⟨κ * (Real.exp (-(l * (t - 1))) * l), by positivity, ?_⟩
    have := (((((hasDerivAt_id t).sub_const 1).const_mul l).fun_neg.exp).const_sub 1).const_mul κ
    exact this.congr_deriv (by simp)
  have hτmono : StrictMono τ := strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, hd'⟩ := hτd t
    rwa [hd'.deriv]
  have hτ1 : τ 1 = 0 := by simp [hτ]
  have hτ0 : τ 0 = -L₀ := by
    simp only [hτ, zero_sub, mul_neg, mul_one, neg_neg, hl]
    rw [Real.exp_log (by positivity)]
    field_simp
    ring
  have hτlt : ∀ t, τ t < κ := fun t => by
    rw [hτ]
    nlinarith [Real.exp_pos (-(l * (t - 1)))]
  have hτc : ContDiff ℝ ∞ τ := by
    rw [hτ]
    fun_prop
  -- the chart
  set P : ℝ × ℝ → ℝ × ℝ := fun q => (S (L * (2 * q.1 - 1)) (τ q.2), τ q.2) with hP
  have hPs : ContDiff ℝ ∞ P := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => L * (2 * q.1 - 1) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => τ q.2 := hτc.comp contDiff_snd
    exact (hSs.comp (h1.prodMk h2)).prodMk h2
  have hyb : ∀ y, L * (2 * ((y / L + 1) / 2) - 1) = y := fun y => by field_simp; ring
  refine ⟨P, fun i => (b i / L + 1) / 2, hPs, fun q q' hqq' => ?_, fun q => ?_, fun i j hij => ?_,
    fun i => ?_, fun q => ⟨(hτlt _).trans_le hκle, fun h => hτ1 ▸ hτmono.monotone h,
      fun h => hτ1 ▸ hτmono h, fun h => hτ0 ▸ hτmono.monotone h, fun hq => ?_⟩, ?_, ?_⟩
  · have h2 : q.2 = q'.2 := hτmono.injective (congrArg Prod.snd hqq')
    have h1 : S (L * (2 * q.1 - 1)) (τ q.2) = S (L * (2 * q'.1 - 1)) (τ q.2) := by
      have := congrArg Prod.fst hqq'
      simp only [hP, ← h2] at this
      exact this
    refine Prod.ext ?_ h2
    have := (hSd _).1.injective h1
    exact mul_left_cancel₀ (mul_ne_zero hL0.ne' two_ne_zero) (by linear_combination this)
  · have hPd := (hPs.differentiable (by simp) q).hasFDerivAt
    obtain ⟨d, hd, hdS⟩ := (hSd (τ q.2)).2 (L * (2 * q.1 - 1))
    obtain ⟨d', hd', hdτ⟩ := hτd q.2
    have h1 := hPd.comp_hasDerivAt q.1 (f := fun y => (y, q.2))
      (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
    have h2 := hPd.comp_hasDerivAt q.2 (f := fun t => (q.1, t))
      (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))
    have e11 : (fderiv ℝ P q (1, 0)).1 = d * (L * 2) := by
      refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := P q)).comp_hasDerivAt q.1 h1).unique ?_
      have hA : HasDerivAt (fun y => L * (2 * y - 1)) (L * 2) q.1 := by
        simpa using (((hasDerivAt_id q.1).const_mul 2).sub_const 1).const_mul L
      exact hdS.comp q.1 hA
    have e12 : (fderiv ℝ P q (1, 0)).2 = 0 := by
      refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := P q)).comp_hasDerivAt q.1 h1).unique ?_
      exact hasDerivAt_const q.1 (τ q.2)
    have e22 : (fderiv ℝ P q (0, 1)).2 = d' := by
      refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := P q)).comp_hasDerivAt q.2 h2).unique ?_
      exact hdτ
    rw [e11, e22]
    exact ⟨by positivity, e12⟩
  · have := hb hij
    show (b i / L + 1) / 2 < (b j / L + 1) / 2
    gcongr
  · obtain ⟨h1, h2⟩ := abs_le.1 (hbL i)
    have : -1 < b i / L := by rw [lt_div_iff₀ hL0]; linarith
    have : b i / L < 1 := by rw [div_lt_one hL0]; linarith
    constructor <;> linarith
  · show L₀ < |S (L * (2 * q.1 - 1)) (τ q.2)|
    rw [hSL]
    · by_cases h1 : q.1 ≤ 0
      · rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · have : 1 ≤ q.1 := le_of_not_gt fun h => hq ⟨lt_of_not_ge h1, h⟩
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · by_cases h1 : q.1 ≤ 0
      · rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · have : 1 ≤ q.1 := le_of_not_gt fun h => hq ⟨lt_of_not_ge h1, h⟩
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · intro w hw1 hw2
    obtain ⟨hy1, hy2⟩ := abs_le.1 hw1
    obtain ⟨t, ht', hτt⟩ := intermediate_value_Icc zero_le_one hτc.continuous.continuousOn
      (show w.2 ∈ Icc (τ 0) (τ 1) by rw [hτ0, hτ1]; exact ⟨hw2.1.le, hw2.2⟩)
    obtain ⟨y, hy', hSy⟩ := intermediate_value_Ioo (show -L ≤ L by linarith)
      (hScont w.2).continuousOn
      (show w.1 ∈ Ioo (S (-L) w.2) (S L w.2) by rw [hSp, hSm]; constructor <;> linarith)
    refine ⟨((y / L + 1) / 2, t), ⟨⟨?_, ?_⟩, lt_of_le_of_ne ht'.1 ?_, ht'.2⟩, ?_, fun hlt =>
      lt_of_le_of_ne ht'.2 ?_⟩
    · have : -1 < y / L := by rw [lt_div_iff₀ hL0]; linarith [hy'.1]
      show 0 < (y / L + 1) / 2
      linarith
    · have : y / L < 1 := by rw [div_lt_one hL0]; exact hy'.2
      show (y / L + 1) / 2 < 1
      linarith
    · rintro rfl
      rw [hτ0] at hτt
      linarith [hw2.1]
    · exact Prod.ext (by simp only [hP, hyb, hτt]; exact hSy) hτt
    · rintro rfl
      rw [hτ1] at hτt
      linarith
  · obtain ⟨ε, hε, hεκ⟩ : ∃ ε > (0 : ℝ), -κ < τ (1 - ε) := by
      have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), -κ < τ (1 - ε) :=
        continuousAt_const.eventually_lt
          ((hτc.continuous.comp (continuous_const.sub continuous_id)).continuousAt)
          (by simp [hτ1, hκ0])
      obtain ⟨ε, h2, h3⟩ := ((eventually_nhdsWithin_of_eventually_nhds h1).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      exact ⟨ε, h3, h2⟩
    refine ⟨ε, hε, fun q hq => ?_⟩
    have hb2 : |τ q.2| < κ := abs_lt.2 ⟨hεκ.trans_le (hτmono.monotone hq), hτlt _⟩
    refine ⟨hb2.trans_le hκle, ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hi' : S (L * (2 * q.1 - 1)) (τ q.2) = S (b i) (τ q.2) := by
        rw [hSb i _ hb2.le]; exact hi
      have := (hSd (τ q.2)).1.injective hi'
      show (b i / L + 1) / 2 = q.1
      rw [← this]
      field_simp
      ring
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      simp only [hP, ← hi, hyb]
      exact hSb i _ hb2.le

/-- An embedded plane in which the part of `G` in the closed disc of radius `r` leaves the unit
square upwards along straight lines. -/
theorem exists_circleMap {G : Set Plane} (hG : IsClosed G) (c : Plane) {r r' R : ℝ} (hr : 0 < r)
    (hr' : r' < r) (hR : r < R) (hσ : σ ^ 2 = 1) (hfin : (G ∩ sphere c r).Finite)
    (hcross : ∀ p ∈ G ∩ sphere c r, ∃ γ : ℝ → Plane, γ 0 = p ∧
      (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) ∧
      0 < ⟪deriv γ 0, p - c⟫ ∧
      ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 p, z ∈ G ↔ ∃ s, |s| < η ∧ γ s = z) :
    ∃ (Q : ℝ × ℝ → Plane) (n : ℕ) (a : Fin n → ℝ),
      ContDiff ℝ ∞ Q ∧ Injective Q ∧
      (∀ q, 0 < σ * area (fderiv ℝ Q q (1, 0)) (fderiv ℝ Q q (0, 1))) ∧
      StrictMono a ∧ (∀ i, a i ∈ Ioo (0 : ℝ) 1) ∧
      MapsTo Q (Icc 0 1 ×ˢ Icc (-1) 2) (ball c R) ∧
      MapsTo Q (Icc 0 1 ×ˢ Icc 0 1) (closedBall c r) ∧
      MapsTo Q (Ioo 0 1 ×ˢ Ioo 0 1) (ball c r) ∧
      G ∩ closedBall c r ⊆ Q '' (Icc 0 1 ×ˢ Icc 0 1) ∧
      G ∩ ball c r ⊆ Q '' (Ioo 0 1 ×ˢ Ioo 0 1) ∧
      (∀ q ∈ Icc 0 1 ×ˢ Icc (-1) 2, Q q ∈ G → q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc 0 2) ∧
      ∃ ε > 0, ∀ q ∈ Icc 0 1 ×ˢ Icc (-1) 2, 1 - ε ≤ q.2 →
        r' < dist (Q q) c ∧ (Q q ∈ G ↔ q.1 ∈ range a) := by
  classical
  have hr0 := hr.ne'
  -- the gap
  obtain ⟨φ, -, hφ⟩ : ∃ φ ∈ Ico 0 (2 * Real.pi), c + r • dir φ ∉ G := by
    by_contra hcon
    push Not at hcon
    have hinj : InjOn (fun t => c + r • dir t) (Ico 0 (2 * Real.pi)) := fun s hs t ht h => by
      obtain ⟨k, hk⟩ := Net.dir_eq_dir_iff.1 (smul_right_injective Plane hr0 (add_left_cancel h))
      have hk0 : k = 0 := by
        have h1 : (k : ℝ) < 1 := by nlinarith [hs.1, ht.2, Real.pi_pos]
        have h2 : (-1 : ℝ) < k := by nlinarith [ht.1, hs.2, Real.pi_pos]
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      simp [hk, hk0]
    exact (Ico_infinite Real.two_pi_pos).image hinj (hfin.subset (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hcon t ht, by simp [norm_smul, abs_of_pos hr]⟩))
  obtain ⟨η, hη, hgap⟩ := Metric.mem_nhds_iff.1 (hG.isOpen_compl.mem_nhds hφ)
  set M := discMap c r φ σ with hMdef
  set L₀ := 2 * r / η with hL₀
  have hL₀pos : 0 < L₀ := by positivity
  have hbound : ∀ w : ℝ × ℝ, w.2 < 1 → M w ∈ G → |w.1| ≤ L₀ ∧ 1 - L₀ ≤ w.2 := by
    intro w hw hwG
    have hD := discDenom_pos hw
    have h1 : η ≤ dist (M w) (c + r • dir φ) := le_of_not_gt fun h => hgap h hwG
    have h2 : η ^ 2 * discDenom w ≤ 4 * r ^ 2 := by
      have h := pow_le_pow_left₀ hη.le h1 2
      rw [hMdef, dist_sq_discMap_gap hσ hw, ← mul_div_assoc, le_div_iff₀ hD] at h
      linarith
    have h3 : discDenom w ≤ L₀ ^ 2 := by
      rw [hL₀, div_pow, le_div_iff₀ (by positivity)]
      linarith
    rw [discDenom] at h3
    constructor
    · exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg (w.2 - 1)])).trans
        (le_of_eq (Real.sqrt_sq hL₀pos.le))
    · nlinarith [sq_nonneg w.1]
  -- the places on the line
  set A := hfin.toFinset.image fun z => (discInv c r φ σ z).1 with hA
  set b := A.orderEmbOfFin rfl with hb
  have hrim : ∀ y : ℝ, dist (M (y, 0)) c = r := fun y => by
    have h := dist_sq_discMap (c := c) (r := r) (φ := φ) hσ (w := (y, 0)) zero_lt_one
    simp only [mul_zero, zero_div, add_zero, mul_one] at h
    exact (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 h
  have hline : ∀ y : ℝ, M (y, 0) ∈ G ↔ y ∈ range b := fun y => by
    have hrange : range b = A := A.range_orderEmbOfFin rfl
    rw [hrange, hA, Finset.coe_image, hfin.coe_toFinset]
    constructor
    · exact fun h => ⟨_, ⟨h, mem_sphere.2 (hrim y)⟩,
        congrArg Prod.fst (discInv_discMap (w := (y, 0)) hr0 hσ zero_lt_one)⟩
    · rintro ⟨z, hz, rfl⟩
      have hzne : z ≠ c + r • dir φ := fun e => hφ (e ▸ hz.1)
      have h2 : (discInv c r φ σ z).2 = 0 := by
        have hle := discInv_nonpos (φ := φ) (σ := σ) hr (mem_sphere.1 hz.2).le
        refine hle.antisymm (le_of_not_gt fun hlt => ?_)
        have h := dist_sq_discMap (c := c) (r := r) (φ := φ) hσ (w := discInv c r φ σ z)
          (hle.trans_lt one_pos)
        rw [discMap_discInv hr0 hσ hzne, mem_sphere.1 hz.2] at h
        have := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg four_pos hlt)
          (discDenom_pos (hle.trans_lt one_pos))
        nlinarith [pow_pos hr 2]
      convert hz.1
      rw [hMdef, ← h2, Prod.mk.eta, discMap_discInv hr0 hσ hzne]
  -- the graphs of the arcs
  have hgraph : ∀ i, ∃ h : ℝ → ℝ, (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ h t) ∧ h 0 = b i ∧
      ∀ᶠ w in 𝓝 (b i, (0 : ℝ)), M w ∈ G ↔ w.1 = h w.2 := fun i => by
    obtain ⟨γ, hγ0, hγ, hout, η₀, hη₀, hloc⟩ :=
      hcross _ ⟨(hline _).2 ⟨i, rfl⟩, mem_sphere.2 (hrim _)⟩
    exact exists_graph_of_crossing hr0 hσ hγ hγ0 (hγ0 ▸ hout) hη₀ (hγ0 ▸ hloc)
  choose h hh hh0 hhG using hgraph
  -- the band round the line
  have hcover : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ Icc (-L₀) L₀,
      M (y, t) ∈ G → ∃ i, y = h i t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases hy : y ∈ range b
    · obtain ⟨i, rfl⟩ := hy
      have := (continuous_swap.tendsto ((0 : ℝ), b i)).eventually (hhG i)
      exact this.mono fun z hz hzG => ⟨i, hz.1 hzG⟩
    · have hMc : ContinuousAt (fun z : ℝ × ℝ => M (z.2, z.1)) (0, y) :=
        ContinuousAt.comp (g := M) (discMap_area hr0 (w := (y, 0)) one_pos).1.continuousAt
          continuous_swap.continuousAt
      filter_upwards [hMc.preimage_mem_nhds
        (hG.isOpen_compl.mem_nhds fun hyG => hy ((hline y).1 hyG))] with z hz hzG
      exact absurd hzG hz
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 / 2 ∧ r ^ 2 * (1 + 16 * |t|) < R ^ 2 ∧
      max r' 0 ^ 2 < r ^ 2 * (1 - 16 * |t|) := by
    refine ((continuous_abs.continuousAt).eventually_lt continuousAt_const (by simp)).and
      (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop)) ?_))
    · simpa using pow_lt_pow_left₀ hR hr.le two_ne_zero
    · simpa using pow_lt_pow_left₀ (max_lt hr' hr) (le_max_right _ _) two_ne_zero
  have harcs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, M (h i t, t) ∈ G := by
    refine eventually_all.2 fun i => ?_
    have hc : ContinuousAt (fun t => (h i t, t)) 0 :=
      (hh i).self_of_nhds.continuousAt.prodMk continuousAt_id
    have := hc.tendsto.eventually (hh0 i ▸ hhG i)
    exact this.mono fun t ht => ht.2 rfl
  obtain ⟨δ, hδ, hband⟩ := Metric.eventually_nhds_iff_ball.1 ((hsmall.and harcs).and hcover)
  obtain ⟨P, a, hPs, hPinj, hPd, hamono, ha, hPim, hPsurj, ε, hε, hPtop⟩ :=
    exists_planeMap b.strictMono hL₀pos (fun i => (hbound _ zero_lt_one ((hline _).2 ⟨i, rfl⟩)).1)
      hh hh0 (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))
  have hP1 : ∀ q, (P q).2 < 1 := fun q =>
    (hPim q).1.trans_le ((min_le_right _ _).trans (by norm_num))
  have hband2 : ∀ w : ℝ × ℝ, |w.2| < δ → dist (M w) c < R ∧ r' < dist (M w) c := by
    intro w hw
    obtain ⟨h12, hRb, hrb⟩ := (hband w.2 (by simpa using hw)).1.1
    obtain ⟨h1, h2⟩ := dist_sq_discMap_mem (c := c) (r := r) (φ := φ) hσ h12
    exact ⟨(pow_lt_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 (h2.trans_lt hRb),
      (le_max_left r' 0).trans_lt
        ((pow_lt_pow_iff_left₀ (le_max_right _ _) dist_nonneg two_ne_zero).1 (hrb.trans_le h1))⟩
  have hcoord : ∀ q, M (P q) ∈ G → q.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < q.2 := fun q hqG => by
    obtain ⟨h1, h2⟩ := hbound _ (hP1 q) hqG
    exact ⟨by_contra fun h => (h1.trans_lt ((hPim q).2.2.2.2 h)).false,
      lt_of_not_ge fun h => by linarith [(hPim q).2.2.2.1 h]⟩
  have hcl : ∀ z ∈ G ∩ closedBall c r, ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      M (P q) = z ∧ (dist z c < r → q.2 < 1) := by
    intro z hz
    have hzne : z ≠ c + r • dir φ := fun e => hφ (e ▸ hz.1)
    have hw2 := discInv_nonpos (φ := φ) (σ := σ) hr (mem_closedBall.1 hz.2)
    have hMw : M (discInv c r φ σ z) = z := discMap_discInv hr0 hσ hzne
    obtain ⟨hy, ht⟩ := hbound _ (hw2.trans_lt one_pos) (hMw.symm ▸ hz.1)
    obtain ⟨q, hq, hPq, hlt⟩ := hPsurj _ hy ⟨by linarith, hw2⟩
    refine ⟨q, hq, by rw [hPq, hMw], fun hd => hlt (lt_of_le_of_ne hw2 fun h0 => ?_)⟩
    have := (dist_discMap_le (c := c) (φ := φ) hr hσ hw2).2.2 h0
    rw [← hMdef, hMw] at this
    exact hd.ne this
  refine ⟨M ∘ P, A.card, a, contDiff_iff_contDiffAt.2 fun q =>
    (discMap_area hr0 (hP1 q)).1.comp q hPs.contDiffAt,
    fun q q' hqq' => hPinj ?_, fun q => ?_, hamono, ha, ?_, ?_, ?_, ?_, ?_, ?_, ε, hε, ?_⟩
  · rw [← discInv_discMap (c := c) (φ := φ) hr0 hσ (hP1 q),
      ← discInv_discMap (c := c) (φ := φ) hr0 hσ (hP1 q')]
    exact congrArg _ hqq'
  · obtain ⟨μ, hμ, harea⟩ := (discMap_area (c := c) (φ := φ) (σ := σ) hr0 (hP1 q)).2
    obtain ⟨hpos, h12⟩ := hPd q
    rw [fderiv_comp q ((discMap_area hr0 (hP1 q)).1.differentiableAt (by simp))
      (hPs.differentiable (by simp) q), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, harea, h12, zero_mul, sub_zero, ← mul_assoc σ, ← mul_assoc σ,
      ← sq, hσ, one_mul]
    positivity
  · intro q hq
    rcases le_total (P q).2 0 with h | h
    · exact (dist_discMap_le hr hσ h).1.trans_lt hR
    · exact (hband2 _ (by
        rw [abs_of_nonneg h]; exact (hPim q).1.trans_le (min_le_left _ _))).1
  · exact fun q hq => (dist_discMap_le hr hσ ((hPim q).2.1 hq.2.2)).1
  · exact fun q hq =>
      (dist_discMap_le hr hσ ((hPim q).2.1 hq.2.2.le)).2.1 ((hPim q).2.2.1 hq.2.2)
  · rintro z hz
    obtain ⟨q, h1, h3, -⟩ := hcl z hz
    exact ⟨q, ⟨Ioo_subset_Icc_self h1.1, Ioc_subset_Icc_self h1.2⟩, h3⟩
  · rintro z hz
    obtain ⟨q, h1, h3, h4⟩ := hcl z ⟨hz.1, ball_subset_closedBall hz.2⟩
    exact ⟨q, ⟨h1.1, h1.2.1, h4 hz.2⟩, h3⟩
  · exact fun q hq hqG => ⟨(hcoord q hqG).1, (hcoord q hqG).2, hq.2.2⟩
  · intro q _ hε2
    obtain ⟨hb2, hiff⟩ := hPtop q hε2
    have hb2' : |(P q).2| < δ := hb2.trans_le (min_le_left _ _)
    refine ⟨(hband2 (P q) hb2').2, ?_⟩
    rw [← hiff]
    constructor
    · intro hqG
      exact (hband _ (by simpa using hb2')).2 _ (abs_le.1 (hbound _ (hP1 q) hqG).1) hqG
    · rintro ⟨i, hi⟩
      show M (P q) ∈ G
      rw [← Prod.mk.eta (p := P q), hi]
      exact (hband _ (by simpa using hb2')).1.2 i

end DefectTQFT.FRS

end
