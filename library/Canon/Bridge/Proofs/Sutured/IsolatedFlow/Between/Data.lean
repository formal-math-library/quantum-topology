/-
The data from which the flow between the edge of a side and that of its cut is made.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Lemmas.Sutured.SlabAngle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data.Basic

/-!
# Data between the two edges

Between the edge of a side and that of its cut along a sheet `φ = 1` the field is a base field,
which turns `φ` at rate `1/2` near the sheet, plus the speed shift times a field across the sheet,
which turns it at rate one and keeps the height and the sign next to the rim.  On the edge factor
everything turns: `u = s + h m` is `s` on the edge and the sign of the cut over its gauge on the
edge of the cut.

## Main definitions

* `Canon.Sutured.turnRate`
* `Canon.Sutured.BetweenData`, `BetweenData.field`, `BetweenData.level`

## Main results

* `Canon.Sutured.BetweenData.level_edge`, `BetweenData.gauge_mul_level`
* `Canon.Sutured.BetweenData.rate_gauge_height`: the exact rate at the edge of the cut.
* `Canon.Sutured.BetweenData.rateAlong_edgeFactor_inner`, `rateAlong_edgeFactor_outer`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured Complex

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The data of the flow between the edges, at the sheet `φ = 1` of the side `0 ≤ h` with the sign
`s` on its edge.  Next to the sheet is where `zone ≤ re φ`, next to the edge where `h < depth`. -/
structure BetweenData [IsManifold (𝓡 3) ∞ N] (h s : N → ℝ) (φ : N → ℂ) where
  /-- The field less its shift across the sheet. -/
  base : N → EuclideanSpace ℝ (Fin 3)
  /-- The field across the sheet. -/
  across : N → EuclideanSpace ℝ (Fin 3)
  /-- The height of the sheet, constant across it. -/
  sheetHeight : N → ℝ
  /-- The least real part of `φ` next to the sheet. -/
  zone : ℝ
  /-- The greatest height next to the edge. -/
  depth : ℝ
  zone_mem : zone ∈ Ioo (1 / 2 : ℝ) 1
  depth_pos : 0 < depth
  contMDiff_base : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, base x⟩ : TangentBundle (𝓡 3) N)
  contMDiff_across : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, across x⟩ : TangentBundle (𝓡 3) N)
  contMDiff_sheetHeight : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ sheetHeight
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  contMDiff_sign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s
  contMDiff_map : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ
  norm_eq_one : ∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, ‖φ y‖ = 1
  turn_base : ∀ x, 0 ≤ h x → zone ≤ (φ x).re → turnRate base φ x = 1 / 2
  turn_across : ∀ x, 0 ≤ h x → zone ≤ (φ x).re → turnRate across φ x = 1
  edge_across : ∀ x, 0 ≤ h x → h x < depth → zone ≤ (φ x).re →
    rateAlong across h x = 0 ∧ rateAlong across s x = 0
  edge_base : ∀ x, 0 ≤ h x → h x < depth → zone ≤ (φ x).re → rateAlong base h x = -s x
  /-- Next to the edge the rate makes that of the cut exact, whatever the angular speed is. -/
  edge_base_mul : ∀ x, 0 ≤ h x → h x < depth →
    (2 - 2 * (φ x).re) * rateAlong base h x =
      -((2 - 2 * (φ x).re) * s x) + h x * (φ x).im * (1 - 2 * turnRate base φ x)
  sign_base : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong base s x
  sheetHeight_across : ∀ x, 0 ≤ h x → zone ≤ (φ x).re → rateAlong across sheetHeight x = 0
  sheetHeight_base : ∀ x, 0 ≤ h x → zone ≤ (φ x).re → 0 ≤ rateAlong base sheetHeight x
  sheetHeight_edge : ∀ x, h x = 0 → zone ≤ (φ x).re →
    0 < rateAlong base sheetHeight x ∧ (s x = 0 → sheetHeight x = 0)

variable [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {φ : N → ℂ} (B : BetweenData h s φ)

namespace BetweenData

/-- The field of width `r`. -/
def field (r : ℝ) (x : N) : EuclideanSpace ℝ (Fin 3) :=
  B.base x + SlabAngle.speedShift r (φ x) • B.across x

/-- The function with the sign of `s` on the edge and of the cut's sign on the edge of the cut. -/
def level (_B : BetweenData h s φ) (r : ℝ) (x : N) : ℝ :=
  s x + h x * SlabAngle.edgeFactor r (φ x)

theorem level_edge {r : ℝ} {x : N} (hx : h x = 0) : B.level r x = s x := by
  simp [level, hx]

include B in
theorem re_sq_add_im_sq {x : N} (hx : 0 ≤ h x) :
    ∀ᶠ y in 𝓝 x, (φ y).re ^ 2 + (φ y).im ^ 2 = 1 := by
  filter_upwards [B.norm_eq_one x hx] with y hy
  have h1 := Complex.normSq_eq_norm_sq (φ y)
  rw [hy, Complex.normSq_apply] at h1
  linear_combination h1

include B in
theorem gauge_eq {x : N} (hx : 0 ≤ h x) :
    Complex.normSq (φ x - 1) = 2 - 2 * (φ x).re := by
  have := (B.re_sq_add_im_sq hx).self_of_nhds
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero]
  linear_combination this

/-- Off the slab the gauge times the level is the sign of the cut. -/
theorem gauge_mul_level {r : ℝ} (hr : r ≠ 0) {x : N} (hx : 0 ≤ h x) (hne : (φ x).re ≠ 1)
    (ho : (φ x).re ≤ 1 / 4 ∨ 4 ≤ |SlabAngle.slope r (φ x)|) :
    Complex.normSq (φ x - 1) * B.level r x =
      Complex.normSq (φ x - 1) * s x - h x * (φ x).im := by
  have h1 : 1 - (φ x).re ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  rw [B.gauge_eq hx, level, SlabAngle.edgeFactor_outer (B.re_sq_add_im_sq hx).self_of_nhds hr ho]
  field_simp
  ring

include B in
theorem mdifferentiableAt_re (x : N) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).re) x :=
  MDifferentiableAt.comp x Complex.reCLM.differentiableAt.mdifferentiableAt
    (B.contMDiff_map.mdifferentiable (by simp) x)

include B in
theorem mdifferentiableAt_im (x : N) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
  MDifferentiableAt.comp x Complex.imCLM.differentiableAt.mdifferentiableAt
    (B.contMDiff_map.mdifferentiable (by simp) x)

include B in
/-- On the side a field moves `φ` along the circle. -/
theorem rateAlong_re_im (X : N → EuclideanSpace ℝ (Fin 3)) {x : N} (hx : 0 ≤ h x) :
    rateAlong X (fun y => (φ y).re) x = -(turnRate X φ x * (φ x).im) ∧
      rateAlong X (fun y => (φ y).im) x = turnRate X φ x * (φ x).re := by
  have hd : rateAlong X (fun y => (φ y).re * (φ y).re + (φ y).im * (φ y).im) x = 0 := by
    have e : (fun y => (φ y).re * (φ y).re + (φ y).im * (φ y).im) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [B.re_sq_add_im_sq hx] with y hy
      linear_combination hy
    rw [rateAlong, e.mfderiv_eq, mfderiv_const]
    rfl
  have hr := B.mdifferentiableAt_re x
  have hi := B.mdifferentiableAt_im x
  rw [rateAlong_add X (u := fun y => (φ y).re * (φ y).re) (v := fun y => (φ y).im * (φ y).im)
    (hr.mul hr) (hi.mul hi), rateAlong_mul X hr hr, rateAlong_mul X hi hi] at hd
  have h1 := (B.re_sq_add_im_sq hx).self_of_nhds
  constructor
  · rw [turnRate]
    linear_combination (φ x).re / 2 * hd - rateAlong X (fun y => (φ y).re) x * h1
  · rw [turnRate]
    linear_combination (φ x).im / 2 * hd - rateAlong X (fun y => (φ y).im) x * h1

theorem turn_field (r : ℝ) (x : N) : turnRate (B.field r) φ x =
    turnRate B.base φ x + SlabAngle.speedShift r (φ x) * turnRate B.across φ x :=
  turnRate_add_smul _ _ _ _ _

theorem rate_field (r : ℝ) (u : N → ℝ) (x : N) : rateAlong (B.field r) u x =
    rateAlong B.base u x + SlabAngle.speedShift r (φ x) * rateAlong B.across u x :=
  rateAlong_add_smul_right _ _ _ _ _

/-- Where the slab does not reach the sheet's zone boundary, next to the edge the field has the
rates of the base field. -/
theorem rate_field_edge {r : ℝ} {x : N} (hr : (φ x).re < B.zone → SlabAngle.speedShift r (φ x) = 0)
    (hx : 0 ≤ h x) (hd : h x < B.depth) :
    rateAlong (B.field r) h x = rateAlong B.base h x ∧
      rateAlong (B.field r) s x = rateAlong B.base s x := by
  rw [B.rate_field, B.rate_field]
  rcases lt_or_ge (φ x).re B.zone with hz | hz
  · simp [hr hz]
  · simp [(B.edge_across x hx hd hz).1, (B.edge_across x hx hd hz).2]

/-- The rate of the gauge times the height is the opposite of the sign of the cut, next to the
edge and off the slab. -/
theorem rate_gauge_height {r : ℝ} {x : N} (hs : SlabAngle.speedShift r (φ x) = 0) (hx : 0 ≤ h x)
    (hd : h x < B.depth) :
    rateAlong (B.field r) (fun y => Complex.normSq (φ y - 1) * h y) x =
      -(Complex.normSq (φ x - 1) * s x - h x * (φ x).im) := by
  have e : rateAlong (B.field r) (fun y => Complex.normSq (φ y - 1) * h y) x =
      rateAlong (B.field r) (fun y => (2 + -2 * (φ y).re) * h y) x := by
    have ev : (fun y => Complex.normSq (φ y - 1) * h y) =ᶠ[𝓝 x]
        fun y => (2 + -2 * (φ y).re) * h y := by
      filter_upwards [B.re_sq_add_im_sq hx] with y hy
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero]
      linear_combination h y * hy
    rw [rateAlong, rateAlong, ev.mfderiv_eq]
    rfl
  have hc : ∀ c : ℝ, rateAlong (B.field r) (fun _ : N => c) x = 0 := fun c => by
    rw [rateAlong, mfderiv_const]; rfl
  have hre := B.mdifferentiableAt_re x
  have hh := B.contMDiff_height.mdifferentiable (by simp) x
  rw [e, rateAlong_mul _ (u := fun y => 2 + -2 * (φ y).re)
      (mdifferentiableAt_const.add (mdifferentiableAt_const.mul hre)) hh,
    rateAlong_add _ (u := fun _ => (2 : ℝ)) (v := fun y => -2 * (φ y).re) mdifferentiableAt_const
      (mdifferentiableAt_const.mul hre),
    rateAlong_mul _ mdifferentiableAt_const hre, hc, hc, (B.rateAlong_re_im _ hx).1, B.turn_field,
    hs, B.rate_field, hs, B.gauge_eq hx]
  linear_combination B.edge_base_mul x hx hd

include B in
/-- The rate of a function of `φ` is the derivative along the circle times the turn rate. -/
theorem rateAlong_comp_map (X : N → EuclideanSpace ℝ (Fin 3)) {f : ℂ → ℝ} {x : N}
    (hf : DifferentiableAt ℝ f (φ x)) (hx : 0 ≤ h x) {d : ℝ}
    (hd : HasDerivAt
      (fun t => f (φ x * Complex.exp (((t * turnRate X φ x : ℝ) : ℂ) * I))) d 0) :
    rateAlong X (fun y => f (φ y)) x = d := by
  have hu := B.contMDiff_map.mdifferentiable (by simp) x
  have hr := rateAlong_comp X (u := φ) (f := fun z : ℂ => z.re)
    Complex.reCLM.differentiableAt hu
  have hi := rateAlong_comp X (u := φ) (f := fun z : ℂ => z.im)
    Complex.imCLM.differentiableAt hu
  set V : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x (X x) with hV
  have hre : rateAlong X (fun y => (φ y).re) x = V.re := by
    rw [hr, show (fun z : ℂ => z.re) = Complex.reCLM from rfl, Complex.reCLM.fderiv]; rfl
  have him : rateAlong X (fun y => (φ y).im) x = V.im := by
    rw [hi, show (fun z : ℂ => z.im) = Complex.imCLM from rfl, Complex.imCLM.fderiv]; rfl
  have hγ : HasDerivAt (fun t : ℝ => φ x * Complex.exp (((t * turnRate X φ x : ℝ) : ℂ) * I))
      V 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const (turnRate X φ x)).ofReal_comp.mul_const
      I).cexp).const_mul (φ x)
    refine h1.congr_deriv ?_
    apply Complex.ext
    · rw [← hre, (B.rateAlong_re_im X hx).1]; simp; ring
    · rw [← him, (B.rateAlong_re_im X hx).2]; simp; ring
  rw [rateAlong_comp X hf hu]
  exact ((hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)).unique hd)

include B in
private theorem circle_curve {x : N} (hx : 0 ≤ h x) (a : ℝ) :
    HasDerivAt (fun t : ℝ => (φ x * Complex.exp (((t * a : ℝ) : ℂ) * I)).re)
        (-(a * (φ x).im)) 0 ∧
      HasDerivAt (fun t : ℝ => (φ x * Complex.exp (((t * a : ℝ) : ℂ) * I)).im)
        (a * (φ x).re) 0 ∧
      ∀ t : ℝ, (φ x * Complex.exp (((t * a : ℝ) : ℂ) * I)).re ^ 2 +
        (φ x * Complex.exp (((t * a : ℝ) : ℂ) * I)).im ^ 2 = 1 := by
  have h1 : HasDerivAt (fun t : ℝ => φ x * Complex.exp (((t * a : ℝ) : ℂ) * I))
      (φ x * ((a : ℂ) * I)) 0 := by
    refine (((((hasDerivAt_id (0 : ℝ)).mul_const a).ofReal_comp.mul_const
      I).cexp).const_mul (φ x)).congr_deriv ?_
    simp
  refine ⟨?_, ?_, fun t => ?_⟩
  · refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv ?_
    simp; ring
  · refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv ?_
    simp; ring
  · rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul,
      (B.norm_eq_one x hx).self_of_nhds, Complex.norm_exp_ofReal_mul_I]
    norm_num

include B in
/-- The rate of the edge factor near the sheet. -/
theorem rateAlong_edgeFactor_inner (X : N → EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≠ 0)
    {x : N} (hx : 0 ≤ h x) (h2 : 1 / 2 < (φ x).re) :
    rateAlong X (fun y => SlabAngle.edgeFactor r (φ y)) x =
      deriv SlabProfile.barrier (SlabAngle.slope r (φ x)) *
        (2 * turnRate X φ x / (r * (1 + (φ x).re))) / r := by
  obtain ⟨h3, h4, h5⟩ := B.circle_curve hx (turnRate X φ x)
  refine B.rateAlong_comp_map X ((SlabAngle.contDiff_edgeFactor hr).differentiable (by simp) _) hx
    ((SlabAngle.hasDerivAt_edgeFactor_inner (by simpa using h3) (by simpa using h4) (h5 0) hr
      (by simpa using h2)).congr_deriv ?_)
  simp

include B in
/-- The rate of the edge factor off the slab. -/
theorem rateAlong_edgeFactor_outer (X : N → EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≠ 0)
    {x : N} (hx : 0 ≤ h x)
    (ho : (φ x).re < 1 / 4 ∨ (φ x).re ≠ -1 ∧ 4 < |SlabAngle.slope r (φ x)|) :
    rateAlong X (fun y => SlabAngle.edgeFactor r (φ y)) x =
      turnRate X φ x / (2 * (1 - (φ x).re)) := by
  obtain ⟨h3, h4, h5⟩ := B.circle_curve hx (turnRate X φ x)
  refine B.rateAlong_comp_map X ((SlabAngle.contDiff_edgeFactor hr).differentiable (by simp) _) hx
    ((SlabAngle.hasDerivAt_edgeFactor_outer (by simpa using h3) (by simpa using h4) hr
      (Eventually.of_forall h5) (by simpa using ho)).congr_deriv ?_)
  simp

end BetweenData

end Canon.Sutured
