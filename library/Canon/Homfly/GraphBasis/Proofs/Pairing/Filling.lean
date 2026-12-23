/-
The standard filling of the surface of the pairing.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDiagram
import Canon.Homfly.GraphBasis.Proofs.Pairing.LowerCurves
import Canon.Homfly.GraphBasis.Proofs.Pairing.Rows
import Canon.Homfly.GraphBasis.Proofs.Pairing.SheetChart
import Canon.Homfly.GraphBasis.Proofs.Pairing.Surface

/-!
# The standard filling

The lower coupon, its legs and its loops are drawn in a cube which a shear carries into the
handlebody: the middle plane below the holes becomes a tilted plane of the cube, and over the
marks vertical lines stay vertical.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.lowerCoord`, `lowerCoordDeriv`: the point of the cube at a
  point of space, and its derivative.
* `SkeinStructure.GraphBasis.Pairing.lowerDiagram`: the drawing.
* `SkeinStructure.GraphBasis.Pairing.lowerFilling`: the standard filling.

## Main results

* `SkeinStructure.GraphBasis.Pairing.lowerChart_lowerStrand`, `fderiv_lowerChart_framing`,
  `lowerChart_lowerPlaque`: the drawing read in space is the curves.
-/

open scoped Manifold ContDiff Topology
open BordismB
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Real
open DGGPR.Spanning (legPlace legPlace_mem_Ioo rowObj endColour)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis.Pairing

/-! ### The cube -/

/-- Minus the ordinate below the holes, nothing from `-1/2` on. -/
def dip (y : ℝ) : ℝ := -y * (1 - smoothStep (-1) (-(1 / 2)) y)

/-- The dip is smooth. -/
theorem contDiff_dip : ContDiff ℝ ∞ dip :=
  contDiff_id.neg.mul (contDiff_const.sub (contDiff_smoothStep _ _))

/-- Below `-1` the dip is minus the ordinate. -/
theorem dip_of_le {y : ℝ} (h : y ≤ -1) : dip y = -y := by
  rw [dip, smoothStep_of_le (show (-1 : ℝ) < -(1 / 2) by norm_num) h]; ring

/-- From `-1/2` on the dip vanishes. -/
theorem dip_of_ge {y : ℝ} (h : -(1 / 2) ≤ y) : dip y = 0 := by
  rw [dip, smoothStep_of_ge (show (-1 : ℝ) < -(1 / 2) by norm_num) h]; ring

/-- Below `-1` the dip has slope minus one. -/
theorem deriv_dip_of_lt {y : ℝ} (h : y < -1) : deriv dip y = -1 := by
  have e : dip =ᶠ[𝓝 y] fun t => -t :=
    eventually_of_mem (Iio_mem_nhds h) fun t ht => dip_of_le (le_of_lt ht)
  rw [e.deriv_eq]
  simp

/-- Above `-1/2` the dip is flat. -/
theorem deriv_dip_of_gt {y : ℝ} (h : -(1 / 2) < y) : deriv dip y = 0 := by
  have e : dip =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
    eventually_of_mem (Ioi_mem_nhds h) fun t ht => dip_of_ge (le_of_lt ht)
  rw [e.deriv_eq, deriv_const]

/-- The dip is between zero and two in the cube. -/
theorem dip_mem {y : ℝ} (h : -2 ≤ y) : dip y ∈ Icc (0 : ℝ) 2 := by
  rcases le_total (-(1 / 2)) y with h' | h'
  · rw [dip_of_ge h']; norm_num
  · have h0 := smoothStep_nonneg (-1) (-(1 / 2)) y
    have h1 := smoothStep_le_one (-1) (-(1 / 2)) y
    constructor <;> simp only [dip] <;> nlinarith

variable (G : ℕ)

/-- The width of the cube in space. -/
def lowerWidth : ℝ := 3 * (G : ℝ) + 3

/-- The cube has positive width. -/
theorem lowerWidth_pos : 0 < lowerWidth G := by unfold lowerWidth; positivity

/-- The height added over a point of the square. -/
def lowerLift (q : ℝ × ℝ) : ℝ := sheetHeight G * dip (-2 + 4 * q.2)

/-- The lift over the square is smooth. -/
theorem contDiff_lowerLift : ContDiff ℝ ∞ (lowerLift G) := by
  have := contDiff_dip
  unfold lowerLift
  fun_prop

/-- The cube carried into space. -/
abbrev lowerChart : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  Model.shearMap G (-1, -2) (lowerWidth G, 4) 4 (lowerLift G)

/-- The point of the cube at a point of space. -/
def lowerCoord (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((p.1 + 1) / lowerWidth G, (p.2.1 + 2) / 4, (3 + p.2.2 / sheetHeight G - dip p.2.1) / 4)

/-- The derivative of `lowerCoord` at the point `p` along the vector `w`. -/
def lowerCoordDeriv (p w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w.1 / lowerWidth G, w.2.1 / 4, (w.2.2 / sheetHeight G - deriv dip p.2.1 * w.2.1) / 4)

/-- The coordinates in the cube are smooth. -/
theorem contDiff_lowerCoord : ContDiff ℝ ∞ (lowerCoord G) := by
  have := contDiff_dip
  unfold lowerCoord
  fun_prop

/-- The derivative of the coordinates in the cube. -/
theorem fderiv_lowerCoord (p w : ℝ × ℝ × ℝ) :
    fderiv ℝ (lowerCoord G) p w = lowerCoordDeriv G p w := by
  let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hd : HasDerivAt dip (deriv dip p.2.1) p.2.1 :=
    (contDiff_dip.differentiable (by simp) p.2.1).hasDerivAt
  have hl : HasDerivAt (fun t : ℝ => lowerCoord G (p + t • w)) (lowerCoordDeriv G p w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (p + t • w).1) w.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add p.1
    have h2 : HasDerivAt (fun t : ℝ => (p + t • w).2.1) w.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.1).const_add p.2.1
    have h3 : HasDerivAt (fun t : ℝ => (p + t • w).2.2) w.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.2).const_add p.2.2
    have h4 : HasDerivAt (fun t : ℝ => dip (p + t • w).2.1) (deriv dip p.2.1 * w.2.1) 0 :=
      HasDerivAt.comp (h₂ := dip) (0 : ℝ) (h := fun t : ℝ => (p + t • w).2.1)
        (by rwa [show ((p + (0 : ℝ) • w).2.1) = p.2.1 by simp]) h2
    exact ((h1.add_const 1).div_const _).prodMk (((h2.add_const 2).div_const _).prodMk
      ((((h3.div_const (sheetHeight G)).const_add 3).sub h4).div_const 4))
  have hc : HasFDerivAt (lowerCoord G) (fderiv ℝ (lowerCoord G) p) (p + (0 : ℝ) • w) := by
    simpa using ((contDiff_lowerCoord G).differentiable (by simp) p).hasFDerivAt
  have hcomp := hc.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p)
  rw [one_smul] at hcomp
  exact hcomp.unique hl

/-- The chart undoes the coordinates. -/
theorem lowerChart_lowerCoord (p : ℝ × ℝ × ℝ) : lowerChart G (lowerCoord G p) = p := by
  have hH := (sheetHeight_pos G).ne'
  have hW := (lowerWidth_pos G).ne'
  obtain ⟨x, y, z⟩ := p
  simp only [lowerChart, Model.shearMap, lowerCoord, lowerLift, Prod.mk.injEq,
    show -2 + 4 * ((y + 2) / 4) = y by ring]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith
  · trivial
  · field_simp
    linarith

/-- The coordinates in the cube are injective. -/
theorem injective_lowerCoord : Function.Injective (lowerCoord G) :=
  Function.LeftInverse.injective (lowerChart_lowerCoord G)

/-- The derivative of the chart undoes that of the coordinates. -/
theorem fderiv_lowerChart_lowerCoordDeriv (p w : ℝ × ℝ × ℝ) :
    fderiv ℝ (lowerChart G) (lowerCoord G p) (lowerCoordDeriv G p w) = w := by
  have hχ : HasFDerivAt (lowerChart G) (fderiv ℝ (lowerChart G) (lowerCoord G p))
      (lowerCoord G p) :=
    ((Model.contDiff_shearMap G _ _ _ (contDiff_lowerLift G)).differentiable (by simp)
      _).hasFDerivAt
  have h := hχ.comp p ((contDiff_lowerCoord G).differentiable (by simp) p).hasFDerivAt
  rw [show lowerChart G ∘ lowerCoord G = id from funext (lowerChart_lowerCoord G)] at h
  have e := DFunLike.congr_fun (h.unique (hasFDerivAt_id p)) w
  rwa [ContinuousLinearMap.comp_apply, fderiv_lowerCoord, ContinuousLinearMap.id_apply] at e

/-- In the box over and under the flat part a point of the middle plane or above is in the cube,
strictly below its top face unless it is on the sheet. -/
theorem lowerCoord_mem_openCube {p : ℝ × ℝ × ℝ} (hx : p.1 ∈ Icc (-(3 / 4)) (3 * (G : ℝ) + 8 / 5))
    (hy : p.2.1 ∈ Icc (-(8 / 5) : ℝ) (88 / 50)) (hz : p.2.2 ∈ Ico 0 (sheetHeight G)) :
    lowerCoord G p ∈ openCube := by
  have hW := lowerWidth_pos G
  have hH := sheetHeight_pos G
  obtain ⟨d0, d1⟩ := dip_mem (show -2 ≤ p.2.1 by linarith [hy.1])
  have z0 : 0 ≤ p.2.2 / sheetHeight G := div_nonneg hz.1 hH.le
  have z1 : p.2.2 / sheetHeight G < 1 := (div_lt_one hH).2 hz.2
  refine ⟨⟨⟨div_pos (by linarith [hx.1]) hW, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [lowerCoord]
  · rw [div_lt_one hW, lowerWidth]; linarith [hx.2]
  all_goals linarith [hy.1, hy.2]

/-- The coupon of the filling in the cube. -/
def lowerPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((-(3 / 4) + q.1 * (couponRight G + 3 / 4) + 1) / lowerWidth G, (2 / 5 + q.2 / 10) / 4,
    (7 / 5 + q.2 / 10) / 4)

/-- The coupon in the cube is the lower coupon of space in coordinates. -/
theorem lowerPlaque_eq {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    lowerPlaque G q = lowerCoord G (lowerSquare G q) := by
  simp only [lowerPlaque, lowerCoord, lowerSquare,
    dip_of_le (show -(8 / 5) + q.2 / 10 ≤ -1 by linarith [hq.2.2]), Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩ <;> ring

/-- The coupon read in space is the lower coupon. -/
theorem lowerChart_lowerPlaque {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    lowerChart G (lowerPlaque G q) = lowerSquare G q := by
  rw [lowerPlaque_eq G hq, lowerChart_lowerCoord]

/-- The derivative of the coupon in the cube. -/
theorem fderiv_lowerPlaque (q w : ℝ × ℝ) :
    fderiv ℝ (lowerPlaque G) q w =
      (w.1 * (couponRight G + 3 / 4) / lowerWidth G, w.2 / 40, w.2 / 40) := by
  have h1 : HasFDerivAt
      (fun q : ℝ × ℝ => (-(3 / 4) + q.1 * (couponRight G + 3 / 4) + 1) / lowerWidth G)
      (((couponRight G + 3 / 4) / lowerWidth G) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).mul_const
      ((couponRight G + 3 / 4) / lowerWidth G)).const_add
      ((-(3 / 4) + 1) / lowerWidth G)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => ?_)
    simp only
    ring
  have h2 : ∀ a : ℝ, HasFDerivAt (fun q : ℝ × ℝ => (a + q.2 / 10) / 4)
      ((1 / 40 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := fun a => by
    refine (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul_const (1 / 40 : ℝ)).const_add
      (a / 4)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    simp only
    ring
  have h : HasFDerivAt (lowerPlaque G) _ q := h1.prodMk ((h2 (2 / 5)).prodMk (h2 (7 / 5)))
  rw [h.fderiv]
  simp
  refine ⟨?_, ?_⟩ <;> ring

/-- A strand that leaves the upper base of the coupon upwards in its plane is attached there. -/
theorem isLegAt_lowerPlaque {γ ν : ℝ → ℝ × ℝ × ℝ} {e : Bool} {x a b k : ℝ} (hb : 0 < b)
    (hk : 0 < k) (hγ : γ (level e) = lowerPlaque G (x, 1))
    (hd : -outward e • deriv γ (level e) = (a, b, b)) (hν : ν (level e) = (0, 0, k)) :
    IsLegAt γ ν (lowerPlaque G) e true x := by
  have hW := lowerWidth_pos G
  have hR : 0 < couponRight G + 3 / 4 := by linarith [(couponRight_mem G).1]
  refine ⟨by simpa [level] using hγ,
    ⟨a * lowerWidth G / (couponRight G + 3 / 4), 40 * b, by linarith, ?_⟩, ?_⟩
  · rw [hd, fderiv_lowerPlaque, fderiv_lowerPlaque]
    simp [outward]
    refine ⟨?_, ?_⟩
    · have : couponRight G * 4 + 3 ≠ 0 := by linarith
      field_simp
    · ring
  · rw [fderiv_lowerPlaque, fderiv_lowerPlaque, hν]
    simp [det3]
    positivity

/-! ### The strands -/

variable (n : ℕ)

/-- A strand of the filling in the cube. -/
def lowerStrand : Fin (n + G) → ℝ → ℝ × ℝ × ℝ :=
  Fin.addCases (fun i s => lowerCoord G (lowerLeg G n i s))
    fun j s => lowerCoord G (loop G n j s)

/-- Its framing: the normal pulled back, scaled by a positive number. -/
def lowerFraming : Fin (n + G) → ℝ → ℝ × ℝ × ℝ :=
  Fin.addCases
    (fun i s => lowerCoordDeriv G (lowerLeg G n i s) ((sheetHeight G)⁻¹ • lowerLegNormal G s))
    fun _ _ => (0, 0, 1)

/-- The strands are smooth. -/
theorem contDiff_lowerStrand (r : Fin (n + G)) : ContDiff ℝ ∞ (lowerStrand G n r) := by
  induction r using Fin.addCases with
  | left i =>
    simpa [lowerStrand, Function.comp_def] using
      (contDiff_lowerCoord G).comp (contDiff_lowerLeg G n i)
  | right j =>
    simpa [lowerStrand, Function.comp_def] using
      (contDiff_lowerCoord G).comp (contDiff_loop G n j)

/-- The framings are smooth. -/
theorem contDiff_lowerFraming (r : Fin (n + G)) : ContDiff ℝ ∞ (lowerFraming G n r) := by
  induction r using Fin.addCases with
  | left i =>
    have h1 := contDiff_lowerLeg G n i
    have h2 : ContDiff ℝ ∞ (lowerLegNormal G) := contDiff_lowerLegNormal G
    have h4 : ContDiff ℝ ∞ fun s => (lowerLegNormal G s).1 := h2.fst
    have h5 : ContDiff ℝ ∞ fun s => (lowerLegNormal G s).2.1 := h2.snd.fst
    have h6 : ContDiff ℝ ∞ fun s => (lowerLegNormal G s).2.2 := h2.snd.snd
    have h3 : ContDiff ℝ ∞ (deriv dip) := (contDiff_infty_iff_deriv.1 contDiff_dip).2
    have h7 : ContDiff ℝ ∞ fun s => deriv dip (lowerLeg G n i s).2.1 := h3.comp h1.snd.fst
    simp only [lowerFraming, Fin.addCases_left]
    unfold lowerCoordDeriv
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    fun_prop
  | right j => simpa [lowerFraming] using contDiff_const

/-- The chain rule for the coordinates in the cube. -/
theorem deriv_lowerCoord_comp {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (s : ℝ) :
    deriv (fun t => lowerCoord G (γ t)) s = lowerCoordDeriv G (γ s) (deriv γ s) := by
  rw [← fderiv_lowerCoord]
  exact (((contDiff_lowerCoord G).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    (hγ.differentiable (by simp) s).hasDerivAt).deriv

/-- The curve in space of a strand of the filling. -/
def lowerCurve : Fin (n + G) → ℝ → ℝ × ℝ × ℝ := Fin.addCases (lowerLeg G n) (loop G n)

/-- Its normal. -/
def lowerCurveNormal : Fin (n + G) → ℝ → ℝ × ℝ × ℝ :=
  Fin.addCases (fun _ => lowerLegNormal G) fun _ _ => (0, 0, 1)

/-- A strand is its curve in coordinates. -/
theorem lowerStrand_eq (r : Fin (n + G)) (s : ℝ) :
    lowerStrand G n r s = lowerCoord G (lowerCurve G n r s) := by
  induction r using Fin.addCases with
  | left i => simp [lowerStrand, lowerCurve]
  | right j => simp [lowerStrand, lowerCurve]

/-- The curves of the filling are smooth. -/
theorem contDiff_lowerCurve (r : Fin (n + G)) : ContDiff ℝ ∞ (lowerCurve G n r) := by
  induction r using Fin.addCases with
  | left i => simpa [lowerCurve] using contDiff_lowerLeg G n i
  | right j => simpa [lowerCurve] using contDiff_loop G n j

/-- The velocity of a strand is that of its curve in coordinates. -/
theorem deriv_lowerStrand (r : Fin (n + G)) (s : ℝ) :
    deriv (lowerStrand G n r) s =
      lowerCoordDeriv G (lowerCurve G n r s) (deriv (lowerCurve G n r) s) := by
  rw [show lowerStrand G n r = _ from funext (lowerStrand_eq G n r),
    deriv_lowerCoord_comp G (contDiff_lowerCurve G n r)]

/-- **A strand read in space is its curve.** -/
theorem lowerChart_lowerStrand (r : Fin (n + G)) (s : ℝ) :
    lowerChart G (lowerStrand G n r s) = lowerCurve G n r s := by
  rw [lowerStrand_eq, lowerChart_lowerCoord]

/-- A framing is a positive multiple of the normal in coordinates. -/
theorem exists_lowerFraming_eq (r : Fin (n + G)) :
    ∃ k > (0 : ℝ), ∀ s, lowerFraming G n r s =
      lowerCoordDeriv G (lowerCurve G n r s) (k • lowerCurveNormal G n r s) := by
  have hH := sheetHeight_pos G
  induction r using Fin.addCases with
  | left i =>
    exact ⟨_, inv_pos.2 hH, fun s => by simp [lowerFraming, lowerCurve, lowerCurveNormal]⟩
  | right j =>
    exact ⟨4 * sheetHeight G, by positivity, fun s => by
      simp [lowerFraming, lowerCurveNormal, lowerCoordDeriv, hH.ne']⟩

/-- Its framing read in space is a positive multiple of the normal of the curve. -/
theorem fderiv_lowerChart_framing (r : Fin (n + G)) :
    ∃ k > (0 : ℝ), ∀ s, fderiv ℝ (lowerChart G) (lowerStrand G n r s) (lowerFraming G n r s) =
      k • lowerCurveNormal G n r s := by
  obtain ⟨k, hk, h⟩ := exists_lowerFraming_eq G n r
  exact ⟨k, hk, fun s => by rw [h, lowerStrand_eq, fderiv_lowerChart_lowerCoordDeriv]⟩

/-- The strands are regular, transversally to their framings. -/
theorem linearIndependent_lowerStrand (r : Fin (n + G)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (lowerStrand G n r) s, lowerFraming G n r s] := by
  obtain ⟨k, hk, h⟩ := exists_lowerFraming_eq G n r
  rw [deriv_lowerStrand, h s, LinearIndependent.pair_iff]
  intro a b hab
  have h0 : a • deriv (lowerCurve G n r) s + (b * k) • lowerCurveNormal G n r s = 0 := by
    have e := congrArg (fderiv ℝ (lowerChart G) (lowerCoord G (lowerCurve G n r s))) hab
    rwa [map_add, map_smul, map_smul, fderiv_lowerChart_lowerCoordDeriv,
      fderiv_lowerChart_lowerCoordDeriv, map_zero, smul_smul] at e
  suffices ha : a = 0 ∧ b * k = 0 from ⟨ha.1, (mul_eq_zero.1 ha.2).resolve_right hk.ne'⟩
  have e1 := congrArg Prod.fst h0
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  induction r using Fin.addCases with
  | left i =>
    simp only [lowerCurve, lowerCurveNormal, Fin.addCases_left, lowerLegNormal, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
      deriv_lowerLeg_snd] at e1 e2 e3
    set p := deriv lowerLegOrdinate s with hp
    set d := deriv (lowerLegDepth G) s with hd
    have hne : p ^ 2 + d ^ 2 ≠ 0 := by
      rcases deriv_lowerLeg_ne_zero G hs with h | h
      · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
      · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
    have hA : a * (p ^ 2 + d ^ 2) = 0 := by linear_combination p * e2 + d * e3
    have hB : b * k * (p ^ 2 + d ^ 2) = 0 := by linear_combination p * e3 - d * e2
    exact ⟨(mul_eq_zero.1 hA).resolve_right hne, (mul_eq_zero.1 hB).resolve_right hne⟩
  | right j =>
    simp only [lowerCurve, lowerCurveNormal, Fin.addCases_right, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, mul_one,
      Prod.fst_zero, Prod.snd_zero] at e1 e2 e3
    have ha : a = 0 := by
      rcases deriv_loop_ne_zero G n j hs with h | h
      · exact (mul_eq_zero.1 e1).resolve_right h
      · exact (mul_eq_zero.1 e2).resolve_right h
    exact ⟨ha, by simpa [ha] using e3⟩

/-- The strands are embedded and apart. -/
theorem lowerStrand_injective {r r' : Fin (n + G)} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : lowerStrand G n r s = lowerStrand G n r' t) :
    r = r' ∧ s = t := by
  rw [lowerStrand_eq, lowerStrand_eq] at h
  have h' := injective_lowerCoord G h
  induction r using Fin.addCases with
  | left i =>
    induction r' using Fin.addCases with
    | left i' =>
      obtain ⟨rfl, rfl⟩ := eq_of_lowerLeg_eq G n hs ht (by simpa [lowerCurve] using h')
      exact ⟨rfl, rfl⟩
    | right j => exact absurd (by simpa [lowerCurve] using h') (lowerLeg_ne_loop G n i j s t)
  | right j =>
    induction r' using Fin.addCases with
    | left i' =>
      exact absurd (by simpa [lowerCurve] using h'.symm) (lowerLeg_ne_loop G n i' j t s)
    | right j' =>
      obtain ⟨rfl, rfl⟩ := eq_of_loop_eq G n hs ht (by simpa [lowerCurve] using h')
      exact ⟨rfl, rfl⟩

/-- The curves are over the flat part and under the sheet, which only legs reach, at their ends. -/
theorem lowerCurve_mem (r : Fin (n + G)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((lowerCurve G n r s).1, (lowerCurve G n r s).2.1) ∈ Model.flat G ∧
      (lowerCurve G n r s).1 ∈ Icc (-(3 / 4)) (3 * (G : ℝ) + 8 / 5) ∧
      (lowerCurve G n r s).2.1 ∈ Icc (-(8 / 5) : ℝ) (88 / 50) ∧
      ((lowerCurve G n r s).2.2 ∈ Ico 0 (sheetHeight G) ∨
        ∃ i, r = Fin.castAdd G i ∧ s = 1) := by
  induction r using Fin.addCases with
  | left i =>
    obtain ⟨hf, hx⟩ := lowerLeg_mem G n i hs
    obtain ⟨hy0, hy1⟩ := lowerLegOrdinate_mem hs
    obtain ⟨⟨hz0, -⟩, hz1⟩ := lowerLegDepth_mem G hs
    simp only [lowerCurve, Fin.addCases_left]
    refine ⟨hf, ⟨hx.1, hx.2.trans (couponRight_mem G).2⟩,
      ⟨le_trans (by norm_num) hy0, hy1.trans (by norm_num)⟩, ?_⟩
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · exact Or.inr ⟨i, rfl, h1⟩
    · exact Or.inl ⟨hz0, hz1 h1⟩
  | right j =>
    obtain ⟨hf, hx⟩ := loop_mem G n j hs
    obtain ⟨hy0, hy1⟩ := loopOrdinate_mem G j hs
    simp only [lowerCurve, Fin.addCases_right]
    exact ⟨hf, hx, ⟨le_trans (by norm_num) hy0, hy1⟩, Or.inl ⟨le_rfl, sheetHeight_pos G⟩⟩

/-- At the coupon a leg runs straight up in the middle plane. -/
theorem deriv_lowerLeg_coupon :
    deriv lowerLegOrdinate 0 = 3 / 2 ∧ deriv (lowerLegDepth G) 0 = 0 := by
  rw [(hasDerivAt_lowerLegOrdinate 0).deriv, (hasDerivAt_lowerLegDepth G 0).deriv,
    smoothStep_of_le (show (1 / 2 : ℝ) < 3 / 4 by norm_num) (by norm_num),
    deriv_smoothStep_of_lt (show (1 / 2 : ℝ) < 3 / 4 by norm_num) (by norm_num),
    smoothStep_of_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (by norm_num)]
  norm_num

/-! ### The drawing -/

variable {C : Type u}

/-- The points of a row on the top face, framed towards the front. -/
def lowerBoundary (row : List (C × Bool)) : Boundary C where
  pts := range fun i : Fin row.length =>
    (((markPlace row.length i + 1) / lowerWidth G, 1 / 2), ((0, -(1 / 4)) : ℝ × ℝ),
      (row.get i).1, (row.get i).2)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨h0, h1⟩ := markPlace_mem row.length i
    have hW := lowerWidth_pos G
    refine ⟨⟨div_pos (by linarith) hW, ?_⟩, by norm_num, by norm_num⟩
    rw [div_lt_one hW, lowerWidth]
    linarith [Nat.cast_nonneg (α := ℝ) G]
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩ h
    have := congrArg Prod.snd h
    norm_num at this
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have e : markPlace row.length i = markPlace row.length j := by
      have := congrArg Prod.fst h
      simpa [(lowerWidth_pos G).ne'] using this
    rw [(strictMono_markPlace row.length).injective e]

/-- One coupon, a ribbon for each end of the row and one for each loop. -/
@[reducible] def lowerGraph (row : List (C × Bool)) : RibbonGraphB where
  ribbons := row.length + G
  coupons := 1
  dir := Fin.addCases (fun i => (row.get i).2) fun _ => false
  annular _ := false
  legs _ top := if top then legList (Fin.castAdd G) (Fin.natAdd row.length) false else []
  legs_nodup c top := by
    split_ifs
    · exact nodup_legList (Fin.castAdd_injective _ _) (Fin.natAdd_injective _ _)
        DGGPR.StateSpace.Handlebody.castAdd_ne_natAdd
    · exact List.nodup_nil
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp
    exact (h (Prod.ext (Subsingleton.elim _ _) rfl)).elim
  annular_not_leg _ _ _ _ h := by simp at h

variable {G} {row : List (C × Bool)} {l : Fin G → C}

/-- The free bases are the upper ends of the legs. -/
theorem isFree_lowerGraph_iff (b : Fin (lowerGraph G row).ribbons × Bool) :
    (lowerGraph G row).IsFree b ↔ ∃ i, b = (Fin.castAdd G i, true) := by
  constructor
  · intro h
    have hb : b ∉ legList (Fin.castAdd G) (Fin.natAdd row.length) false := h.2 (0 : Fin 1) true
    rw [mem_legList] at hb
    obtain ⟨r, e⟩ := b
    induction r using Fin.addCases with
    | left i =>
      refine ⟨i, ?_⟩
      cases e
      · exact absurd (Or.inl ⟨i, rfl⟩) hb
      · rfl
    | right j => exact absurd (Or.inr ⟨j, rfl⟩) hb
  · rintro ⟨i, rfl⟩
    refine ⟨rfl, fun c top hb => ?_⟩
    cases top
    · simp at hb
    · rcases mem_legList.1
        (show _ ∈ legList (Fin.castAdd G) (Fin.natAdd row.length) false from hb) with
        ⟨k, hk⟩ | ⟨j, hj⟩
      · simp at hk
      · exact DGGPR.StateSpace.Handlebody.castAdd_ne_natAdd i j hj

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colour of a ribbon. -/
def lowerColour (row : List (C × Bool)) (l : Fin G → C) : Fin (row.length + G) → C :=
  Fin.addCases (fun i => (row.get i).1) l

/-- The top base of the coupon carries the row and the feet. -/
theorem baseColour_lowerGraph (c : Fin (lowerGraph G row).coupons) (top : Bool) :
    (lowerGraph G row).baseColour (lowerColour row l) c top =
      if top then rowObj (row ++ footEnds false l) else 𝟙_ C := by
  cases top
  · simp [baseColour, lowerGraph]
    rfl
  · simp only [baseColour, rowObj, if_true]
    exact congrArg RibbonGraphB.tensorList (map_legColour_legList (lowerGraph G row)
      (lowerColour row l) (Fin.castAdd G) (Fin.natAdd row.length) false l
      (fun i => ⟨Fin.addCases_left i, by simp⟩)
      fun j => ⟨Fin.addCases_right j, by simp⟩)

/-- The colouring with the coupon `φ`. -/
def lowerColouring (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) :
    (lowerGraph G row).Colouring C where
  ribbon := lowerColour row l
  coupon c := eqToHom (baseColour_lowerGraph c false) ≫ φ ≫
    eqToHom (baseColour_lowerGraph c true).symm

/-- The coupon is coloured by the given morphism. -/
theorem arrow_lowerColouring (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l))
    (c : Fin (lowerGraph G row).coupons) :
    Arrow.mk ((lowerColouring φ).coupon c) = Arrow.mk φ :=
  Arrow.ext (baseColour_lowerGraph (l := l) c false) (baseColour_lowerGraph (l := l) c true) (by
    simp [lowerColouring])

/-- **The drawing of the standard filling.** -/
def lowerDiagram (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) :
    Diagram Boundary.empty (lowerBoundary G row) where
  graph := lowerGraph G row
  colouring := lowerColouring φ
  strand := lowerStrand G row.length
  framing := lowerFraming G row.length
  plaque _ := lowerPlaque G
  boundary_covered top a ha := by
    cases top
    · exact ha.elim
    · obtain ⟨i, rfl⟩ := ha
      refine ⟨(Fin.castAdd G i, true), (isFree_lowerGraph_iff _).2 ⟨i, rfl⟩, ?_⟩
      have hH := (sheetHeight_pos G).ne'
      simp [lowerStrand, level, lowerLeg_one, lowerCoord, dip_of_ge, hH]
      norm_num
  plaque_upward c q _ := by rw [fderiv_lowerPlaque]; norm_num
  strand_contDiff := contDiff_lowerStrand G _
  framing_contDiff := contDiff_lowerFraming G _
  plaque_contDiff _ := by unfold lowerPlaque; fun_prop
  framing_independent r s hs := linearIndependent_lowerStrand G _ r hs
  plaque_immersion c q _ v w h := by
    rw [fderiv_lowerPlaque, fderiv_lowerPlaque] at h
    have hw : couponRight G + 3 / 4 ≠ 0 := by linarith [(couponRight_mem G).1]
    simp only [Prod.mk.injEq, and_self] at h
    refine Prod.ext ?_ (by linarith [h.2])
    exact mul_right_cancel₀ hw ((div_left_inj' (lowerWidth_pos G).ne').1 h.1)
  annular_periodic j h := by simp at h
  strand_injective r r' s t hs ht h := by
    obtain ⟨rfl, rfl⟩ := lowerStrand_injective G _ hs ht h
    exact ⟨rfl, Or.inl rfl⟩
  plaque_injective c c' q q' _ _ h := by
    refine ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    have hw : couponRight G + 3 / 4 ≠ 0 := by linarith [(couponRight_mem G).1]
    simp only [lowerPlaque, Prod.mk.injEq] at h
    have h1 := (div_left_inj' (lowerWidth_pos G).ne').1 h.1
    exact Prod.ext (mul_right_cancel₀ hw (by linarith)) (by linarith [h.2.1])
  strand_plaque r c s q hs hq h := by
    rw [lowerStrand_eq, lowerPlaque_eq G hq] at h
    have h' := injective_lowerCoord G h
    induction r using Fin.addCases with
    | left i =>
      obtain ⟨hs0, hq1⟩ := eq_of_lowerLeg_eq_lowerSquare G _ i hs hq
        (by simpa [lowerCurve] using h')
      exact ⟨false, true, mem_legList.2 (Or.inl ⟨i, rfl⟩), by simp [level, hs0],
        by simp [level, hq1]⟩
    | right j =>
      obtain ⟨⟨e, he⟩, hq1⟩ := eq_of_loop_eq_lowerSquare G _ j hs hq
        (by simpa [lowerCurve] using h')
      exact ⟨e, true, mem_legList.2 (Or.inr ⟨j, rfl⟩), he, by simp [level, hq1]⟩
  legs_attached c top := by
    cases top
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp, by simp⟩
    · refine ⟨portList G row.length, sortedLT_portList G _,
        fun x hx => mem_Ioo_of_mem_portList hx, ?_⟩
      have hH := sheetHeight_pos G
      simp only [if_true]
      refine forall₂_legList (fun i => ?_) fun j e => ?_
      · have hk : 0 < 3 / 2 / (4 * sheetHeight G ^ 2) := by positivity
        refine isLegAt_lowerPlaque G
          (a := (deriv (lowerLeg G row.length i) 0).1 / lowerWidth G) (b := 3 / 8)
          (k := 3 / 2 / (4 * sheetHeight G ^ 2)) (by norm_num) hk ?_ ?_ ?_
        · rw [lowerStrand_eq]
          simp only [lowerCurve, Fin.addCases_left, level, Bool.false_eq_true, if_false]
          rw [lowerLeg_zero, ← lowerPlaque_eq]
          exact ⟨⟨(legPlace_mem_Ioo _ _).1.le, (legPlace_mem_Ioo _ _).2.le⟩, zero_le_one, le_rfl⟩
        · rw [deriv_lowerStrand]
          obtain ⟨hd0, hd1⟩ := deriv_lowerLeg_coupon G
          have hy : (lowerLeg G row.length i 0).2.1 = -(3 / 2) := by
            rw [lowerLeg_zero]; norm_num [lowerSquare]
          simp only [lowerCurve, Fin.addCases_left, level, Bool.false_eq_true, if_false, outward,
            lowerCoordDeriv, deriv_lowerLeg_snd, hd0, hd1, hy,
            deriv_dip_of_lt (show (-(3 / 2) : ℝ) < -1 by norm_num)]
          norm_num
        · obtain ⟨hd0, hd1⟩ := deriv_lowerLeg_coupon G
          simp [lowerFraming, level, lowerCoordDeriv, lowerLegNormal, hd0, hd1]
          field_simp
      · have hb : 0 < loopRise G j * π / 4 := by
          have := (loopRise_mem G j).1
          positivity
        refine isLegAt_lowerPlaque G
          (a := -outward e * ((deriv (loop G row.length j) (level e)).1 / lowerWidth G))
          (b := loopRise G j * π / 4) (k := 1) hb one_pos ?_ ?_ ?_
        · rw [lowerStrand_eq]
          simp only [lowerCurve, Fin.addCases_right]
          rw [loop_level, ← lowerPlaque_eq]
          exact ⟨⟨(legPlace_mem_Ioo _ _).1.le, (legPlace_mem_Ioo _ _).2.le⟩, zero_le_one, le_rfl⟩
        · rw [deriv_lowerStrand]
          have hy : (loop G row.length j (level e)).2.1 = -(3 / 2) := by
            rw [loop_level]; norm_num [lowerSquare]
          simp only [lowerCurve, Fin.addCases_right, lowerCoordDeriv, deriv_loop_snd, hy,
            deriv_dip_of_lt (show (-(3 / 2) : ℝ) < -1 by norm_num)]
          cases e <;> simp [level, outward]
          all_goals ring
        · simp [lowerFraming]
  strand_mem_openCube r s hs h := by
    rw [lowerStrand_eq]
    obtain ⟨-, hx, hy, hz | ⟨i, rfl, rfl⟩⟩ := lowerCurve_mem G _ r hs
    · exact lowerCoord_mem_openCube G hx hy hz
    · exact absurd rfl (h true ((isFree_lowerGraph_iff _).2 ⟨i, rfl⟩))
  plaque_mem_openCube c q hq := by
    rw [lowerPlaque_eq G hq]
    obtain ⟨-, hx, hy⟩ := lowerSquare_mem G hq
    exact lowerCoord_mem_openCube G ⟨hx.1, hx.2.trans (couponRight_mem G).2⟩
      ⟨hy.1, hy.2.trans (by norm_num)⟩ ⟨le_rfl, sheetHeight_pos G⟩
  free_end b hb := by
    obtain ⟨i, rfl⟩ := (isFree_lowerGraph_iff b).1 hb
    have hH := (sheetHeight_pos G).ne'
    have key : ∀ s : ℝ, 3 / 4 < s →
        lowerStrand G row.length (Fin.castAdd G i) s =
          ((markPlace row.length i + 1) / lowerWidth G, 1 / 2, (3 + s) / 4) ∧
        lowerFraming G row.length (Fin.castAdd G i) s = (0, -(1 / 4), 0) := fun s hs => by
      constructor
      · simp [lowerStrand, lowerLeg_of_ge i hs.le, lowerCoord, dip_of_ge, hH]
        norm_num
      · simp [lowerFraming, lowerLeg_of_ge i hs.le, lowerCoordDeriv, lowerLegNormal_of_gt hs,
          deriv_dip_of_gt, hH]
        norm_num
    refine ⟨true, (((markPlace row.length i + 1) / lowerWidth G, 1 / 2),
      ((0, -(1 / 4)) : ℝ × ℝ), (row.get i).1, (row.get i).2), ⟨i, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [lowerColouring, lowerColour]
    · simp [upward]
    · simp only [level, if_true]
      rw [(key 1 (by norm_num)).1]
      norm_num
    · simp only [level, if_true]
      rw [(key 1 (by norm_num)).2]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show (3 / 4 : ℝ) < level true by norm_num [level]))] with s hs
      rw [(key s hs).1, (key s hs).2, (key (level true) (by norm_num [level])).2]
      simp

/-! ### The filling -/

/-- The drawing is placed by the shear as a filling. -/
theorem isFillingShear_lowerDiagram (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) :
    Model.IsFillingShear G (markSite G row.length) markVector row.get (-1, -2)
      (lowerWidth G, 4) 4 (lowerLift G) (lowerDiagram φ) where
  pos := ⟨lowerWidth_pos G, by norm_num, by norm_num⟩
  contDiff := contDiff_lowerLift G
  exists_pts := by
    refine ⟨fun i => ((markPlace row.length i + 1) / lowerWidth G, 1 / 2), (0, -(1 / 4)), rfl,
      by simp [markVector], fun i => ⟨?_, ?_⟩⟩
    · have hW := (lowerWidth_pos G).ne'
      simp [Model.fillingPlace, markSite]
      refine ⟨?_, ?_⟩ <;> field_simp <;> ring
    · have hc : Continuous fun q : ℝ × ℝ => -2 + 4 * q.2 := by fun_prop
      filter_upwards [(hc.tendsto _).eventually (Ioi_mem_nhds
        (show -(1 / 2) < -2 + 4 * (1 / 2 : ℝ) by norm_num))] with q hq
      simp [lowerLift, dip_of_ge (le_of_lt hq)]
  mem_openSolid := by
    rintro p ⟨hp | hp, hc⟩
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      change lowerChart G (lowerStrand G row.length r s) ∈ Model.openSolid G
      rw [show lowerChart G (lowerStrand G row.length r s) = lowerCurve G row.length r s from
        lowerChart_lowerStrand G row.length r s]
      obtain ⟨hf, -, -, hz | ⟨i, rfl, rfl⟩⟩ := lowerCurve_mem G _ r hs
      · exact Model.mem_openSolid_of_abs_lt G hf
          (show |(lowerCurve G row.length r s).2.2| < _ from (abs_of_nonneg hz.1).trans_lt hz.2)
      · refine absurd hc.2.2 ?_
        simp [lowerDiagram, lowerStrand, lowerLeg_one, lowerCoord, dip_of_ge,
          (sheetHeight_pos G).ne']
        norm_num
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      show lowerChart G (lowerPlaque G q) ∈ _
      rw [lowerChart_lowerPlaque G hq]
      exact Model.mem_openSolid_of_abs_lt G (lowerSquare_mem G hq).1
        (by simpa [lowerSquare] using sheetHeight_pos G)

/-- **The standard filling** of the surface of the pairing, of weight zero. -/
def lowerFilling (L : Model.Lagrangian G) (row : List (C × Bool)) (l : Fin G → C)
    (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) :
    DGGPR.DecoratedCobordism DGGPR.DecoratedSurface.empty (pairingSurface G L row) :=
  Model.fillingCobordism L (injective_markSite G row.length) (isFillingShear_lowerDiagram φ)

end SkeinStructure.GraphBasis.Pairing

end
