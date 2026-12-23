/-
The field between the edges is a product next to the sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.TubeProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The product next to the sheet

When in a tube the base field is a field of the sheet spread by the tube plus half the field
across, the field between the edges moves the angle by a speed of the angle alone and the foot by
the field of the sheet.  So a field equal to it near the sheet is a product there, with the speed
of the slab, which vanishes at the slopes `±1` and `±3`.

## Main definitions

* `Canon.Sutured.slabRate`, `Canon.Sutured.slabAngle`
* `Canon.Sutured.BetweenData.IsProduct`

## Main results

* `Canon.Sutured.BetweenData.IsProduct.rate_arg_foot`
* `Canon.Sutured.BetweenData.IsProduct.isProductField`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

/-- The speed of the angle in a slab of width `r`. -/
def slabRate (r b : ℝ) : ℝ := 1 / 2 + SlabAngle.speedShift r (Complex.exp (b * Complex.I))

/-- The angle at which the slope in a slab of width `r` is `τ`. -/
def slabAngle (r τ : ℝ) : ℝ := 2 * Real.arctan (r * τ / 2)

theorem contDiff_slabRate {r : ℝ} (hr : r ≠ 0) : ContDiff ℝ ∞ (slabRate r) :=
  contDiff_const.add ((SlabAngle.contDiff_speedShift hr).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)

theorem slope_exp {r : ℝ} (τ : ℝ) (hr : r ≠ 0) :
    SlabAngle.slope r (Complex.exp (slabAngle r τ * Complex.I)) = τ := by
  have h1 : 0 < Real.cos (Real.arctan (r * τ / 2)) := Real.cos_arctan_pos _
  rw [SlabAngle.slope, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, slabAngle,
    Real.cos_two_mul, Real.sin_two_mul]
  have h2 := Real.tan_arctan (r * τ / 2)
  rw [Real.tan_eq_sin_div_cos, div_eq_iff h1.ne'] at h2
  rw [h2]
  field_simp
  ring

/-- The speed vanishes at the slopes `±1` and `±3`. -/
theorem slabRate_slabAngle {r τ : ℝ} (hr : r ≠ 0) (hsmall : |r * τ / 2| ≤ 1 / 2)
    (hτ : τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3) : slabRate r (slabAngle r τ) = 0 := by
  have hre : 1 / 2 ≤ (Complex.exp (slabAngle r τ * Complex.I)).re := by
    rw [Complex.exp_ofReal_mul_I_re, slabAngle, Real.cos_two_mul, Real.cos_sq_arctan]
    have h1 : (r * τ / 2) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 hsmall]
    have h2 : 4 / 5 ≤ 1 / (1 + (r * τ / 2) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  rw [slabRate, SlabAngle.speedShift, slope_exp τ hr, SlabAngle.nearWeight_eq_one hre,
    SlabProfile.speed_eq_zero.2 hτ]
  ring

theorem strictMono_slabAngle {r : ℝ} (hr : 0 < r) : StrictMono (slabAngle r) := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono (by nlinarith)) two_pos

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- Where the map is one a field changes its angle as its imaginary part. -/
theorem rateAlong_arg_of_eq_one {x : N} (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) φ x)
    (hx : φ x = 1) (X : N → EuclideanSpace ℝ (Fin 3)) :
    rateAlong X (fun y => (φ y).arg) x = rateAlong X (fun y => (φ y).im) x := by
  have h1 : HasFDerivAt (fun z : ℂ => z.arg) Complex.imCLM (φ x) := by
    rw [hx]
    exact ((Complex.imCLM.hasFDerivAt.comp (1 : ℂ)
      (Complex.hasStrictFDerivAt_log_real Complex.one_mem_slitPlane).hasFDerivAt).congr_fderiv
        (by ext z; simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (Complex.log_im z).symm)
  exact DFunLike.congr_fun ((h1.hasMFDerivAt.comp x hφ.hasMFDerivAt).mfderiv.trans
    (Complex.imCLM.hasMFDerivAt.comp x hφ.hasMFDerivAt).mfderiv.symm) (X x)

/-- A flow carries its field to itself. -/
theorem mfderiv_flow_field {X : N → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → N → N}
    (hΦ : IsFlowOf Φ X) (t : ℝ) (y : N) :
    mfderiv (𝓡 3) (𝓡 3) (Φ t) y (X y) = X (Φ t y) := by
  have ht : ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ t) :=
    hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h0 : Φ 0 y = y := hΦ.map_zero y
  have h1 := ((ht _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
    (hΦ.isIntegralCurve y 0)
  have he : (fun u => Φ t (Φ u y)) = (fun u => Φ u (Φ t y)) := funext fun u => by
    rw [← hΦ.map_add, ← hΦ.map_add, add_comm]
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u => Φ t (Φ u y)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ 0 (Φ t y)))) := by
    rw [he]; exact hΦ.isIntegralCurve (Φ t y) 0
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  have h4 : mfderiv (𝓡 3) (𝓡 3) (Φ t) (Φ 0 y) ((1 : ℝ) • X (Φ 0 y)) = (1 : ℝ) • X (Φ t y) := by
    refine h3.trans ?_
    show (1 : ℝ) • X (Φ 0 (Φ t y)) = (1 : ℝ) • X (Φ t y)
    rw [hΦ.map_zero (Φ t y)]
  rw [one_smul, one_smul, h0] at h4
  exact h4

/-- A flow for the opposite time undoes its differential. -/
theorem mfderiv_flow_neg {X : N → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → N → N}
    (hΦ : IsFlowOf Φ X) (t : ℝ) (y : N) (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (Φ (-t)) (Φ t y) (mfderiv (𝓡 3) (𝓡 3) (Φ t) y w) = w := by
  have ht : ∀ u, ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ u) := fun u =>
    hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 := mfderiv_comp_apply y ((ht (-t) _).mdifferentiableAt (by simp))
    ((ht t y).mdifferentiableAt (by simp)) (f := Φ t) w
  rw [show Φ (-t) ∘ Φ t = id from funext fun z => by
    rw [comp_apply, ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]; rfl, mfderiv_id] at h1
  exact h1.symm

/-- The differential of a flow for a moving time. -/
theorem mfderiv_flow_moving {X : N → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → N → N}
    (hΦ : IsFlowOf Φ X) {g : N → ℝ} {y : N} (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y)
    (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (fun z => Φ (g z) z) y w =
      HAdd.hAdd (α := EuclideanSpace ℝ (Fin 3)) (β := EuclideanSpace ℝ (Fin 3))
        (rateAlong (fun _ => w) g y • X (Φ (g y) y)) (mfderiv (𝓡 3) (𝓡 3) (Φ (g y)) y w) := by
  have hP : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × N => Φ p.1 p.2) (g y, y) :=
    (hΦ.contMDiff _).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt (𝓡 3) (𝓡 3) (fun z : N => z) y := mdifferentiableAt_id
  refine (mfderiv_comp_apply y (g := fun p : ℝ × N => Φ p.1 p.2) (f := fun z => (g z, z)) hP
    (hg.prodMk hid) w).trans ((mfderiv_prod_eq_add_apply hP).trans ?_)
  rw [mfderiv_prodMk hg hid, show mfderiv (𝓡 3) (𝓡 3) (fun z : N => z) y = _ from mfderiv_id]
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => Φ u y) (g y) (rateAlong (fun _ => w) g y) + _ = _
  rw [(hΦ.isIntegralCurve y (g y)).mfderiv]
  rfl

namespace BetweenData

variable (B : BetweenData h s φ)

/-- In the tube the base field is a field of the sheet spread by the tube plus half the field
across. -/
structure IsProduct (T : SheetTube h φ) (X : N → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The field across is the field of the tube. -/
  across_eq : B.across = T.field
  /-- The base field in the tube. -/
  base_eq : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ T.width →
    B.base y = T.spread X y + (1 / 2 : ℝ) • T.field y
  /-- The field of the sheet is tangent to it. -/
  tangent : ∀ x, 0 ≤ h x → φ x = 1 → rateAlong X (fun y => (φ y).im) x = 0

namespace IsProduct

variable {B} {T : SheetTube h φ} {X : N → EuclideanSpace ℝ (Fin 3)} (hB : B.IsProduct T X)
  [T2Space N] {r : ℝ}

include hB

omit [T2Space N] in
theorem field_eq {y : N} (hy : 0 ≤ h y) (ha : |(φ y).arg| ≤ T.width) :
    B.field r y = T.spread X y + (1 / 2 + SlabAngle.speedShift r (φ y)) • T.field y := by
  rw [field, hB.across_eq, hB.base_eq y hy ha, add_smul, add_assoc]

/-- In the tube the field moves the angle at the speed of the slab and the foot along the sheet's
field. -/
theorem rate_arg_foot {y : N} (hy : 0 ≤ h y) (ha : |(φ y).arg| ≤ T.width) :
    rateAlong (B.field r) (fun z => (φ z).arg) y = slabRate r (φ y).arg ∧
      mfderiv (𝓡 3) (𝓡 3) T.foot y (B.field r y) = X (T.foot y) := by
  obtain ⟨hx, hx1, hfl⟩ := T.foot_spec hy ha
  set x := T.foot y with hxdef
  set a := (φ y).arg with hadef
  have hexp : φ y = Complex.exp (a * Complex.I) := by
    rw [← hfl]; exact T.map_flow hx hx1 ha
  have hyD : y ∈ T.domain := (T.cover y hy ha).1
  have hsp : rateAlong (T.spread X) (fun z => (φ z).arg) y = 0 := by
    have h1 := T.rateAlong_spread T.isOpen_domain T.contMDiffOn_arg (c := 1) T.rate_angle X hx hx1
      ha (T.orbit_mem hx hx1 ha)
    rw [hfl] at h1
    rw [h1, rateAlong_arg_of_eq_one ((T.contMDiff_map x).mdifferentiableAt (by simp)) hx1,
      hB.tangent x hx hx1]
  have hv : rateAlong T.field (fun z => (φ z).arg) y = 1 := T.rate_angle y hyD
  have hrate : rateAlong (B.field r) (fun z => (φ z).arg) y = slabRate r a := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).arg) y
    show L (B.field r y) = _
    rw [hB.field_eq hy ha, map_add, map_smul, show L (T.spread X y) = 0 from hsp,
      show L (T.field y) = 1 from hv, slabRate, ← hexp, smul_eq_mul, zero_add, mul_one]
  refine ⟨hrate, ?_⟩
  -- the differential of the foot
  have hθd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).arg) y :=
    (T.contMDiffOn_arg.contMDiffAt (T.isOpen_domain.mem_nhds hyD)).mdifferentiableAt (by simp)
  refine (mfderiv_flow_moving T.isFlow hθd.neg (B.field r y)).trans ?_
  have hn : rateAlong (fun _ => B.field r y) (-fun z => (φ z).arg) y = -slabRate r a := by
    rw [rateAlong, mfderiv_neg]
    show -(rateAlong (B.field r) (fun z => (φ z).arg) y) = _
    rw [hrate]
  rw [hn]
  set k := slabRate r a
  have hW : B.field r y = T.spread X y + k • T.field y := by
    rw [hB.field_eq hy ha, show k = 1 / 2 + SlabAngle.speedShift r (φ y) by rw [hexp]; rfl]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (T.flow (-a)) y
  have hsX : L (T.spread X y) = X x := by
    show mfderiv (𝓡 3) (𝓡 3) (T.flow (-a)) y (mfderiv (𝓡 3) (𝓡 3) (T.flow a) x (X x)) = X x
    have := mfderiv_flow_neg T.isFlow a x (X x)
    rwa [hfl] at this
  have hv' : L (T.field y) = T.field x := mfderiv_flow_field T.isFlow (-a) y
  show -k • T.field x + L (B.field r y) = X x
  rw [hW, map_add, map_smul, hsX, hv', neg_smul]
  abel

/-- A field that is that of the data where `|arg| ≤ b` is a product there. -/
theorem isProductField {Z : N → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hZs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N))
    (hr : r ≠ 0) {b : ℝ} (hb : b ≤ T.width)
    (hZ : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ b → Z y = B.field r y) :
    T.IsProductField Z X (slabRate r) b where
  contMDiff_field := hZs
  contMDiff_sheet := hX
  contDiff_speed := contDiff_slabRate hr
  le_width := hb
  rate_arg y hy ha := by
    rw [rateAlong, hZ y hy ha]
    exact (hB.rate_arg_foot hy (ha.trans hb)).1
  mfderiv_foot y hy ha := by
    rw [hZ y hy ha]
    exact (hB.rate_arg_foot hy (ha.trans hb)).2

end IsProduct

end BetweenData

end Canon.Sutured
