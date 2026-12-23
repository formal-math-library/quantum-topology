/-
A cylinder function of two families of loops that share their base points only has no continuous
gradient.
-/
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.AxisAverage
import Canon.Lemmas.InstantonFloer.Closed.HolonomyVariation
import Canon.Lemmas.InstantonFloer.ModelTubes
import Canon.Lemmas.InstantonFloer.StereographicDegree
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Manifold.TorusCoefficients
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Loops that share their base points only

The solid tori of the data of a cylinder function coincide near the base disc.  On the flat torus
the loops `τ ↦ (τ / 2π, y₀, y₁)` and `τ ↦ (τ / 2π, y₀ + τ / 2π, y₁)` are closed, immersed and have
the same base points, but leave them in different directions.  At a constant connection whose
holonomies along them are `-i` and `-j` the derivative of the mean of `re (w 0 * w 1)` in the
direction `c (x₀) k dx₁` is the integral of `c (t) cos (π t)` over the unit interval.  The cosine
has different values at the two ends, so no continuous form represents this derivative.

## Main results

* `Checks.CylinderBase.hasDerivAt_value`: the derivative.
* `Checks.CylinderBase.exists_loops_without_gradient`: there is no continuous gradient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory Set
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj haar)
open InstantonFloer.Closed GaugeAnalysis.TorusTrajectory
open SingularInstanton (imUnit imUnit_mul_self)

noncomputable section

namespace Checks.CylinderBase

/-- The linear map under the loops: straight ones for `0`, slanted ones for `1`. -/
def loopLine (j : Fin 2) : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  tubeMap + ((j : ℝ) / (2 * Real.pi)) •
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).smulRight (EuclideanSpace.single 1 1)

/-- The loops along a line of the torus, straight or slanted. -/
def loops (j : Fin 2) (p : ℝ × EuclideanSpace ℝ (Fin 2)) : FlatTorus 3 :=
  proj (loopLine j p)

/-- The coordinates of the map. -/
theorem loopLine_apply (j : Fin 2) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    loopLine j (τ, y) = !₂[τ / (2 * Real.pi), y 0 + j * (τ / (2 * Real.pi)), y 1] := by
  ext i
  fin_cases i <;> simp [loopLine, tubeMap_apply]
  ring

/-- The map is injective. -/
theorem injective_loopLine (j : Fin 2) : Function.Injective (loopLine j) := by
  rintro ⟨τ, y⟩ ⟨τ', y'⟩ h
  rw [loopLine_apply, loopLine_apply] at h
  have h0 : τ / (2 * Real.pi) = τ' / (2 * Real.pi) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : y 0 + j * (τ / (2 * Real.pi)) = y' 0 + j * (τ' / (2 * Real.pi)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : y 1 = y' 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  rw [h0, add_left_inj] at h1
  refine Prod.ext ((div_left_inj' (by positivity)).1 h0) (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h1, h2]

/-- The loops are smooth. -/
theorem contMDiff_loops (j : Fin 2) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (loops j) :=
  (Manifold.FlatTorus.contMDiff_proj ∞).comp (loopLine j).contDiff.contMDiff

/-- The loops are closed. -/
theorem periodic_loops (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (fun τ => loops j (τ, y)) (2 * Real.pi) := fun τ => by
  refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_
  rw [loopLine_apply, loopLine_apply, add_div, div_self Real.two_pi_pos.ne']
  fin_cases i
  · exact ⟨-1, by simp⟩
  · exact ⟨-j, by simp; ring⟩
  · exact ⟨0, by simp⟩

/-- The differential of the loops. -/
theorem mfderiv_loops (j : Fin 2) (p v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (loops j) p v =
      (loopLine j v : EuclideanSpace ℝ (Fin 3)) := by
  have h1 := mfderiv_comp p
    ((Manifold.FlatTorus.contMDiff_proj (d := 3) 1 (loopLine j p)).mdifferentiableAt one_ne_zero)
    (loopLine j).differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, (loopLine j).fderiv, Manifold.FlatTorus.mfderiv_proj] at h1
  exact congrFun (congrArg DFunLike.coe h1) v

/-- The loops are immersed. -/
theorem injective_mfderiv_loops (j : Fin 2) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (loops j) p) :=
  fun v w h => injective_loopLine j
    (((mfderiv_loops j p v).symm.trans h).trans (mfderiv_loops j p w))

/-- The loops through a point of the disc have one base point. -/
theorem loops_zero (j j' : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    loops j (0, y) = loops j' (0, y) := by
  simp [loops, loopLine_apply]

/-- The pull-back of a form. -/
theorem loopPullback_loops (j : Fin 2) (A : Form (FlatTorus 3))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    loopPullback torusModel (loops j) A p =
      (2 * Real.pi)⁻¹ • (A 0 (loops j p) + (j : ℝ) • A 1 (loops j p)) := by
  have hv : (loopLine j ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 3)) =
      (2 * Real.pi)⁻¹ • EuclideanSpace.single 0 1 +
        ((2 * Real.pi)⁻¹ * j) • EuclideanSpace.single 1 1 := by
    rw [loopLine_apply]
    ext i
    fin_cases i <;> simp
    ring
  have hs : ∀ c, loopSpeed torusModel (loops j) c p =
      (2 * Real.pi)⁻¹ * (if 0 = c then 1 else 0) + (2 * Real.pi)⁻¹ * j * (if 1 = c then 1 else 0) :=
    fun c => by
    rw [loopSpeed]
    simp only [mfderiv_loops, hv]
    change torusModel.isFrame.coeff c (loops j p)
      ((2 * Real.pi)⁻¹ • torusModel.toFun 0 (loops j p) +
        ((2 * Real.pi)⁻¹ * j) • torusModel.toFun 1 (loops j p)) = _
    rw [map_add, map_smul, map_smul, coeff_torusModel, coeff_torusModel, smul_eq_mul, smul_eq_mul]
  simp only [loopPullback, hs, Fin.sum_univ_three]
  simp [mul_smul]

/-- The connection with the components `(π / 2) i`, `(π / 2) (j - i)` and `0`. -/
def connection : Form (FlatTorus 3) := fun a _ =>
  ![(Real.pi / 2) • imUnit 0, (Real.pi / 2) • (imUnit 1 - imUnit 0), 0] a

/-- It is a connection form. -/
theorem isConnection_connection : IsConnection connection := fun a =>
  ⟨contMDiff_const, fun _ => by fin_cases a <;> simp [connection, imUnit_re]⟩

/-- The form with the second component `g k`. -/
def direction (g : FlatTorus 3 → ℝ) : Form (FlatTorus 3) := fun a x =>
  if a = 1 then g x • imUnit 2 else 0

/-- It is a connection form for smooth `g`. -/
theorem isConnection_direction {g : FlatTorus 3 → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) :
    IsConnection (direction g) := fun a => by
  by_cases h : a = 1
  · have e : direction g a = fun x => g x • imUnit 2 := by
      funext x
      simp [direction, h]
    exact e ▸ ⟨hg.smul contMDiff_const, fun x => by simp [imUnit_re]⟩
  · have e : direction g a = fun _ => 0 := by
      funext x
      simp [direction, h]
    exact e ▸ ⟨contMDiff_const, fun x => rfl⟩

/-- The transport of the connection along the loops. -/
theorem transport_connection (L : ℝ) (j : Fin 2) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    LinearTransport.transport L (loopPullback torusModel (loops j) connection) (τ, y) =
      Real.cos (τ / 4) • (1 : ℍ[ℝ]) - Real.sin (τ / 4) • imUnit j.castSucc := by
  set u : ℍ[ℝ] := imUnit j.castSucc with hu
  have ha : ∀ p, loopPullback torusModel (loops j) connection p = (1 / 4 : ℝ) • u := fun p => by
    have hp : (2 * Real.pi)⁻¹ * (Real.pi / 2) = 1 / 4 := by
      field_simp
      norm_num
    rw [loopPullback_loops, ← hp, mul_smul]
    congr 1
    fin_cases j <;> simp [connection, hu, smul_sub]
  have hd : ∀ r : ℝ, HasDerivAt
      (fun r : ℝ => Real.cos (r / 4) • (1 : ℍ[ℝ]) - Real.sin (r / 4) • u)
      (-((1 / 4 : ℝ) • u) * (Real.cos (r / 4) • (1 : ℍ[ℝ]) - Real.sin (r / 4) • u)) r := fun r => by
    have h4 : HasDerivAt (fun r : ℝ => r / 4) (1 / 4) r := (hasDerivAt_id r).div_const 4
    refine ((h4.cos.smul_const (1 : ℍ[ℝ])).sub (h4.sin.smul_const u)).congr_deriv ?_
    rw [← neg_smul, mul_sub, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      imUnit_mul_self, mul_one]
    module
  have h := LinearTransport.eq_transport_mul L
    (contDiff_loopPullback torusModel (contMDiff_loops j) isConnection_connection)
    (re_loopPullback torusModel isConnection_connection) y convex_univ (mem_univ 0)
    (u := fun r : ℝ => Real.cos (r / 4) • (1 : ℍ[ℝ]) - Real.sin (r / 4) • u)
    (fun r _ => by rw [ha]; exact (hd r).hasDerivWithinAt) (mem_univ τ)
  rw [zero_div, Real.cos_zero, Real.sin_zero, zero_smul, sub_zero, one_smul, mul_one] at h
  exact h.symm

/-- The transport does not see the point of the disc when the family does not. -/
theorem transport_eq_of_forall {a : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} (L : ℝ)
    (ha : ContDiff ℝ ∞ a) (hre : ∀ x, (a x).re = 0) {y y' : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ τ, a (τ, y) = a (τ, y')) (τ : ℝ) :
    LinearTransport.transport L a (τ, y) = LinearTransport.transport L a (τ, y') := by
  have h' := LinearTransport.eq_transport_mul L ha hre y' convex_univ (mem_univ 0)
    (u := fun r => LinearTransport.transport L a (r, y))
    (fun r _ => h r ▸ (LinearTransport.hasDerivAt_transport L ha r y).hasDerivWithinAt)
    (mem_univ τ)
  rwa [LinearTransport.transport_zero L ha hre, mul_one] at h'

/-- The mean, for the density `μ`, of the real part of the product of the two holonomies. -/
def value (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (A : Form (FlatTorus 3)) : ℝ :=
  ∫ y, (holonomy torusModel A (fun τ => loops 0 (τ, y)) *
    holonomy torusModel A fun τ => loops 1 (τ, y)).re * μ y

/-- The derivative in a direction that depends on the first coordinate only. -/
theorem hasDerivAt_value {g : FlatTorus 3 → ℝ} {c : ℝ → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hgc : ∀ z, g (proj z) = c (z 0)) {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : ∫ y, μ y = 1) :
    HasDerivAt (fun s : ℝ => value μ (connection + s • direction g))
      (∫ t in (0 : ℝ)..1, c t * Real.cos (Real.pi * t)) 0 := by
  have hb := isConnection_direction hg
  have hC : ∀ s : ℝ, IsConnection (connection + s • direction g) := fun s a =>
    ⟨(isConnection_connection a).1.add
      ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := s)).smul (hb a).1),
      fun x => by simp [(isConnection_connection a).2 x, (hb a).2 x]⟩
  have hloop : ∀ (j : Fin 2) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      g (loops j (τ, y)) = c (τ / (2 * Real.pi)) := fun j τ y => by
    rw [loops, hgc, loopLine_apply]
    rfl
  have hval : ∀ s : ℝ, value μ (connection + s • direction g) =
      (loopHolonomy torusModel 0 loops (connection + s • direction g) 0 0 *
        loopHolonomy torusModel 0 loops (connection + s • direction g) 0 1).re := fun s => by
    have hj : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
        holonomy torusModel (connection + s • direction g) (fun τ => loops j (τ, y)) =
          loopHolonomy torusModel 0 loops (connection + s • direction g) 0 j := fun j y => by
      rw [holonomy_eq_transport torusModel (contMDiff_loops j) (hC s) 0 y, loopHolonomy]
      refine transport_eq_of_forall 0 (contDiff_loopPullback torusModel (contMDiff_loops j) (hC s))
        (re_loopPullback torusModel (hC s)) (fun τ => ?_) _
      simp [loopPullback_loops, connection, direction, hloop]
    simp only [value, hj, integral_const_mul, hμ, mul_one]
  simp only [hval]
  have h0 := hasDerivAt_loopHolonomy torusModel 0 contMDiff_loops isConnection_connection hb 0 0
  have h1 := hasDerivAt_loopHolonomy torusModel 0 contMDiff_loops isConnection_connection hb 1 0
  have hU : ∀ j, loopHolonomy torusModel 0 loops connection 0 j = -imUnit j.castSucc := fun j => by
    rw [loopHolonomy, transport_connection, show 2 * Real.pi / 4 = Real.pi / 2 by ring]
    simp
  have hz : ∀ p, loopPullback torusModel (loops 0) (direction g) p = 0 := fun p => by
    simp [loopPullback_loops, direction]
  have hk : ∀ τ : ℝ,
      star (LinearTransport.transport 0 (loopPullback torusModel (loops 1) connection)
        (τ, (0 : EuclideanSpace ℝ (Fin 2)))) *
          loopPullback torusModel (loops 1) (direction g) (τ, 0) *
        LinearTransport.transport 0 (loopPullback torusModel (loops 1) connection) (τ, 0) =
      (c (τ / (2 * Real.pi)) / (2 * Real.pi)) •
        (Real.cos (τ / 2) • imUnit 2 + Real.sin (τ / 2) • imUnit 0) := fun τ => by
    have hb1 : loopPullback torusModel (loops 1) (direction g) (τ, 0) =
        (c (τ / (2 * Real.pi)) / (2 * Real.pi)) • imUnit 2 := by
      rw [loopPullback_loops]
      simp [direction, hloop, smul_smul, div_eq_inv_mul]
    rw [transport_connection, hb1, mul_smul_comm, smul_mul_assoc]
    congr 1
    have h2 : τ / 2 = 2 * (τ / 4) := by ring
    rw [h2, Real.cos_two_mul', Real.sin_two_mul]
    ext <;> simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> ring
  simp only [hU, hz] at h0 h1
  simp only [hk] at h1
  have hre : ∀ q : ℍ[ℝ], innerSL ℝ (1 : ℍ[ℝ]) q = q.re := fun q => by simp [Quaternion.inner_def]
  have hd := (innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt 0 (h0.mul h1)
  simp only [Function.comp_def, hre] at hd
  refine hd.congr_deriv ?_
  set f : ℝ → ℍ[ℝ] := fun τ => (c (τ / (2 * Real.pi)) / (2 * Real.pi)) •
    (Real.cos (τ / 2) • imUnit 2 + Real.sin (τ / 2) • imUnit 0)
  have hc : Continuous c := by
    have e : c = fun t => g (proj (t • EuclideanSpace.single 0 1)) := funext fun t => by simp [hgc]
    rw [e]
    exact hg.continuous.comp (Manifold.FlatTorus.continuous_proj.comp (by fun_prop))
  have hf : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hone : ∀ v : ℍ[ℝ], (-imUnit 0 * -(-imUnit 1 * v)).re = innerSL ℝ (imUnit 2) v := fun v => by
    simp [Quaternion.inner_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, neg_zero, zero_smul, add_zero,
    zero_add, hU]
  refine (hone _).trans ?_
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hf]
  have h := intervalIntegral.integral_comp_div (fun t => c t * Real.cos (Real.pi * t))
    Real.two_pi_pos.ne' (a := 0) (b := 2 * Real.pi)
  rw [zero_div, div_self Real.two_pi_pos.ne', smul_eq_mul] at h
  rw [← inv_mul_cancel_left₀ Real.two_pi_pos.ne' (∫ t in (0 : ℝ)..1, _), ← h,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have hτ : Real.pi * (τ / (2 * Real.pi)) = τ / 2 := by field_simp
  simp only [f, hτ]
  simp [Quaternion.inner_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  ring

/-- The character of the first coordinate. -/
theorem torusPhase_single_zero_proj (n : ℤ) (z : EuclideanSpace ℝ (Fin 3)) :
    Manifold.FlatTorus.torusPhase (Pi.single 0 n) (proj z) =
      Complex.exp ((2 * Real.pi * (n * z 0) : ℝ) * Complex.I) := by
  rw [Manifold.FlatTorus.torusPhase_proj]
  congr 1
  simp [Fin.sum_univ_three]
  ring

/-- A continuous function orthogonal to all waves of period one vanishes on the unit interval. -/
theorem eq_zero_of_forall_integral {H : ℝ → ℝ} (hH : Continuous H)
    (hc : ∀ n : ℤ, ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n * t)) * H t = 0)
    (hs : ∀ n : ℤ, ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (n * t)) * H t = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : H t = 0 := by
  have hf : Continuous fun t => (H t : ℂ) := Complex.continuous_ofReal.comp hH
  have hz : ∀ n, fourierCoeffOn zero_lt_one (fun t => (H t : ℂ)) n = 0 := fun n => by
    rw [fourierCoeffOn_eq_integral]
    have e : ∀ x : ℝ, fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (H x : ℂ) =
        ((Real.cos (2 * Real.pi * ((-n : ℤ) * x)) * H x : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * ((-n : ℤ) * x)) * H x : ℝ) : ℂ) * Complex.I := fun x => by
      rw [fourier_coe_apply, smul_eq_mul]
      have : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((1 - 0 : ℝ) : ℂ) =
          ((2 * Real.pi * ((-n : ℤ) * x) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    simp only [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hc, hs]
    · simp
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hL : MemLp (fun t => (H t : ℂ)) 2 (volume.restrict (Ioc 0 1)) :=
    .of_bound hf.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioc).2
      (.of_forall fun x hx => hC x (Ioc_subset_Icc_self hx)))
  have h := hasSum_sq_fourierCoeffOn zero_lt_one hL
  simp only [hz, norm_zero, sub_zero, inv_one, one_smul] at h
  have h0 : ∫ x in (0 : ℝ)..1, ‖(H x : ℂ)‖ ^ 2 = 0 :=
    h.unique (by simp)
  by_contra hne
  refine (intervalIntegral.integral_pos zero_lt_one (f := fun x => ‖(H x : ℂ)‖ ^ 2) (by fun_prop)
    (fun x _ => by positivity) ⟨t, ht, ?_⟩).ne' h0
  have : (H t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hne
  positivity

/-- The mean over a slice of the torus of the coefficient of `k` in the second component. -/
def sliceMean (ν : Form (FlatTorus 3)) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (ν 1 (proj (0 + boxPoint 0 t u v))).imK

/-- The mean is continuous. -/
theorem continuous_sliceMean {ν : Form (FlatTorus 3)} (hν : Continuous (ν 1)) :
    Continuous (sliceMean ν) := by
  have hP : Continuous fun q : (ℝ × ℝ) × ℝ => boxPoint 0 q.1.1 q.1.2 q.2 := by
    unfold boxPoint; fun_prop
  have h3 : Continuous fun q : (ℝ × ℝ) × ℝ => (ν 1 (proj (0 + boxPoint 0 q.1.1 q.1.2 q.2))).imK :=
    Quaternion.continuous_imK.comp (hν.comp (Manifold.FlatTorus.continuous_proj.comp
      (continuous_const.add hP)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 0 1) 0 1

/-- The mean has one value at the two ends. -/
theorem sliceMean_one (ν : Form (FlatTorus 3)) : sliceMean ν 1 = sliceMean ν 0 := by
  have h := fun u v => (proj_boxPoint_add_one 0 0 0 u v).1
  simp only [zero_add] at h
  simp only [sliceMean, zero_add, h]

/-- The pairing with a direction that depends on the first coordinate only. -/
theorem l2Inner_direction {ν : Form (FlatTorus 3)} (hν : Continuous (ν 1)) {g : FlatTorus 3 → ℝ}
    {c : ℝ → ℝ} (hg : Continuous g) (hgc : ∀ z, g (proj z) = c (z 0)) :
    l2Inner torusModel ν (direction g) = ∫ t in (0 : ℝ)..1, c t * sliceMean ν t := by
  have hf : Continuous fun x => g x * (ν 1 x).imK := hg.mul (Quaternion.continuous_imK.comp hν)
  trans ∫ x, g x * (ν 1 x).imK ∂haar 3
  · show ∫ x, _ ∂Manifold.frameVolume torusModel.toFun = _
    rw [show torusModel.toFun = Manifold.FlatTorus.torusFrame from rfl,
      Manifold.FlatTorus.frameVolume_torusFrame_eq_haar]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [Fin.sum_univ_three, direction, Quaternion.inner_def, imUnit_re, imUnit_imI, imUnit_imJ,
      imUnit_imK, mul_comm]
  · rw [integral_haar_eq_boxIntegral 0 hf, boxIntegral]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h0 : ∀ u v, g (proj (0 + boxPoint 0 t u v)) = c t := fun u v => by
      rw [hgc, zero_add, (boxPoint_apply 0 t u v).1]
    simp only [h0, intervalIntegral.integral_const_mul, sliceMean]

/-- **Common base points do not suffice.**  There are two families of loops, smooth, closed and
immersed, that share their base points, and a connection at which the mean of the real part of the
product of their holonomies has no continuous gradient, whatever the density. -/
theorem exists_loops_without_gradient :
    ∃ q : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) → FlatTorus 3,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q j)) ∧
      (∀ j y, Function.Periodic (fun τ => q j (τ, y)) (2 * Real.pi)) ∧
      (∀ j p, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (q j) p)) ∧
      (∀ j j' y, q j (0, y) = q j' (0, y)) ∧
      ∃ A, IsConnection A ∧ ∀ μ : EuclideanSpace ℝ (Fin 2) → ℝ, ∫ y, μ y = 1 →
        ∀ ν : Form (FlatTorus 3), (∀ a, Continuous (ν a)) → ∃ b, IsConnection b ∧
          ¬ HasDerivAt (fun s : ℝ => ∫ y, (holonomy torusModel (A + s • b) (fun τ => q 0 (τ, y)) *
            holonomy torusModel (A + s • b) fun τ => q 1 (τ, y)).re * μ y)
              (l2Inner torusModel ν b) 0 := by
  refine ⟨loops, contMDiff_loops, periodic_loops, injective_mfderiv_loops, loops_zero, connection,
    isConnection_connection, fun μ hμ ν hν => ?_⟩
  by_contra! hall
  have hS := continuous_sliceMean (hν 1)
  have key : ∀ {g : FlatTorus 3 → ℝ} {c : ℝ → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g → Continuous c →
      (∀ z, g (proj z) = c (z 0)) →
        ∫ t in (0 : ℝ)..1, c t * (sliceMean ν t - Real.cos (Real.pi * t)) = 0 :=
    fun {g c} hg hc hgc => by
    have h := (hall _ (isConnection_direction hg)).unique (hasDerivAt_value hg hgc hμ)
    rw [l2Inner_direction (hν 1) hg.continuous hgc] at h
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub, h, sub_self]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hH : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → sliceMean ν t - Real.cos (Real.pi * t) = 0 :=
    eq_zero_of_forall_integral (H := fun t => sliceMean ν t - Real.cos (Real.pi * t)) (by fun_prop)
      (fun n => key (Manifold.FlatTorus.contMDiff_re_torusPhase (Pi.single 0 n)) (by fun_prop)
        fun z => by rw [torusPhase_single_zero_proj, Complex.exp_ofReal_mul_I_re])
      fun n => key (Manifold.FlatTorus.contMDiff_im_torusPhase (Pi.single 0 n)) (by fun_prop)
        fun z => by rw [torusPhase_single_zero_proj, Complex.exp_ofReal_mul_I_im]
  have h0 := hH (left_mem_Icc.2 zero_le_one)
  have h1 := hH (right_mem_Icc.2 zero_le_one)
  rw [mul_zero, Real.cos_zero] at h0
  rw [mul_one, Real.cos_pi, sliceMean_one] at h1
  linarith

end Checks.CylinderBase
