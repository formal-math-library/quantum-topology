/-
Gauge transformations of the bundle of units over the torus.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.ChernSimons.UnitsTorus
import Canon.Lemmas.Gauge.TrivialUnitsBundle
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gauge transformations of the product of the torus with the units

The gauge transformations of `T² × Rˣ` are left multiplications by functions to the units. For
the real numbers those that fix the product connection are the constants, which fix every
connection, and `dx` is not gauge equivalent to zero; for the quaternions a constant outside the
centre fixes the product connection.

## Main results

* `ChernSimons.UnitsGauge.hasDerivAt_of_isPullback`
* `ChernSimons.UnitsGauge.isPullback_zero_iff`
* `ChernSimons.UnitsGauge.not_isPullback_dx`
* `ChernSimons.UnitsGauge.eq_of_isPullback_central`
* `ChernSimons.UnitsGauge.exists_noncentral_fixing`
* `ChernSimons.UnitsGauge.exists_varying_pullback`
-/

open Bundle MulOpposite Set
open Manifold (FlatTorus)
open ChernSimons.UnitsTorus
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace ChernSimons.UnitsGauge

attribute [local instance] PrincipalBundle.rightMulAction

variable (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The product of the torus with the units, as a bundle over a surface. -/
@[reducible] def torusUnits : SurfaceBundle 𝓘(ℝ, R) Rˣ :=
  { surface := ⟨FlatTorus 2, FlatTorus.orientation 2⟩
    EQ := Plane × R
    HQ := ModelProd Plane R
    IQ := (𝓡 2).prod 𝓘(ℝ, R)
    bundle := product R
    isSmooth := isSmooth_product R }

variable {R}

/-- The connection of a smooth potential. -/
abbrev ofPotential (A : FlatTorus 2 → Plane →L[ℝ] R)
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A) : (torusUnits R).Connection :=
  ⟨form A, isConnection_form hA⟩

variable (R) in
/-- The product connection. -/
abbrev zero : (torusUnits R).Connection := ofPotential (fun _ => 0) contMDiff_const

/-- The connection `dx`. -/
abbrev dx : (torusUnits ℝ).Connection :=
  ofPotential (fun _ => (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)) contMDiff_const

/-- The multiplier of a gauge transformation along the plane. -/
def multiplier (φ : (torusUnits R).Gauge) (z : Plane) : R :=
  ((φ.toDiffeomorph ((FlatTorus.proj z, 1) : (product R).E)).2 : R)

/-- If `A = φ^*0` then the multiplier `u` of `φ` has the derivative `u A`. -/
theorem hasDerivAt_of_isPullback {φ : (torusUnits R).Gauge}
    {A : FlatTorus 2 → Plane →L[ℝ] R} {hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A}
    (h : (torusUnits R).IsPullback φ (ofPotential A hA) (zero R)) (z e : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => multiplier φ (z + s • e))
      (multiplier φ (z + t • e) * A (FlatTorus.proj (z + t • e)) e) t := by
  let p : (product R).E := (FlatTorus.proj (z + t • e), 1)
  let J := (𝓡 2).prod 𝓘(ℝ, R)
  let M : Plane × R →L[ℝ] Plane × R := mfderiv J J φ.toDiffeomorph p
  let d : R := (M (e, 0)).2
  have hl : HasFDerivAt (fun s : ℝ => z + s • e) ((ContinuousLinearMap.id ℝ ℝ).smulRight e) t :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight e).hasFDerivAt.const_add z
  have hπ : HasMFDerivAt (𝓡 2) (𝓡 2) FlatTorus.proj (z + t • e)
      (ContinuousLinearMap.id ℝ Plane) :=
    ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).hasMFDerivAt.congr_mfderiv
      (FlatTorus.mfderiv_proj _)
  have hs := (hπ.comp t hl.hasMFDerivAt).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, R)) (1 : Rˣ) t)
  have hφ := (φ.toDiffeomorph.contMDiff.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have hc := (Units.hasMFDerivAt_val (𝕜 := ℝ) (φ.toDiffeomorph p).2).comp t
    ((hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, R)) (φ.toDiffeomorph p)).comp t (hφ.comp t hs))
  let l : ℝ →L[ℝ] Plane × R := ((ContinuousLinearMap.id ℝ ℝ).smulRight e).prod 0
  have h2 : HasFDerivAt (fun s : ℝ => multiplier φ (z + s • e))
      ((ContinuousLinearMap.snd ℝ Plane R).comp (M.comp l)) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hc.congr_mfderiv rfl)
  refine h2.hasDerivAt.congr_deriv ?_
  have h1 : @id R (form A p ((e, 0) : Plane × R)) =
      @id R (form (fun _ => 0) (φ.toDiffeomorph p) (M (e, 0))) :=
    congrArg (fun L => @id R (L ((e, 0) : Plane × R))) (congrFun h p)
  have h3 := (form_apply A p ((e, 0) : Plane × R)).symm.trans
    (h1.trans (form_apply _ (φ.toDiffeomorph p) (M (e, 0))))
  simp only [p, inv_one, Units.val_one, mul_zero, zero_add, one_mul, mul_one,
    zero_apply, zero_mul, add_zero] at h3
  show (M (l 1)).2 = _
  rw [show l 1 = (e, 0) by simp [l], multiplier]
  exact ((congrArg ((φ.toDiffeomorph p).2.val * ·) h3).trans (Units.mul_inv_cancel_left _ _)).symm

/-- A gauge transformation is determined by its multiplier. -/
theorem apply_eq_multiplier (φ : (torusUnits R).Gauge) (z : Plane) (g : Rˣ) :
    ((φ.toDiffeomorph ((FlatTorus.proj z, g) : (product R).E)).2 : R) = multiplier φ z * g := by
  have h := φ.map_smul g ((FlatTorus.proj z, 1) : (product R).E)
  rw [show op g • ((FlatTorus.proj z, 1) : (product R).E) = (FlatTorus.proj z, g) from
    Prod.ext rfl (one_mul g)] at h
  rw [h]
  rfl

/-- The torus is connected. -/
theorem preconnectedSpace_torus : PreconnectedSpace (FlatTorus 2) :=
  (FlatTorus.proj_surjective.pathConnectedSpace FlatTorus.continuous_proj :
    PathConnectedSpace (FlatTorus 2)).connectedSpace.toPreconnectedSpace

/-- A locally constant central gauge transformation of real units fixes every connection. -/
theorem eq_of_isPullback_central {φ : (torusUnits ℝ).Gauge}
    (hφ : (torusUnits ℝ).IsLocallyConstantCentral φ) (A : (torusUnits ℝ).Connection) :
    (torusUnits ℝ).IsPullback φ A A := by
  obtain ⟨c, -, hc⟩ := hφ
  have := preconnectedSpace_torus
  obtain ⟨g, hg⟩ : ∃ g, ∀ x, c x = g :=
    ⟨_, fun x => c.isLocallyConstant.apply_eq_of_preconnectedSpace x (FlatTorus.proj 0)⟩
  have e : (φ.toDiffeomorph : (product ℝ).E → (product ℝ).E) = fun q => op g • q :=
    funext fun q => (hc q).trans (congrArg (fun k => op k • q) (hg _))
  funext q
  refine ContinuousLinearMap.ext fun v => ?_
  show A.1 q v = A.1 (φ.toDiffeomorph q)
    (mfderiv (torusUnits ℝ).IQ (torusUnits ℝ).IQ φ.toDiffeomorph q v)
  rw [e]
  refine Eq.symm ((A.2.equivariant g q v).trans ?_)
  refine (LieGroup.adjoint_units_apply g⁻¹ _).trans ?_
  show ((g⁻¹ : ℝˣ) : ℝ) * @id ℝ (A.1 q v) * (((g⁻¹)⁻¹ : ℝˣ) : ℝ) = @id ℝ (A.1 q v)
  simp
  field_simp

/-- A gauge transformation of real units fixes the product connection exactly when it is a
locally constant central one: the stabiliser is as small as it can be. -/
theorem isPullback_zero_iff (φ : (torusUnits ℝ).Gauge) :
    (torusUnits ℝ).IsPullback φ (zero ℝ) (zero ℝ) ↔
      (torusUnits ℝ).IsLocallyConstantCentral φ := by
  constructor
  · intro h
    have hc : ∀ z, multiplier φ z = multiplier φ 0 := fun z => by
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => multiplier φ (0 + s • z)) 0 t := fun t =>
        (hasDerivAt_of_isPullback h 0 z t).congr_deriv (by simp)
      simpa using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) 1 0
    refine ⟨LocallyConstant.const _ (φ.toDiffeomorph ((FlatTorus.proj 0, 1) : (product ℝ).E)).2,
      fun _ => Subgroup.mem_center_iff.2 fun g => mul_comm _ _, fun q => ?_⟩
    obtain ⟨x, g⟩ := q
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
    refine Prod.ext (φ.proj_apply _) (Units.ext ?_)
    rw [apply_eq_multiplier, hc]
    exact mul_comm _ _
  · exact fun h => eq_of_isPullback_central h (zero ℝ)

/-- The connection `dx` is no transform of the product connection. -/
theorem not_isPullback_dx (φ : (torusUnits ℝ).Gauge) :
    ¬ (torusUnits ℝ).IsPullback φ dx (zero ℝ) := fun h => by
  let e : Plane := EuclideanSpace.single 0 1
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => multiplier φ (0 + s • e) * Real.exp (-s)) 0 t :=
    fun t => ((hasDerivAt_of_isPullback h 0 e t).mul ((hasDerivAt_id t).neg.exp)).congr_deriv
      (by simp [e])
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  have hp : multiplier φ (0 + (1 : ℝ) • e) = multiplier φ (0 + (0 : ℝ) • e) := by
    rw [multiplier, multiplier, FlatTorus.proj_eq_proj_iff.2 fun i => ?_]
    fin_cases i
    · exact ⟨-1, by simp [e]⟩
    · exact ⟨0, by simp [e]⟩
  rw [hp] at hc
  have h0 : multiplier φ (0 + (0 : ℝ) • e) ≠ 0 := Units.ne_zero _
  have h1 := mul_left_cancel₀ h0 hc
  simp at h1

/-- Left multiplication by a function to the units. -/
def leftMul (h : FlatTorus 2 → Rˣ) (hh : ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ h) : (torusUnits R).Gauge where
  toDiffeomorph :=
    { toFun := fun q => (q.1, h q.1 * q.2)
      invFun := fun q => (q.1, (h q.1)⁻¹ * q.2)
      left_inv := fun _ => Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv := fun _ => Prod.ext rfl (mul_inv_cancel_left _ _)
      contMDiff_toFun := contMDiff_fst.prodMk ((hh.comp contMDiff_fst).mul contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk ((hh.comp contMDiff_fst).inv.mul contMDiff_snd) }
  proj_apply _ := rfl
  map_smul g q := Prod.ext rfl (mul_assoc (h q.1) q.2 g).symm

/-- With quaternion units a constant outside the centre fixes the product connection. -/
theorem exists_noncentral_fixing :
    ∃ φ : (torusUnits ℍ[ℝ]).Gauge,
      (torusUnits ℍ[ℝ]).IsPullback φ (zero ℍ[ℝ]) (zero ℍ[ℝ]) ∧
        ¬ (torusUnits ℍ[ℝ]).IsLocallyConstantCentral φ := by
  let c : ℍ[ℝ]ˣ := Units.mk0 (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) fun h => by
    simpa using congrArg QuaternionAlgebra.imI h
  refine ⟨leftMul (fun _ => c) contMDiff_const, funext fun q => ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    have h1 := (Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) c 1 q.2).comp q
      (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℍ[ℝ])) q)
    show @id ℍ[ℝ] (form (fun _ => 0) q v) =
      @id ℍ[ℝ] (form (fun _ => 0) ((q.1, c * q.2) : (product ℍ[ℝ]).E)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℍ[ℝ])) ((𝓡 2).prod 𝓘(ℝ, ℍ[ℝ]))
          (fun p : (product ℍ[ℝ]).E => ((p.1, c * p.2) : (product ℍ[ℝ]).E)) q v))
    rw [show (fun p : (product ℍ[ℝ]).E => ((p.1, c * p.2) : (product ℍ[ℝ]).E)) =
      fun p => (p.1, c * p.2 * 1) from funext fun p => Prod.ext rfl (mul_one _).symm]
    erw [((hasMFDerivAt_fst q).prodMk h1).mfderiv]
    let x : Plane × ℍ[ℝ] := v
    show ((q.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * x.2 + ((q.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * (0 * (q.2 : ℍ[ℝ])) =
      (((c * q.2)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * ((c : ℍ[ℝ]) * (x.2 * ((1 : ℍ[ℝ]ˣ) : ℍ[ℝ]))) +
        (((c * q.2)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * (0 * ((c * q.2 : ℍ[ℝ]ˣ) : ℍ[ℝ]))
    simp [mul_assoc]
  · rintro ⟨d, hd, hall⟩
    have h1 : c * 1 = (1 : ℍ[ℝ]ˣ) * d (FlatTorus.proj 0) :=
      congrArg Prod.snd (hall ((FlatTorus.proj 0, 1) : (product ℍ[ℝ]).E))
    rw [mul_one, one_mul] at h1
    let j : ℍ[ℝ]ˣ := Units.mk0 (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) fun h => by
      simpa using congrArg QuaternionAlgebra.imJ h
    have h2 := congrArg (fun u : ℍ[ℝ]ˣ => (u : ℍ[ℝ]).imK)
      (Subgroup.mem_center_iff.1 (h1 ▸ hd (FlatTorus.proj 0)) j)
    change ((⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩).imK =
      ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩).imK at h2
    simp at h2
    norm_num at h2

/-- For the real units a gauge transformation that varies takes the product connection to a
different connection. -/
theorem exists_varying_pullback :
    ∃ (φ : (torusUnits ℝ).Gauge) (A : (torusUnits ℝ).Connection),
      (torusUnits ℝ).IsPullback φ A (zero ℝ) ∧ A ≠ zero ℝ := by
  let u : FlatTorus 2 → ℝˣ := fun x => Units.mk0 (Real.exp (wave x)) (Real.exp_ne_zero _)
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      (Real.contDiff_exp.contMDiff.comp contMDiff_wave)
  let φ := leftMul u hu
  refine ⟨φ, ⟨φ.pullback 𝓘(ℝ, ℝ) (zero ℝ).1, PrincipalBundle.isConnection_comp_mfderiv
    (isSmooth_product ℝ) φ.toDiffeomorph.contMDiff φ.map_smul (zero ℝ).2⟩, rfl, fun h => ?_⟩
  obtain ⟨c, -, hc⟩ := (isPullback_zero_iff φ).1 (congrArg Subtype.val h).symm
  have := preconnectedSpace_torus
  have e : ∀ x, Real.exp (wave x) = (c (FlatTorus.proj 0) : ℝ) := fun x => by
    have h1 : u x * 1 = (1 : ℝˣ) * c x := congrArg Prod.snd (hc ((x, 1) : (product ℝ).E))
    have hx : c x = c (FlatTorus.proj 0) :=
      c.isLocallyConstant.apply_eq_of_preconnectedSpace x (FlatTorus.proj 0)
    rw [hx] at h1
    simpa [u] using congrArg Units.val h1
  have h1 := Real.exp_injective ((e (FlatTorus.proj (EuclideanSpace.single 0 (1 / 4)))).trans
    (e (FlatTorus.proj 0)).symm)
  rw [wave_proj, wave_proj] at h1
  simp at h1
  rw [show 2 * Real.pi * (4 : ℝ)⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two] at h1
  exact one_ne_zero h1

end ChernSimons.UnitsGauge
