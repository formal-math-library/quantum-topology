/-
One-forms on the connections of the real units over the torus, invariant and not invariant under
gauge transformations.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.ChernSimons.PhaseTransport
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.ChernSimons.UnitsTorusGauge
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Loop integrals of connections of the real units over the torus

For a connection `A` of the product of the torus with `ℝˣ` let `A_i` be its value at a coordinate
vector along the section at one. A gauge transformation with multiplier `u` adds `∂_i u / u` to
`A_i`, so the integrals of `A_i` over the coordinate loops are invariant, as is the one-form
`(∫ A₀) d(∫ A₁)`; the one-form `A₀(0) dA₁(0)` is not.

## Main definitions

* `ChernSimons.UnitsGauge.loopForm`: the invariant one-form.
* `ChernSimons.UnitsGauge.pointForm`: the one-form at a point.

## Main results

* `ChernSimons.UnitsGauge.coeff_of_isPullback`: the gauge law.
* `ChernSimons.UnitsGauge.loopForm_of_isPullback`: invariance.
-/

open Bundle MulOpposite Set
open Manifold (FlatTorus)
open ChernSimons.UnitsTorus
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.UnitsGauge

attribute [local instance] PrincipalBundle.rightMulAction

/-- The section at one, on the plane. -/
def unitSection (z : Plane) : (torusUnits ℝ).bundle.E :=
  (FlatTorus.proj z, 1)

/-- The section is smooth. -/
theorem contMDiff_unitSection : ContMDiff (𝓡 2) (torusUnits ℝ).IQ ∞ unitSection :=
  (FlatTorus.contMDiff_proj ∞).prodMk contMDiff_const

/-- A coordinate vector along the section at one. -/
def unitVector (i : Fin 2) (z : Plane) : TangentBundle (torusUnits ℝ).IQ (torusUnits ℝ).bundle.E :=
  ⟨unitSection z, ((EuclideanSpace.single i 1, 0) : Plane × ℝ)⟩

/-- The derivative of the section. -/
theorem mfderiv_unitSection (z : Plane) (v : Plane) :
    (mfderiv (𝓡 2) (torusUnits ℝ).IQ unitSection z v : Plane × ℝ) = (v, 0) := by
  have h : mfderiv (𝓡 2) (torusUnits ℝ).IQ unitSection z =
      (mfderiv (𝓡 2) (𝓡 2) FlatTorus.proj z).prod
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun _ : Plane => (1 : ℝˣ)) z) :=
    mfderiv_prodMk ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero)
      mdifferentiableAt_const
  rw [h, FlatTorus.mfderiv_proj, mfderiv_const]
  rfl

/-- The coordinate vectors are smooth in the point. -/
theorem contMDiff_unitVector (i : Fin 2) :
    ContMDiff (𝓡 2) (torusUnits ℝ).IQ.tangent ∞ (unitVector i) := by
  have hsec : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      fun z : Plane => (⟨z, EuclideanSpace.single i 1⟩ : TangentBundle (𝓡 2) Plane) :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨contMDiffOn_id, contMDiffOn_const⟩)
  refine ((contMDiff_unitSection.contMDiff_tangentMap (m := ∞) le_rfl).comp hsec).congr
    fun z => ?_
  exact congrArg (fun u => (⟨unitSection z, u⟩ :
    TangentBundle (torusUnits ℝ).IQ (torusUnits ℝ).bundle.E)) (mfderiv_unitSection z _).symm

/-- The value of a connection at a coordinate vector along the section at one. -/
def coeff (A : (torusUnits ℝ).Connection) (i : Fin 2) (z : Plane) : ℝ :=
  @id ℝ (A.1 (unitVector i z).1 (unitVector i z).2)

/-- The value of a variation at a coordinate vector along the section at one. -/
def varCoeff (i : Fin 2) (z : Plane) : (torusUnits ℝ).Variation →ₗ[ℝ] ℝ where
  toFun a := @id ℝ (a.1 (unitVector i z).1 (unitVector i z).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The multiplier of a gauge transformation along the plane, as a unit. -/
def unitMultiplier (φ : (torusUnits ℝ).Gauge) (z : Plane) : ℝˣ :=
  (φ.toDiffeomorph (unitSection z)).2

/-- The multiplier is smooth. -/
theorem contDiff_unitMultiplier (φ : (torusUnits ℝ).Gauge) :
    ContDiff ℝ ∞ fun z => (unitMultiplier φ z : ℝ) :=
  (Units.contMDiff_val.comp
    (contMDiff_snd.comp (φ.toDiffeomorph.contMDiff.comp contMDiff_unitSection))).contDiff

/-- The logarithmic derivative of the multiplier along a coordinate. -/
def logDerivMultiplier (φ : (torusUnits ℝ).Gauge) (i : Fin 2) (z : Plane) : ℝ :=
  (unitMultiplier φ z : ℝ)⁻¹ *
    fderiv ℝ (fun z => (unitMultiplier φ z : ℝ)) z (EuclideanSpace.single i 1)

/-- The pullback by `φ` adds the logarithmic derivative of its multiplier. -/
theorem coeff_of_isPullback {φ : (torusUnits ℝ).Gauge} {A' A : (torusUnits ℝ).Connection}
    (h : (torusUnits ℝ).IsPullback φ A' A) (i : Fin 2) (z : Plane) :
    coeff A' i z = coeff A i z + logDerivMultiplier φ i z := by
  set e : Plane := EuclideanSpace.single i 1
  have hφ : (φ.toDiffeomorph : (product ℝ).E → (product ℝ).E) ∘ unitSection =
      fun w => op (unitMultiplier φ w) • unitSection w :=
    funext fun w => Prod.ext (φ.proj_apply _) (one_mul _).symm
  have hu : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (unitMultiplier φ) z :=
    ((contMDiff_snd.comp (φ.toDiffeomorph.contMDiff.comp contMDiff_unitSection)).mdifferentiableAt
      (by simp))
  have hs : MDifferentiableAt (𝓡 2) (torusUnits ℝ).IQ unitSection z :=
    contMDiff_unitSection.mdifferentiableAt (by simp)
  have hlaw := PrincipalBundle.IsConnection.apply_mfderiv_smul A.2 hs hu e
  have hchain := mfderiv_comp_apply z
    (φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)) hs e
  rw [hφ] at hchain
  have hd : (@id ℝ (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (unitMultiplier φ) z e)) =
      fderiv ℝ (fun z => (unitMultiplier φ z : ℝ)) z e := by
    have hv := ((Units.hasMFDerivAt_val (𝕜 := ℝ) (unitMultiplier φ z)).comp z
      hu.hasMFDerivAt).mfderiv
    rw [mfderiv_eq_fderiv] at hv
    exact (congrArg (fun T : Plane →L[ℝ] ℝ => T e) hv).symm
  have hA' : coeff A' i z = @id ℝ (A.1 (φ.toDiffeomorph (unitSection z))
      (mfderiv (torusUnits ℝ).IQ (torusUnits ℝ).IQ φ.toDiffeomorph (unitSection z)
        (mfderiv (𝓡 2) (torusUnits ℝ).IQ unitSection z e))) :=
    (congrArg (fun v : Plane × ℝ => @id ℝ (A'.1 (unitSection z) v))
      (mfderiv_unitSection z e).symm).trans
      (congrArg (fun T => @id ℝ (T (mfderiv (𝓡 2) (torusUnits ℝ).IQ unitSection z e)))
        (congrFun h (unitSection z)))
  rw [hA', ← hchain, show φ.toDiffeomorph (unitSection z) =
    op (unitMultiplier φ z) • unitSection z from congrFun hφ z]
  refine hlaw.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (LieGroup.adjoint_units_apply _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun v : Plane × ℝ => @id ℝ (A.1 (unitSection z) v))
      (mfderiv_unitSection z e))
    show ((unitMultiplier φ z)⁻¹ : ℝˣ).val * @id ℝ _ * (((unitMultiplier φ z)⁻¹)⁻¹ : ℝˣ).val =
      @id ℝ _
    rw [inv_inv, mul_right_comm, Units.inv_mul, one_mul]
  · refine (congrArg (fun T : ℝ →L[ℝ] ℝ => T (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (unitMultiplier φ) z e))
      ((Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) (unitMultiplier φ z)⁻¹ 1
        (unitMultiplier φ z)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => (mul_one _).symm)).mfderiv).trans ?_
    show ((unitMultiplier φ z)⁻¹ : ℝˣ).val *
      (@id ℝ (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (unitMultiplier φ) z e) * ((1 : ℝˣ) : ℝ)) = _
    rw [hd, Units.val_one, mul_one, logDerivMultiplier, Units.val_inv_eq_inv_val]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficients of a smooth family are smooth in the parameter and the point together. -/
theorem contDiff_coeff {Γ : V → (torusUnits ℝ).Connection}
    (hΓ : (torusUnits ℝ).IsSmoothFamily Γ) (i : Fin 2) :
    ContDiff ℝ ∞ fun p : V × Plane => coeff (Γ p.1) i p.2 :=
  (ContMDiff.comp hΓ (contDiff_fst.contMDiff.prodMk
    ((contMDiff_unitVector i).comp contDiff_snd.contMDiff))).contDiff

/-- The coefficients of a smooth family of variations are smooth. -/
theorem contDiff_varCoeff {a : V → (torusUnits ℝ).Variation}
    (ha : (torusUnits ℝ).IsSmoothVariationFamily a) (i : Fin 2) :
    ContDiff ℝ ∞ fun p : V × Plane => varCoeff i p.2 (a p.1) :=
  (ContMDiff.comp ha (contDiff_fst.contMDiff.prodMk
    ((contMDiff_unitVector i).comp contDiff_snd.contMDiff))).contDiff

omit [NormedSpace ℝ V] in
/-- Families that differ by a pullback have the same coefficients of variations. -/
theorem varCoeff_of_isPullback [NormedSpace ℝ V] {φ : (torusUnits ℝ).Gauge}
    {Γ' Γ : V → (torusUnits ℝ).Connection} (h : ∀ v, (torusUnits ℝ).IsPullback φ (Γ' v) (Γ v))
    {v u : V} {a' a : (torusUnits ℝ).Variation} (ha' : (torusUnits ℝ).HasVariation Γ' v u a')
    (ha : (torusUnits ℝ).HasVariation Γ v u a) (i : Fin 2) (z : Plane) :
    varCoeff i z a' = varCoeff i z a := by
  have h' : HasDerivAt (fun t : ℝ => coeff (Γ (v + t • u)) i z + logDerivMultiplier φ i z)
      (varCoeff i z a') 0 := by
    have h1 : HasDerivAt (fun t : ℝ => coeff (Γ' (v + t • u)) i z) (varCoeff i z a') 0 :=
      ha' (unitVector i z).1 (unitVector i z).2
    simpa only [coeff_of_isPullback (h _)] using h1
  exact h'.unique ((ha (unitVector i z).1 (unitVector i z).2).add_const _)

/-- The integral of a coefficient over the coordinate loop through zero. -/
def loopIntegral (A : (torusUnits ℝ).Connection) (i : Fin 2) : ℝ :=
  ∫ t in (0 : ℝ)..1, coeff A i (t • EuclideanSpace.single i 1)

/-- The coefficient of a variation along a loop is continuous. -/
theorem continuous_varCoeff_loop (a : (torusUnits ℝ).Variation) (i : Fin 2) :
    Continuous fun t : ℝ => varCoeff i (t • EuclideanSpace.single i 1) a :=
  ((contDiff_varCoeff (V := ℝ) (a := fun _ => a)
    ((SurfaceBundle.variation_contMDiff a).comp contMDiff_snd) i).comp
      (contDiff_const.prodMk (contDiff_id.smul contDiff_const)) (f := fun t : ℝ =>
        ((0 : ℝ), t • (EuclideanSpace.single i 1 : Plane)))).continuous

/-- The derivative of the loop integral. -/
def loopVariation (i : Fin 2) : (torusUnits ℝ).Variation →ₗ[ℝ] ℝ where
  toFun a := ∫ t in (0 : ℝ)..1, varCoeff i (t • EuclideanSpace.single i 1) a
  map_add' a b := by
    simp only [map_add]
    exact intervalIntegral.integral_add ((continuous_varCoeff_loop a i).intervalIntegrable _ _)
      ((continuous_varCoeff_loop b i).intervalIntegrable _ _)
  map_smul' c a := by
    simp only [map_smul, RingHom.id_apply]
    exact intervalIntegral.integral_smul c _

/-- The loop integrals are gauge invariant. -/
theorem loopIntegral_of_isPullback {φ : (torusUnits ℝ).Gauge}
    {A' A : (torusUnits ℝ).Connection} (h : (torusUnits ℝ).IsPullback φ A' A) (i : Fin 2) :
    loopIntegral A' i = loopIntegral A i := by
  set e : Plane := EuclideanSpace.single i 1
  set u : ℝ → ℝ := fun t => (unitMultiplier φ (t • e) : ℝ)
  have hu := contDiff_unitMultiplier φ
  have hne : ∀ t, u t ≠ 0 := fun t => Units.ne_zero _
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.log (u t)) (logDerivMultiplier φ i (t • e)) t :=
    fun t => by
      have hp : HasDerivAt (fun s : ℝ => s • e) e t :=
        ((hasDerivAt_id t).smul_const e).congr_deriv (one_smul _ _)
      have h1 : HasDerivAt u (fderiv ℝ (fun z => (unitMultiplier φ z : ℝ)) (t • e) e) t :=
        ((hu.differentiable (by simp)) (t • e)).hasFDerivAt.comp_hasDerivAt
          (f := fun s : ℝ => s • e) t hp
      exact (h1.log (hne t)).congr_deriv (div_eq_inv_mul _ _)
  have hcont : Continuous fun t : ℝ => logDerivMultiplier φ i (t • e) :=
    ((hu.continuous.comp (continuous_id.smul continuous_const)).inv₀ hne).mul
      (((hu.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const)
  have hA : Continuous fun t : ℝ => coeff A i (t • e) :=
    ((contDiff_coeff (Γ := fun _ : ℝ => A) (A.2.contMDiff.comp contMDiff_snd) i).comp
      (contDiff_const.prodMk (contDiff_id.smul contDiff_const)) (f := fun t : ℝ =>
        ((0 : ℝ), t • e))).continuous
  have hend : u 1 = u 0 := by
    have hp : FlatTorus.proj ((1 : ℝ) • e) = FlatTorus.proj ((0 : ℝ) • e) := by
      rw [FlatTorus.proj_eq_proj_iff]
      intro j
      by_cases hj : j = i
      · exact ⟨-1, by simp [e, hj]⟩
      · exact ⟨0, by simp [e, hj]⟩
    simp only [u, unitMultiplier, unitSection, hp]
  simp only [loopIntegral, coeff_of_isPullback h]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hcont.intervalIntegrable _ _), hend, sub_self, add_zero]

/-- The one-form `(∫ A₀) d(∫ A₁)`. -/
def loopForm (A : (torusUnits ℝ).Connection) : (torusUnits ℝ).Variation →ₗ[ℝ] ℝ :=
  loopIntegral A 0 • loopVariation 1

/-- The loop form is smooth. -/
theorem isSmoothOneForm_loopForm : (torusUnits ℝ).IsSmoothOneForm loopForm :=
  fun V _ _ _ Γ d hΓ hd u => by
    obtain ⟨L, hL, hsm⟩ := SurfaceBundle.exists_hasVariation hΓ
    have e : ∀ v, d v u = L v u := fun v => (hd v u).unique (hL v u)
    simp only [e]
    refine ContDiff.mul (contDiff_intervalIntegral_of_contDiff ?_)
      (contDiff_intervalIntegral_of_contDiff ?_)
    · exact (contDiff_coeff hΓ 0).comp
        (contDiff_fst.prodMk (contDiff_snd.smul contDiff_const))
    · exact (contDiff_varCoeff (hsm u) 1).comp
        (contDiff_fst.prodMk (contDiff_snd.smul contDiff_const))

/-- The loop form is invariant along families that differ by a pullback. -/
theorem loopForm_of_isPullback {φ : (torusUnits ℝ).Gauge}
    {Γ' Γ : V → (torusUnits ℝ).Connection} (h : ∀ v, (torusUnits ℝ).IsPullback φ (Γ' v) (Γ v))
    {v u : V} {a' a : (torusUnits ℝ).Variation} (ha' : (torusUnits ℝ).HasVariation Γ' v u a')
    (ha : (torusUnits ℝ).HasVariation Γ v u a) : loopForm (Γ' v) a' = loopForm (Γ v) a :=
  congrArg₂ (· * ·) (loopIntegral_of_isPullback (h v) 0) (intervalIntegral.integral_congr
    fun _ _ => varCoeff_of_isPullback h ha' ha 1 _)

/-- The one-form `A₀(0) dA₁(0)`. -/
def pointForm (A : (torusUnits ℝ).Connection) : (torusUnits ℝ).Variation →ₗ[ℝ] ℝ :=
  coeff A 0 0 • varCoeff 1 0

/-- The point form is smooth. -/
theorem isSmoothOneForm_pointForm : (torusUnits ℝ).IsSmoothOneForm pointForm :=
  fun V _ _ _ Γ d hΓ hd u => by
    obtain ⟨L, hL, hsm⟩ := SurfaceBundle.exists_hasVariation hΓ
    have e : ∀ v, d v u = L v u := fun v => (hd v u).unique (hL v u)
    simp only [e]
    exact ((contDiff_coeff hΓ 0).comp (contDiff_id.prodMk contDiff_const)).mul
      ((contDiff_varCoeff (hsm u) 1).comp (contDiff_id.prodMk contDiff_const))

end ChernSimons.UnitsGauge

end
