import Canon.Analysis.Complex.WorldsheetDerivative
import Canon.Lemmas.Analysis.WorldsheetCoordinate
import Canon.Algebra.Vertex.Conformal.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the complex coordinates of a flat worldsheet

* The coordinates: `(z, z̄) = (1, 1)` at `(1, 0)` and `(i, -i)` at `(0, 1)`; `z̄` is the complex
  conjugate of `z`; `z z̄ = (σ¹)² + (σ²)²`; `z` is a bijection from the worldsheet to `ℂ`; the
  pair is the restriction to real arguments of `Worldsheet.complexCoordinates`, which at
  `σ² = iσ⁰` gives the light-cone coordinates `σ¹ - σ⁰`, `σ¹ + σ⁰`.
* `∂ + ∂̄ = ∂₁` and `i(∂ - ∂̄) = ∂₂`; the coefficients of `∂` and `∂̄` in terms of `∂₁`, `∂₂`
  are the vectors `Worldsheet.partialZ` and `Worldsheet.partialZbar`.
* `∂z = 1`, `∂̄z = 0`, `∂z̄ = 0`, `∂̄z̄ = 1` for `z = σ¹ + iσ²` and `z̄ = σ¹ - iσ²`.
* `∂̄` of the complex conjugate of a field is the complex conjugate of `∂` of the field.
* The Cauchy–Riemann equations: a field is differentiable with `∂̄f = 0` at a point exactly when,
  as a function of `z`, it is complex differentiable there; a field is holomorphic on the whole
  worldsheet exactly when it is a complex differentiable function of `z` alone, and then `∂` of
  it is the complex derivative.
* `z` and `z²` are holomorphic and `z̄` is nowhere holomorphic; `z̄` is antiholomorphic and `z` is
  nowhere antiholomorphic; a field is antiholomorphic exactly when its complex conjugate is
  holomorphic; a field that is not continuous is neither.
-/

namespace Worldsheet

section EuclideanCoordinates

/-- At the point `(σ¹, σ²) = (1, 0)` the coordinates are `z = 1` and `z̄ = 1`. -/
theorem euclideanCoordinates_single_zero :
    euclideanCoordinates (Pi.single 0 1) = (1, 1) := by
  simp [euclideanCoordinates]

/-- At the point `(σ¹, σ²) = (0, 1)` the coordinates are `z = i` and `z̄ = -i`. -/
theorem euclideanCoordinates_single_one :
    euclideanCoordinates (Pi.single 1 1) = (Complex.I, -Complex.I) := by
  simp [euclideanCoordinates]

/-- `z̄` is the complex conjugate of `z`. -/
theorem euclideanCoordinates_snd (σ : Fin 2 → ℝ) :
    (euclideanCoordinates σ).2 = (starRingEnd ℂ) (euclideanCoordinates σ).1 := by
  simp [euclideanCoordinates, sub_eq_add_neg]

/-- `z z̄ = (σ¹)² + (σ²)²`: the flat metric is `ds² = dz dz̄`. -/
theorem euclideanCoordinates_fst_mul_snd (σ : Fin 2 → ℝ) :
    (euclideanCoordinates σ).1 * (euclideanCoordinates σ).2 =
      ((σ 0 ^ 2 + σ 1 ^ 2 : ℝ) : ℂ) := by
  simp only [euclideanCoordinates, Complex.ofReal_add, Complex.ofReal_pow]
  linear_combination (-((σ 1 : ℝ) : ℂ) ^ 2) * Complex.I_mul_I

/-- The coordinate `z` is a bijection from the worldsheet to the complex numbers. -/
theorem bijective_euclideanCoordinates_fst :
    Function.Bijective fun σ : Fin 2 → ℝ => (euclideanCoordinates σ).1 := by
  have h : (fun σ : Fin 2 → ℝ => (euclideanCoordinates σ).1) = WorldsheetCoordinate.equiv :=
    funext fun σ => (WorldsheetCoordinate.equiv_apply σ).symm
  rw [h]
  exact WorldsheetCoordinate.equiv.bijective

end EuclideanCoordinates

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `∂ + ∂̄ = ∂₁`. -/
theorem wirtingerDeriv_add_wirtingerDerivConj (f : (Fin 2 → ℝ) → E) (σ : Fin 2 → ℝ) :
    wirtingerDeriv f σ + wirtingerDerivConj f σ = fderiv ℝ f σ (Pi.single 0 1) := by
  have h : ∀ a b : E,
      (1 / 2 : ℂ) • (a - Complex.I • b) + (1 / 2 : ℂ) • (a + Complex.I • b) = a := by
    intro a b
    module
  exact h _ _

/-- `i(∂ - ∂̄) = ∂₂`. -/
theorem smul_wirtingerDeriv_sub_wirtingerDerivConj (f : (Fin 2 → ℝ) → E) (σ : Fin 2 → ℝ) :
    Complex.I • (wirtingerDeriv f σ - wirtingerDerivConj f σ) = fderiv ℝ f σ (Pi.single 1 1) := by
  have h : ∀ a b : E, Complex.I •
      ((1 / 2 : ℂ) • (a - Complex.I • b) - (1 / 2 : ℂ) • (a + Complex.I • b)) = b := by
    intro a b
    have e : (1 / 2 : ℂ) • (a - Complex.I • b) - (1 / 2 : ℂ) • (a + Complex.I • b) =
        (-Complex.I) • b := by
      module
    rw [e, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  exact h _ _

/-- The Cauchy–Riemann equations: `f` is differentiable at `σ` with `∂̄f = 0` there exactly
when `f`, as a function of the complex coordinate `z = σ¹ + iσ²`, is complex differentiable at
the corresponding point. -/
theorem differentiableAt_and_wirtingerDerivConj_eq_zero_iff (f : (Fin 2 → ℝ) → E) (σ : Fin 2 → ℝ) :
    DifferentiableAt ℝ f σ ∧ wirtingerDerivConj f σ = 0 ↔
      DifferentiableAt ℂ (fun w : ℂ => f ![w.re, w.im])
        (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ)) := by
  rw [differentiableAt_complex_iff_differentiableAt_real,
    WorldsheetCoordinate.differentiableAt_comp_symm_iff,
    WorldsheetCoordinate.fderiv_comp_symm_one, WorldsheetCoordinate.fderiv_comp_symm_I]
  have h : ∀ a b : E, (1 / 2 : ℂ) • (a + Complex.I • b) = 0 ↔ b = Complex.I • a := by
    intro a b
    constructor
    · intro h0
      have h1 : a + Complex.I • b = 0 := by
        have := congrArg (fun v : E => (2 : ℂ) • v) h0
        simpa [smul_smul] using this
      have h2 : a = -(Complex.I • b) := eq_neg_of_add_eq_zero_left h1
      rw [h2, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
    · intro hb
      rw [hb, smul_smul, Complex.I_mul_I, neg_smul, one_smul, add_neg_cancel, smul_zero]
  exact and_congr_right fun _ => h _ _

/-- A field is holomorphic on the whole worldsheet exactly when it is a complex differentiable
function of the coordinate `z = σ¹ + iσ²` alone. -/
theorem holomorphicOn_univ_iff (f : (Fin 2 → ℝ) → E) :
    HolomorphicOn f Set.univ ↔ ∃ F : ℂ → E, Differentiable ℂ F ∧
      ∀ σ : Fin 2 → ℝ, f σ = F (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ)) := by
  have hre : ∀ σ : Fin 2 → ℝ, ![(((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ)).re,
      (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ)).im] = σ := by
    intro σ
    funext i
    fin_cases i <;> simp
  have him : ∀ w : ℂ, (((![w.re, w.im] : Fin 2 → ℝ) 0 : ℝ) : ℂ) +
      Complex.I * (((![w.re, w.im] : Fin 2 → ℝ) 1 : ℝ) : ℂ) = w := by
    intro w
    rw [mul_comm]
    exact Complex.re_add_im w
  constructor
  · intro h
    refine ⟨fun w : ℂ => f ![w.re, w.im], fun w => ?_, fun σ => (congrArg f (hre σ)).symm⟩
    have := (differentiableAt_and_wirtingerDerivConj_eq_zero_iff f ![w.re, w.im]).mp
      (h _ (Set.mem_univ _))
    rwa [him] at this
  · rintro ⟨F, hF, hf⟩ σ -
    refine (differentiableAt_and_wirtingerDerivConj_eq_zero_iff f σ).mpr ?_
    have e : (fun w : ℂ => f ![w.re, w.im]) = F := by
      funext w
      rw [hf, him]
    rw [e]
    exact hF _

end General

section Coordinates

/-- `∂z = 1`. -/
theorem wirtingerDeriv_coordZ (σ : Fin 2 → ℝ) :
    wirtingerDeriv (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ)) σ = 1 := by
  rw [wirtingerDeriv, WorldsheetCoordinate.fderiv_z_single_zero,
    WorldsheetCoordinate.fderiv_z_single_one, smul_eq_mul, smul_eq_mul, Complex.I_mul_I]
  norm_num

/-- `∂̄z = 0`. -/
theorem wirtingerDerivConj_coordZ (σ : Fin 2 → ℝ) :
    wirtingerDerivConj (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ)) σ =
      0 := by
  rw [wirtingerDerivConj, WorldsheetCoordinate.fderiv_z_single_zero,
    WorldsheetCoordinate.fderiv_z_single_one, smul_eq_mul, smul_eq_mul, Complex.I_mul_I]
  norm_num

/-- `∂z̄ = 0`. -/
theorem wirtingerDeriv_coordZbar (σ : Fin 2 → ℝ) :
    wirtingerDeriv (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) - Complex.I * ((τ 1 : ℝ) : ℂ)) σ = 0 := by
  rw [wirtingerDeriv, WorldsheetCoordinate.fderiv_zbar_single_zero,
    WorldsheetCoordinate.fderiv_zbar_single_one, smul_eq_mul, smul_eq_mul, mul_neg,
    Complex.I_mul_I]
  norm_num

/-- `∂̄z̄ = 1`. -/
theorem wirtingerDerivConj_coordZbar (σ : Fin 2 → ℝ) :
    wirtingerDerivConj (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) - Complex.I * ((τ 1 : ℝ) : ℂ)) σ =
      1 := by
  rw [wirtingerDerivConj, WorldsheetCoordinate.fderiv_zbar_single_zero,
    WorldsheetCoordinate.fderiv_zbar_single_one, smul_eq_mul, smul_eq_mul, mul_neg,
    Complex.I_mul_I]
  norm_num

/-- The coordinate `z` is holomorphic on the whole worldsheet. -/
theorem holomorphicOn_coordZ :
    HolomorphicOn (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ))
      Set.univ :=
  fun σ _ => ⟨(WorldsheetCoordinate.hasFDerivAt_z σ).differentiableAt, wirtingerDerivConj_coordZ σ⟩

/-- The coordinate `z̄` is antiholomorphic on the whole worldsheet. -/
theorem antiholomorphicOn_coordZbar :
    AntiholomorphicOn (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) - Complex.I * ((τ 1 : ℝ) : ℂ))
      Set.univ :=
  fun σ _ =>
    ⟨(WorldsheetCoordinate.hasFDerivAt_zbar σ).differentiableAt, wirtingerDeriv_coordZbar σ⟩

/-- The coordinate `z̄` is not holomorphic at any point. -/
theorem not_holomorphicOn_coordZbar (σ : Fin 2 → ℝ) :
    ¬HolomorphicOn (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) - Complex.I * ((τ 1 : ℝ) : ℂ))
      {σ} := by
  intro h
  have h1 := (h σ rfl).2
  rw [wirtingerDerivConj_coordZbar] at h1
  exact one_ne_zero h1

/-- The coordinate `z` is not antiholomorphic at any point. -/
theorem not_antiholomorphicOn_coordZ (σ : Fin 2 → ℝ) :
    ¬AntiholomorphicOn (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ))
      {σ} := by
  intro h
  have h1 := (h σ rfl).2
  rw [wirtingerDeriv_coordZ] at h1
  exact one_ne_zero h1

/-- `∂z = 1` and `∂̄z = 0` for the coordinate `z` of `Worldsheet.euclideanCoordinates`. -/
theorem wirtingerDeriv_euclideanCoordinates_fst (σ : Fin 2 → ℝ) :
    wirtingerDeriv (fun τ => (euclideanCoordinates τ).1) σ = 1 ∧
      wirtingerDerivConj (fun τ => (euclideanCoordinates τ).1) σ = 0 :=
  ⟨wirtingerDeriv_coordZ σ, wirtingerDerivConj_coordZ σ⟩

/-- `∂z̄ = 0` and `∂̄z̄ = 1` for the coordinate `z̄` of `Worldsheet.euclideanCoordinates`. -/
theorem wirtingerDeriv_euclideanCoordinates_snd (σ : Fin 2 → ℝ) :
    wirtingerDeriv (fun τ => (euclideanCoordinates τ).2) σ = 0 ∧
      wirtingerDerivConj (fun τ => (euclideanCoordinates τ).2) σ = 1 :=
  ⟨wirtingerDeriv_coordZbar σ, wirtingerDerivConj_coordZbar σ⟩

/-- The coordinate `z` of `Worldsheet.euclideanCoordinates` is holomorphic on the whole
worldsheet and nowhere antiholomorphic; the coordinate `z̄` is antiholomorphic on the whole
worldsheet and nowhere holomorphic. -/
theorem holomorphicOn_euclideanCoordinates_fst (σ : Fin 2 → ℝ) :
    HolomorphicOn (fun τ => (euclideanCoordinates τ).1) Set.univ ∧
      ¬AntiholomorphicOn (fun τ => (euclideanCoordinates τ).1) {σ} ∧
      AntiholomorphicOn (fun τ => (euclideanCoordinates τ).2) Set.univ ∧
      ¬HolomorphicOn (fun τ => (euclideanCoordinates τ).2) {σ} :=
  ⟨holomorphicOn_coordZ, not_antiholomorphicOn_coordZ σ, antiholomorphicOn_coordZbar,
    not_holomorphicOn_coordZbar σ⟩

/-- The field `z²` is holomorphic on the whole worldsheet. -/
theorem holomorphicOn_coordZ_sq :
    HolomorphicOn
      (fun τ : Fin 2 → ℝ => (((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ)) ^ 2) Set.univ :=
  (holomorphicOn_univ_iff _).mpr ⟨fun w => w ^ 2, differentiable_pow 2, fun _ => rfl⟩

/-- For a complex differentiable function `F` of `z`, the derivative `∂` of the field `F(z)` is
the complex derivative of `F`. -/
theorem wirtingerDeriv_comp_coordZ (F : ℂ → ℂ) (σ : Fin 2 → ℝ)
    (hF : DifferentiableAt ℂ F (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ))) :
    wirtingerDeriv (fun τ : Fin 2 → ℝ => F (((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ))) σ =
      deriv F (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ)) := by
  have h1 : HasFDerivAt (fun τ : Fin 2 → ℝ => F (((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ)))
      (((fderiv ℂ F (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ))).restrictScalars ℝ).comp
        (WorldsheetCoordinate.equiv : (Fin 2 → ℝ) →L[ℝ] ℂ)) σ :=
    (hF.hasFDerivAt.restrictScalars ℝ).comp σ (WorldsheetCoordinate.hasFDerivAt_z σ)
  rw [wirtingerDeriv, h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WorldsheetCoordinate.equiv_single_zero, WorldsheetCoordinate.equiv_single_one,
    ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
  linear_combination (-(1 / 2 : ℂ) * deriv F (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ))) *
    Complex.I_mul_I

/-- `∂̄` of the complex conjugate of a field is the complex conjugate of `∂` of the field. -/
theorem wirtingerDerivConj_conj (f : (Fin 2 → ℝ) → ℂ) (σ : Fin 2 → ℝ) :
    wirtingerDerivConj (fun τ => (starRingEnd ℂ) (f τ)) σ =
      (starRingEnd ℂ) (wirtingerDeriv f σ) := by
  have h1 : fderiv ℝ (fun τ => (starRingEnd ℂ) (f τ)) σ =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f σ) :=
    Complex.conjCLE.comp_fderiv
  rw [wirtingerDerivConj, wirtingerDeriv, h1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul, map_mul, map_sub, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring

/-- A complex field is antiholomorphic on a region exactly when its complex conjugate is
holomorphic there. -/
theorem antiholomorphicOn_iff_conj (f : (Fin 2 → ℝ) → ℂ) (U : Set (Fin 2 → ℝ)) :
    AntiholomorphicOn f U ↔ HolomorphicOn (fun τ => (starRingEnd ℂ) (f τ)) U := by
  have hd : ∀ σ, DifferentiableAt ℝ (fun τ => (starRingEnd ℂ) (f τ)) σ ↔
      DifferentiableAt ℝ f σ := fun σ => Complex.conjCLE.comp_differentiableAt_iff
  refine forall₂_congr fun σ _ => ?_
  rw [hd, wirtingerDerivConj_conj, map_eq_zero]

/-- A field that is not continuous at a point is not holomorphic on the worldsheet: here the
field with the value `1` at the origin and `0` elsewhere. -/
theorem not_holomorphicOn_ite :
    ¬HolomorphicOn (fun τ : Fin 2 → ℝ => if τ = 0 then (1 : ℂ) else 0) Set.univ := by
  intro h
  exact WorldsheetCoordinate.not_continuousAt_ite (h 0 (Set.mem_univ _)).1.continuousAt

/-- A field that is not continuous at a point is not antiholomorphic on the worldsheet. -/
theorem not_antiholomorphicOn_ite :
    ¬AntiholomorphicOn (fun τ : Fin 2 → ℝ => if τ = 0 then (1 : ℂ) else 0) Set.univ := by
  intro h
  refine not_holomorphicOn_ite ?_
  have := (antiholomorphicOn_iff_conj _ _).mp h
  have e : (fun τ : Fin 2 → ℝ => (starRingEnd ℂ) (if τ = 0 then (1 : ℂ) else 0)) =
      fun τ : Fin 2 → ℝ => if τ = 0 then (1 : ℂ) else 0 := by
    funext τ
    split_ifs <;> simp
  rwa [e] at this

end Coordinates

end Worldsheet
