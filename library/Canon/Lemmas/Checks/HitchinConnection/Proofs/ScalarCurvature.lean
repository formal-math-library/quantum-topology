/-
A connection in a Verlinde bundle that is projectively flat and not flat.
-/
import Canon.Lemmas.Checks.Teichmuller.Proofs.TwistFamily
import Canon.Lemmas.QuantisationTheory.HitchinCurvature
import Canon.Lemmas.QuantisationTheory.HitchinSections

/-!
# A scalar curvature other than zero

The squared traces `T` of the generators `aᵢ` and `aⱼ` of a surface group are functions on
Teichmüller space with independent differentials.  So in the Verlinde bundle of `SU(1)` in genus two
the one-form `Tᵢ dTⱼ` gives a connection with the curvature `dTⱼ ∧ dTᵢ`, which is not zero.

## Main results

* `Checks.ScalarCurvature.exists_traceWedge_ne_zero`: the two-form `dTⱼ ∧ dTᵢ` is not zero.
* `Checks.ScalarCurvature.hasScalarCurvature_traceForm`: the curvature is a scalar two-form.
* `Checks.ScalarCurvature.exists_curvatureOnFamily_ne_zero`: it is not zero.
-/

open FlatConnection QuantisationTheory QuantumRep.SUn QuantumRep.SUn.RankOne
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace Checks.ScalarCurvature

variable {g : ℕ}

/-- The squared trace at a generator. -/
def squaredTrace (x : Fin g × Fin 2) (h : SurfaceGroupExtension g →* SL(2, ℝ)) : ℝ :=
  (markedGenerator h x).1.trace ^ 2

/-- The differential of the squared trace at a generator. -/
def dSquaredTrace (x : Fin g × Fin 2) (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] ℝ :=
  (2 * (markedGenerator h x).1.trace) • Matrix.traceLinearMap (Fin 2) ℝ ℝ ∘ₗ LinearMap.proj x

/-- The derivative of the squared trace along a path is its differential at the velocity. -/
theorem hasDerivAt_squaredTrace {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (x : Fin g × Fin 2) (t : ℝ) :
    HasDerivAt (fun τ => squaredTrace x (c τ)) (dSquaredTrace x (c t) (markingVelocity c t)) t := by
  have he : ∀ i, HasDerivAt (fun τ => (markedGenerator (c τ) x).1 i i)
      (markingVelocity c t x i i) t := fun i =>
    (((hc.2 x i i).differentiable (by simp)) t).hasDerivAt
  simpa [squaredTrace, dSquaredTrace, Matrix.trace_fin_two] using ((he 0).fun_add (he 1)).fun_pow 2

/-- The squared trace is the same for two markings of one point. -/
theorem squaredTrace_eq {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hs : SameMarkedStructure h h') (x : Fin g × Fin 2) : squaredTrace x h' = squaredTrace x h := by
  obtain ⟨-, -, a, ha⟩ := hs
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  have h1 : (A * markedGenerator h x * A⁻¹).1.trace = (markedGenerator h x).1.trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  rcases GarsideBaxter.HigherTeichmuller.eq_or_eq_neg_of_coe_eq
    (M := A * markedGenerator h x * A⁻¹) (N := markedGenerator h' x)
    (ha (PresentedGroup.of (some x))).symm with e | e
  · rw [squaredTrace, e, h1, squaredTrace]
  · rw [squaredTrace, e, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, h1, neg_sq,
      squaredTrace]

/-- A plane in Teichmüller space on which `dTᵢ` is a multiple of the differential of the first
parameter and `dTⱼ` of the second, neither being zero at some point. -/
theorem exists_independent (hg : 2 ≤ g) {i j : Fin g} (hij : i ≠ j) :
    ∃ Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ), IsSmoothMarkingFamily Γ ∧ ∃ σ τ,
      dSquaredTrace (i, 0) (Γ σ τ) (markingVelocity (fun s => Γ s τ) σ) ≠ 0 ∧
      dSquaredTrace (i, 0) (Γ σ τ) (markingVelocity (Γ σ) τ) = 0 ∧
      dSquaredTrace (j, 0) (Γ σ τ) (markingVelocity (fun s => Γ s τ) σ) = 0 ∧
      dSquaredTrace (j, 0) (Γ σ τ) (markingVelocity (Γ σ) τ) ≠ 0 := by
  obtain ⟨Γ, p, q, hΓ, hp, hq, σ, τ, hσ, hτ⟩ := Twist.exists_markingFamily hg hij
  refine ⟨Γ, hΓ, σ, τ, ?_, ?_, ?_, ?_⟩
  · rw [← (hasDerivAt_squaredTrace (hΓ.2.1 τ) (i, 0) σ).deriv]
    simpa only [squaredTrace, hp] using hσ
  · rw [← (hasDerivAt_squaredTrace (hΓ.1 σ) (i, 0) τ).deriv]
    simp only [squaredTrace, hp, deriv_const]
  · rw [← (hasDerivAt_squaredTrace (hΓ.2.1 τ) (j, 0) σ).deriv]
    simp only [squaredTrace, hq, deriv_const]
  · rw [← (hasDerivAt_squaredTrace (hΓ.1 σ) (j, 0) τ).deriv]
    simpa only [squaredTrace, hq] using hτ

/-- The two-form `dT_y ∧ dT_x`. -/
def traceWedge (x y : Fin g × Fin 2) (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ]
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] ℂ :=
  (dSquaredTrace y h).smulRight (Complex.ofRealCLM.toLinearMap ∘ₗ dSquaredTrace x h) -
    (dSquaredTrace x h).smulRight (Complex.ofRealCLM.toLinearMap ∘ₗ dSquaredTrace y h)

/-- The values of the two-form. -/
theorem traceWedge_apply (x y : Fin g × Fin 2) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (v w : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    traceWedge x y h v w = dSquaredTrace y h v * dSquaredTrace x h w -
      dSquaredTrace x h v * dSquaredTrace y h w := by
  simp [traceWedge]

/-- **The two-form `dTⱼ ∧ dTᵢ` of two squared traces is not zero** on Teichmüller space. -/
theorem exists_traceWedge_ne_zero (hg : 2 ≤ g) {i j : Fin g} (hij : i ≠ j) :
    ∃ Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ), IsSmoothMarkingFamily Γ ∧ ∃ σ τ,
      traceWedge (i, 0) (j, 0) (Γ σ τ) (markingVelocity (fun s => Γ s τ) σ)
        (markingVelocity (Γ σ) τ) ≠ 0 := by
  obtain ⟨Γ, hΓ, σ, τ, h1, h2, h3, h4⟩ := exists_independent hg hij
  refine ⟨Γ, hΓ, σ, τ, ?_⟩
  rw [traceWedge_apply, h2, h3]
  simpa using ⟨h1, h4⟩

/-- The one-form `T_x dT_y`. -/
def traceForm (x y : Fin g × Fin 2) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (v : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((squaredTrace x h * dSquaredTrace y h v : ℝ) : ℂ)

/-- The squared traces are smooth functions of the parameters of a smooth family. -/
theorem contDiff_squaredTrace {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : ∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j) (x : Fin g × Fin 2) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => ((squaredTrace x (Γ z.1 z.2) : ℝ) : ℂ) := by
  simp only [squaredTrace, Matrix.trace_fin_two]
  exact Complex.ofRealCLM.contDiff.comp (((hΓ x 0 0).add (hΓ x 1 1)).pow 2)

/-- The partial derivatives of a smooth function of two parameters are smooth. -/
theorem contDiff_partials {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    (ContDiff ℝ ∞ fun z : ℝ × ℝ => deriv (fun s => F (s, z.2)) z.1) ∧
      ContDiff ℝ ∞ fun z : ℝ × ℝ => deriv (fun t => F (z.1, t)) z.2 := by
  have hd : ∀ z, HasFDerivAt F (fderiv ℝ F z) z := fun z =>
    (hF.differentiable (by simp) z).hasFDerivAt
  have h1 : ∀ z : ℝ × ℝ, deriv (fun s => F (s, z.2)) z.1 = fderiv ℝ F z (1, 0) := fun z =>
    HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt z.1 (hd z)
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)))
  have h2 : ∀ z : ℝ × ℝ, deriv (fun t => F (z.1, t)) z.2 = fderiv ℝ F z (0, 1) := fun z =>
    HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt z.2 (hd z)
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)))
  simp only [h1, h2]
  have h3 := hF.fderiv_right (m := ∞) (by simp)
  exact ⟨h3.clm_apply contDiff_const, h3.clm_apply contDiff_const⟩

/-- The differential of the squared trace at the velocity of a path, as a complex number. -/
theorem dSquaredTrace_velocity {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (x : Fin g × Fin 2) (t : ℝ) :
    ((dSquaredTrace x (c t) (markingVelocity c t) : ℝ) : ℂ) =
      deriv (fun τ => ((squaredTrace x (c τ) : ℝ) : ℂ)) t :=
  (hasDerivAt_squaredTrace hc x t).ofReal_comp.deriv.symm

/-- The value of the one-form at the velocity of a path. -/
theorem traceForm_velocity {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (x y : Fin g × Fin 2) (t : ℝ) :
    traceForm x y (c t) (markingVelocity c t) =
      (squaredTrace x (c t) : ℂ) * deriv (fun τ => ((squaredTrace y (c τ) : ℝ) : ℂ)) t := by
  rw [← dSquaredTrace_velocity hc, traceForm, Complex.ofReal_mul]

/-- The value of the one-form at the velocities of a smooth family of paths is smooth. -/
theorem contDiff_traceForm {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : ∀ σ, IsSmoothMarkingCurve (Γ σ)) (hΓ : ∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j) (x y : Fin g × Fin 2)
    (τ : ℝ) : ContDiff ℝ ∞ fun σ => traceForm x y (Γ σ τ) (markingVelocity (Γ σ) τ) := by
  have hl : ContDiff ℝ ∞ fun σ : ℝ => (σ, τ) := contDiff_id.prodMk contDiff_const
  have h1 := (contDiff_squaredTrace hΓ x).comp hl
  have h2 := (contDiff_partials (contDiff_squaredTrace hΓ y)).2.comp hl
  simp only [fun σ => traceForm_velocity (hc σ) x y τ]
  exact h1.mul h2

variable {d : ZMod 1} (Q : QuantumModuli g 1 d) (k : ℕ+) (x y : Fin g × Fin 2)

/-- In rank one the one-form gives a connection in the Verlinde bundle. -/
theorem isConnectionForm_traceForm :
    Q.IsConnectionForm k fun h v => traceForm x y h v • LinearMap.id where
  mem_smoothSections _ _ _ _ hs := Submodule.smul_mem _ _ hs
  congr_marking c c' hc hc' he t s _ := by
    have e : ∀ z τ, squaredTrace z (c' τ) = squaredTrace z (c τ) := fun z τ =>
      squaredTrace_eq (he τ) z
    simp only [traceForm_velocity hc, traceForm_velocity hc', e]
  linear_velocity c c₁ c₂ _ _ _ t e₁ e₂ a b hv s _ p := by
    simp only [traceForm, hv, e₁, e₂, map_add, map_smul, smul_eq_mul, LinearMap.smul_apply,
      LinearMap.id_apply, Pi.smul_apply]
    push_cast
    ring
  smooth_velocity Γ hΓ hs s _ hss := by
    have h1 := contDiff_traceForm hΓ hs x y 0
    have h2 := h1.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ)) (J := 𝓡 (moduliDim g 1 + 1)) (M := ℝ)
      (N := {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d}))
    exact contDiff_mul.contMDiff.comp (h2.prodMk_space hss)
  order_le_two _ _ _ _ _ _ _ _ _ _ _ _ h _ _ := by simp [h]
  dbar_eq c hc t s hs p w w' w'' _ _ := by
    have h1 := Submodule.smul_mem _ (traceForm x y (c t) (markingVelocity c t)) hs
    simp only [LinearMap.smul_apply, LinearMap.id_apply, cov_eq_zero Q (hs.2.1 p),
      cov_eq_zero Q (h1.2.1 p)]
    ring
  continuous_extension c hc t s hs :=
    (Submodule.smul_mem _ (traceForm x y (c t) (markingVelocity c t)) hs).2.2

variable {Q k x y}

/-- **The curvature of the one-form `T_x dT_y`** is multiplication by `dT_y ∧ dT_x`. -/
theorem curvatureOnFamily_traceForm {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (σ τ : ℝ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d}) :
    curvatureOnFamily markingVelocity (fun h v => traceForm x y h v • LinearMap.id) Γ S σ τ p =
      traceWedge x y (Γ σ τ) (markingVelocity (fun s => Γ s τ) σ) (markingVelocity (Γ σ) τ) *
        S (Γ σ τ) p := by
  have hx := contDiff_squaredTrace hΓ.2.2 x
  have hy := contDiff_squaredTrace hΓ.2.2 y
  have h0 : curvatureOnFamily markingVelocity (zeroOperator Q) Γ S σ τ p = 0 := by
    simpa [curvatureOnFamily, covDerivAlong, zeroOperator, sub_eq_zero] using
      (differentiableAt_deriv_slice (contDiff_section hS hΓ p) σ τ).2.2
  have h1 := curvatureOnFamily_add_scalar
    (isProjectiveHitchinConnection_zero Q k).toIsOperatorForm (a := traceForm x y)
    (fun Γ hΓ τ => (contDiff_traceForm hΓ.1 hΓ.2.2 x y τ).differentiable (by simp)) hS hΓ σ τ p
  simp only [zeroOperator, zero_add] at h0 h1
  rw [h1, h0, zero_add]
  congr 1
  obtain ⟨ds, dt, hst⟩ := differentiableAt_deriv_slice hy σ τ
  obtain ⟨xs, xt⟩ := differentiableAt_slice (hx.differentiable (by simp)) σ τ
  simp only [fun s => traceForm_velocity (hΓ.1 s) x y τ,
    fun t => traceForm_velocity (hΓ.2.1 t) x y σ, traceWedge_apply,
    fun z => dSquaredTrace_velocity (hΓ.1 σ) z τ, fun z => dSquaredTrace_velocity (hΓ.2.1 τ) z σ]
  rw [deriv_fun_mul xt dt, deriv_fun_mul xs ds, hst]
  ring

/-- **The one-form `T_x dT_y` gives a projectively flat connection** in the Verlinde bundle of
`SU(1)` in genus two. -/
theorem hasScalarCurvature_traceForm (k : ℕ+) (x y : Fin 2 × Fin 2) :
    quantumModuli.HasScalarCurvature k fun h v => traceForm x y h v • LinearMap.id := by
  refine ⟨⟨(isConnectionForm_traceForm quantumModuli k x y).toIsOperatorForm,
    fun S hS c hc t => sub_mem
    (deriv_mem_verlindeFibre (fun τ => (hS.1 _ (hc.1 τ)).1) t _ (hc.1 t))
    (Submodule.smul_mem _ _ (hS.1 _ (hc.1 t)))⟩, traceWedge x y, fun h v => ?_, fun Γ hΓ => ?_,
    fun Γ hΓ S hS σ τ p => curvatureOnFamily_traceForm hS hΓ σ τ p⟩
  · rw [traceWedge_apply]
    ring
  · obtain ⟨x1, x2⟩ := contDiff_partials (contDiff_squaredTrace hΓ.2.2 x)
    obtain ⟨y1, y2⟩ := contDiff_partials (contDiff_squaredTrace hΓ.2.2 y)
    simp only [traceWedge_apply, fun z s t => dSquaredTrace_velocity (hΓ.1 s) z t,
      fun z s t => dSquaredTrace_velocity (hΓ.2.1 t) z s]
    exact (y1.mul x2).sub (x1.mul y2)

/-- **The connection of the one-form `Tᵢ dTⱼ` is not flat**: its curvature is not zero. -/
theorem exists_curvatureOnFamily_ne_zero (k : ℕ+) {i j : Fin 2} (hij : i ≠ j) :
    ∃ Γ S σ τ p, IsSmoothMarkingFamily Γ ∧ quantumModuli.IsSmoothVerlindeSection k S ∧
      curvatureOnFamily markingVelocity (fun h v => traceForm (i, 0) (j, 0) h v • LinearMap.id)
        Γ S σ τ p ≠ 0 := by
  obtain ⟨Γ, hΓ, σ, τ, h⟩ := exists_traceWedge_ne_zero le_rfl hij
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (conjPow_ne_zero k)
  have hS : quantumModuli.IsSmoothVerlindeSection k fun _ => conjPow k :=
    ⟨fun h hh => conjPow_mem_verlindeFibre k h hh, fun _ _ _ => rfl,
      fun _ _ => (contMDiff_conjPow k).comp contMDiff_snd⟩
  refine ⟨Γ, _, σ, τ, p, hΓ, hS, ?_⟩
  rw [curvatureOnFamily_traceForm hS hΓ]
  exact mul_ne_zero h hp

end Checks.ScalarCurvature
