import Canon.Geometry.Manifold.Symplectic.OverField
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Geometry.Manifold.Symplectic.Hamiltonian.Sanity
import Canon.Lemmas.Manifold.CoordinateTwoForm
import Canon.Lemmas.Manifold.ScalePlaneForm
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Symplectic forms over a field: tests

Over `ℝ` the notion is the existence of a bundled symplectic form with the same values; on a
vector space it is a smooth closed nondegenerate field of forms; `dx ∧ dy` on `ℝ²`, a closed form
with variable coefficient on `ℝ⁴`, `dz ∧ dw` on `ℂ²` and the area form of a plane whose charts
change from point to point are symplectic; the zero form, a degenerate form, a non-closed form,
the frame-constant form on that plane and a form whose coefficient is real smooth but not
holomorphic are not.  In finite dimension a symplectic form identifies tangent vectors with
covectors.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Manifold

namespace OverFieldSanity

/-- Over `ℝ` the notion agrees with `SymplecticForm`. -/
theorem isSymplecticOver_real_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    IsSymplecticOver I σ ↔ ∃ s : SymplecticForm I M, s.toFun = σ := by
  constructor
  · exact fun h => ⟨⟨σ, h.contDiffWithinAt, h.closed, h.nondegenerate⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.contDiffWithinAt, s.closed, s.nondegenerate⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- On a vector space with its identity chart the expression of a form is the form. -/
theorem chartTwoForm_self (α : E → E [⋀^Fin 2]→L[𝕜] 𝕜) (x : E) :
    chartTwoForm 𝓘(𝕜, E) α x = α := by
  funext y
  ext v
  simp [chartTwoForm, chartAt_self_eq]
  rfl

/-- On a vector space the symplectic forms are the smooth closed nondegenerate fields. -/
theorem isSymplecticOver_model_iff (α : E → E [⋀^Fin 2]→L[𝕜] 𝕜) :
    IsSymplecticOver 𝓘(𝕜, E) α ↔
      (∀ x, ContDiffAt 𝕜 ∞ α x) ∧ (∀ x, extDeriv α x = 0) ∧
        ∀ x v, (∀ w, α x ![v, w] = 0) → v = 0 := by
  have hx : ∀ x : E, extChartAt 𝓘(𝕜, E) x x = x := fun x => by simp [chartAt_self_eq]
  have hr : range 𝓘(𝕜, E) = univ := by simp
  have hc : ∀ x : E, ContDiffWithinAt 𝕜 ∞ (chartTwoForm 𝓘(𝕜, E) α x) (range 𝓘(𝕜, E))
      (extChartAt 𝓘(𝕜, E) x x) ↔ ContDiffAt 𝕜 ∞ α x := fun x => by
    rw [chartTwoForm_self, hx, hr, contDiffWithinAt_univ]
  have hd : ∀ x : E, extDerivWithin (chartTwoForm 𝓘(𝕜, E) α x) (range 𝓘(𝕜, E))
      (extChartAt 𝓘(𝕜, E) x x) = extDeriv α x := fun x => by
    rw [chartTwoForm_self, hx, hr, extDerivWithin_univ]
  exact ⟨fun h => ⟨fun x => (hc x).1 (h.contDiffWithinAt x),
      fun x => (hd x).symm.trans (h.closed x), h.nondegenerate⟩,
    fun h => ⟨fun x => (hc x).2 (h.1 x), fun x => (hd x).trans (h.2.1 x), h.2.2⟩⟩

open CoordinateForm

/-- The multiples `f dz ∧ dw` that are symplectic: `f` holomorphic and nowhere zero. -/
theorem isSymplecticOver_smul_complexArea_iff (f : (Fin 2 → ℂ) → ℂ) :
    IsSymplecticOver 𝓘(ℂ, (Fin 2 → ℂ)) (fun x => f x • coordForm ℂ (0 : Fin 2) 1) ↔
      ContDiff ℂ ∞ f ∧ ∀ x, f x ≠ 0 := by
  rw [isSymplecticOver_model_iff]
  have h01 : coordForm ℂ (0 : Fin 2) 1 ![![1, 0], ![0, 1]] = 1 := by simp [coordForm_apply]
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨?_, fun x hx => ?_⟩
    · have hf : f = fun x =>
          ContinuousAlternatingMap.apply ℂ (Fin 2 → ℂ) ℂ ![![1, 0], ![0, 1]] (f x • coordForm ℂ (0 : Fin 2) 1) := by
        funext x
        simp [h01]
      rw [hf]
      exact (ContinuousLinearMap.contDiff _).comp (contDiff_iff_contDiffAt.2 h1)
    · have h := h3 x ![1, 0] fun w => by simp [hx]
      simpa using congrFun h 0
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => (h1.smul contDiff_const).contDiffAt, fun x => plane_three_eq_zero ℂ _,
      fun x v hv => ?_⟩
    have h0 := hv ![0, 1]
    have h1 := hv ![1, 0]
    simp [coordForm_apply, h2 x] at h0 h1
    funext i; fin_cases i <;> simp [h0, h1]

/-- `dz ∧ dw` is a holomorphic symplectic form and the zero form is not. -/
theorem complexArea_symplectic :
    IsSymplecticOver 𝓘(ℂ, (Fin 2 → ℂ)) (M := (Fin 2 → ℂ)) (fun _ => coordForm ℂ (0 : Fin 2) 1) ∧
      ¬ IsSymplecticOver 𝓘(ℂ, (Fin 2 → ℂ)) (M := (Fin 2 → ℂ)) (fun _ => (0 : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ)) := by
  constructor
  · simpa using (isSymplecticOver_smul_complexArea_iff fun _ => 1).2
      ⟨contDiff_const, fun _ => one_ne_zero⟩
  · intro h
    have h1 := ((isSymplecticOver_model_iff _).1 h).2.2 0 ![1, 0] (fun w => rfl)
    simpa using congrFun h1 0

/-- The coefficient `1 + |z|²` is real smooth and nowhere zero, but not holomorphic. -/
theorem not_isSymplecticOver_normSq :
    ¬ IsSymplecticOver 𝓘(ℂ, (Fin 2 → ℂ)) (M := (Fin 2 → ℂ))
      (fun x : (Fin 2 → ℂ) => ((1 + ‖x 0‖ ^ 2 : ℝ) : ℂ) • coordForm ℂ (0 : Fin 2) 1) := by
  intro h
  have hd : Differentiable ℂ fun x : (Fin 2 → ℂ) => ((1 + ‖x 0‖ ^ 2 : ℝ) : ℂ) :=
    ((isSymplecticOver_smul_complexArea_iff _).1 h).1.differentiable (by simp)
  have hg : Differentiable ℂ fun z : ℂ => ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    have he : (fun z : ℂ => ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) =
        (fun x : (Fin 2 → ℂ) => ((1 + ‖x 0‖ ^ 2 : ℝ) : ℂ)) ∘ fun z : ℂ => fun _ => z := rfl
    rw [he]
    exact hd.comp (differentiable_pi.2 fun _ => differentiable_id)
  set g : ℂ → ℂ := fun z => ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) with hgdef
  have hg1 : HasDerivAt g (deriv g 1) ((1 : ℝ) : ℂ) := by
    simpa using (hg 1).hasDerivAt
  have hre : deriv g 1 = 2 := by
    have hA := hg1.comp_ofReal
    have hB : HasDerivAt (fun t : ℝ => g t) 2 1 := by
      have h2 := (((hasDerivAt_id (1 : ℝ)).pow 2).const_add 1).ofReal_comp
      norm_num at h2
      have he : (fun t : ℝ => g t) = fun t : ℝ => ((1 : ℝ) : ℂ) + (t : ℂ) ^ 2 := by
        funext t
        simp [hgdef, ← Complex.ofReal_pow, sq_abs]
      rw [he]
      simpa using h2.const_add ((1 : ℝ) : ℂ)
    exact hA.unique hB
  have him : deriv g 1 * Complex.I = 0 := by
    have hl : HasDerivAt (fun t : ℝ => (1 : ℂ) + t * Complex.I) Complex.I 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add (1 : ℂ)
    have hA : HasDerivAt (fun t : ℝ => g (1 + t * Complex.I)) (deriv g 1 * Complex.I) 0 :=
      HasDerivAt.comp (𝕜' := ℂ) (h₂ := g) (h₂' := deriv g 1) (0 : ℝ) (by simpa only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one] using hg1) hl
    have hB : HasDerivAt (fun t : ℝ => g (1 + t * Complex.I)) 0 0 := by
      have h2 := (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 2).ofReal_comp
      norm_num at h2
      have he : (fun t : ℝ => g (1 + t * Complex.I)) = fun t : ℝ => (2 : ℂ) + (t : ℂ) ^ 2 := by
        funext t
        simp only [hgdef, Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      rw [he]
      simpa using h2.const_add (2 : ℂ)
    exact hA.unique hB
  rw [hre] at him
  simp at him

/-- A closed nondegenerate form with a jump is not symplectic. -/
theorem not_isSymplecticOver_jump :
    ¬ IsSymplecticOver 𝓘(ℝ, Fin 2 → ℝ) (M := Fin 2 → ℝ)
      (fun x => (if x 0 = 0 then (2 : ℝ) else 1) • coordForm ℝ (0 : Fin 2) 1) := by
  intro h
  have h1 : ∀ x, ContDiffAt ℝ ∞ (fun x : Fin 2 → ℝ => (if x 0 = 0 then (2 : ℝ) else 1) • coordForm ℝ (0 : Fin 2) 1) x :=
    ((isSymplecticOver_model_iff _).1 h).1
  have h2 : Continuous fun x : Fin 2 → ℝ =>
      ((if x 0 = 0 then (2 : ℝ) else 1) • coordForm ℝ (0 : Fin 2) 1) ![![1, 0], ![0, 1]] :=
    (ContinuousLinearMap.continuous
      (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℝ) ℝ ![![1, 0], ![0, 1]])).comp
      (contDiff_iff_contDiffAt.2 h1).continuous
  have h3 : Continuous fun t : ℝ => if t = 0 then (2 : ℝ) else 1 := by
    have h4 := h2.comp (continuous_pi fun _ => continuous_id : Continuous fun t : ℝ => fun _ : Fin 2 => t)
    simpa only [Function.comp_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul, coordForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero, zero_mul, sub_zero, mul_one]
      using h4
  have h5 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have h6 : Filter.Tendsto (fun t : ℝ => if t = 0 then (2 : ℝ) else 1)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun t ht => (if_neg ht).symm
  have := tendsto_nhds_unique h5 h6
  norm_num at this

/-- A smooth nondegenerate form that is not closed is not symplectic. -/
theorem not_isSymplecticOver_nonclosed :
    ¬ IsSymplecticOver 𝓘(ℝ, Fin 4 → ℝ) weighted := fun h =>
  weighted_not_closed (((isSymplecticOver_model_iff weighted).1 h).2.1 _)

/-- The closed form `dx₀ ∧ dx₁` on a four-space is degenerate, so it is not symplectic. -/
theorem not_isSymplecticOver_degenerate :
    ¬ IsSymplecticOver 𝓘(ℝ, Fin 4 → ℝ) (M := Fin 4 → ℝ)
      (fun _ => coordForm ℝ (0 : Fin 4) 1) := fun h => by
  have h1 := ((isSymplecticOver_model_iff (fun _ : Fin 4 → ℝ => coordForm ℝ (0 : Fin 4) 1)).1 h).2.2
    0 (Pi.single 2 1) fun w => by simp [coordForm_apply]
  simpa using congrFun h1 2

/-- The area form `dx ∧ dy` of the real plane is symplectic. -/
theorem realArea_symplectic :
    IsSymplecticOver 𝓘(ℝ, Fin 2 → ℝ) (M := Fin 2 → ℝ) (fun _ => coordForm ℝ (0 : Fin 2) 1) :=
  (isSymplecticOver_model_iff _).2 ⟨fun _ => contDiffAt_const, fun _ => plane_three_eq_zero ℝ _,
    fun _ v hv => plane_nondegenerate ℝ one_ne_zero v fun w => by rw [one_smul]; exact hv w⟩

/-- `(1 + x₀²) dx₀ ∧ dx₁ + dx₂ ∧ dx₃` is symplectic on `ℝ⁴`, though its coefficient varies. -/
theorem four_symplectic :
    IsSymplecticOver 𝓘(ℝ, Fin 4 → ℝ) (M := Fin 4 → ℝ) (weightedForm fun y => 1 + y 0 ^ 2) :=
  (isSymplecticOver_real_iff _ _).2 <| by
    obtain ⟨s, hs⟩ := exists_symplecticForm_four_closed
    exact ⟨s, funext hs⟩

/-- The area of the plane is symplectic in charts that are dilated on one half-plane: the
pullback along a chart makes up for the jump of its coefficient. -/
theorem scalePlane_symplectic :
    IsSymplecticOver 𝓘(ℝ, ℂ) (M := ScalePlane)
      (fun p => ((ScalePlane.chartScale p)⁻¹ ^ 2) • ScalePlane.areaTwoForm) := by
  have key : ∀ x : ScalePlane, chartTwoForm 𝓘(ℝ, ℂ) (M := ScalePlane)
      (fun p => ((ScalePlane.chartScale p)⁻¹ ^ 2) • ScalePlane.areaTwoForm) x =
        fun _ => ((ScalePlane.chartScale x)⁻¹ ^ 2) • ScalePlane.areaTwoForm := fun x => by
    funext y
    refine Eq.trans (congrArg (((ScalePlane.chartScale ((extChartAt 𝓘(ℝ, ℂ) x).symm y))⁻¹ ^ 2 •
      ScalePlane.areaTwoForm).compContinuousLinearMap) (ScalePlane.mfderivWithin_symm x y)) ?_
    rw [ScalePlane.areaTwoForm_comp_smul, ScalePlane.inv_sq_mul_sq]
  refine ⟨fun x => ?_, fun x => ?_, fun p v hv => ?_⟩
  · rw [key]
    exact contDiffWithinAt_const
  · rw [key]
    simp only [extDerivWithin, fderivWithin_const_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  · exact ScalePlane.areaTwoForm_nondegenerate
      (pow_ne_zero 2 (inv_ne_zero (ScalePlane.chartScale_pos p).ne')) v hv

/-- In those charts the form with coefficient `1` everywhere is not symplectic: it jumps. -/
theorem not_scalePlane_constant :
    ¬ IsSymplecticOver 𝓘(ℝ, ℂ) (M := ScalePlane) (fun _ => ScalePlane.areaTwoForm) := by
  intro h
  have hc := (h.contDiffWithinAt (ScalePlane.mk 0)).continuousWithinAt
  rw [show Set.range 𝓘(ℝ, ℂ) = Set.univ by simp, continuousWithinAt_univ,
    show extChartAt 𝓘(ℝ, ℂ) (ScalePlane.mk 0) (ScalePlane.mk 0) = (0 : ℂ) by
      rw [ScalePlane.coe_extChartAt]; exact smul_zero _] at hc
  refine ScalePlane.not_continuousAt_of_eq _ (fun y => ?_) hc
  refine Eq.trans (congrArg (ScalePlane.areaTwoForm.compContinuousLinearMap)
    (ScalePlane.mfderivWithin_symm (ScalePlane.mk 0) y)) ?_
  rw [ScalePlane.extChartAt_zero_symm, ← ScalePlane.areaTwoForm_comp_smul, one_smul]

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[𝕜] 𝕜}

/-- A symplectic form is antisymmetric. -/
theorem swap (_h : IsSymplecticOver I σ) (x : M) (v w : TangentSpace I x) :
    σ x ![w, v] = -σ x ![v, w] := by
  have h := (σ x).toAlternatingMap.map_swap ![v, w] (i := 0) (j := 1) (by decide)
  rw [show ![v, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, v] by funext i; fin_cases i <;> rfl] at h
  exact h

/-- In finite dimension every covector at a point is `σ (v, ·)` for exactly one vector `v`, so
every differential has a Hamiltonian vector. -/
theorem existsUnique_pairing_eq [FiniteDimensional 𝕜 E] (h : IsSymplecticOver I σ) (x : M)
    (α : TangentSpace I x →ₗ[𝕜] 𝕜) : ∃! v, ∀ w, σ x ![v, w] = α w := by
  have : FiniteDimensional 𝕜 (TangentSpace I x) := inferInstanceAs (FiniteDimensional 𝕜 E)
  let f := (σ x).toAlternatingMap.toMultilinearMap
  let L : TangentSpace I x →ₗ[𝕜] Module.Dual 𝕜 (TangentSpace I x) :=
    LinearMap.mk₂ 𝕜 (fun v w => σ x ![v, w]) (fun v v' w => f.cons_add ![w] v v')
      (fun t v w => f.cons_smul ![w] t v)
      (fun v w w' => by
        rw [swap h x (w + w') v, swap h x w v, swap h x w' v, ← neg_add]
        exact congrArg Neg.neg (f.cons_add ![v] w w'))
      (fun t v w => by
        rw [swap h x (t • w) v, swap h x w v, smul_neg]
        exact congrArg Neg.neg (f.cons_smul ![v] t w))
  have hi : Function.Injective L :=
    (injective_iff_map_eq_zero L).2 fun v hv =>
      h.nondegenerate x v fun w => LinearMap.congr_fun hv w
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hi α
  exact ⟨v, fun w => LinearMap.congr_fun hv w, fun u hu =>
    hi ((LinearMap.ext fun w => hu w).trans hv.symm)⟩

end General

end OverFieldSanity

end Manifold

end
