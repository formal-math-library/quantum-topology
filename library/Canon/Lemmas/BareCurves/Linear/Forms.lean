/-
Cauchy-Riemann operators on smooth functions on a Riemann surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.BundleFunctions
import Canon.Lemmas.BareCurves.Linear.Coordinates

/-!
# Cauchy-Riemann operators on smooth functions

The operator `w ↦ dw + i dw ∘ i` and the terms of order zero are linear maps from the smooth
functions that are real on the boundary to the smooth antilinear forms.

## Main definitions

* `BareCurves.dbarForm`, `BareCurves.termForm`: these linear maps.
* `BareCurves.gradTerm`: the term `z ↦ (dχ + i dχ ∘ i) z` of a real function `χ`.

## Main results

* `BareCurves.dbar_smul`: the product rule.
-/

open Filter Set SkeinCount Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : ℕ}

/-- The values of a form on the field `∂ₛ` of a chart are smooth. -/
theorem contMDiffAt_apply_inward {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    (hf : f ∈ antilinearForms S n) {x p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) x).source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ (fun r => f r (inward x r)) p :=
  hf.1.contMDiffAt.comp p (contMDiffAt_inward hp)

omit [BorderedRiemannSurface S] in
theorem dbar_turn (w : S → Fin n → ℂ) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    dbar w p (turn v) = -Complex.I • dbar w p v := by
  have h : ∀ u, dbar w p u = curveDeriv (E := Fin n → ℂ) w p u +
      Complex.I • curveDeriv (E := Fin n → ℂ) w p (turn u) := fun u => rfl
  rw [h, h, turn_turn, map_neg]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination curveDeriv (E := Fin n → ℂ) w p (turn v) k * Complex.I_sq

/-- A form times a smooth function. -/
theorem smul_mem_forms {φ : S → ℝ} (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms S n) :
    (fun p => φ p • f p) ∈ antilinearForms S n :=
  ⟨(hφ.comp (Bundle.contMDiff_proj _)).smul hf.1, fun p v => by simp [hf.2 p v, smul_comm (φ p)]⟩

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] in
/-- The value of a term of order zero on a vector. -/
theorem potential_apply (A : S → (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ))
    (p : S) (z : Fin n → ℂ) : A p z = ∑ k, ((z k).re • A p (Pi.single k 1) +
      (z k).im • A p (Pi.single k Complex.I)) := by
  have h : z = ∑ k, ((z k).re • (Pi.single k 1 : Fin n → ℂ) +
      (z k).im • (Pi.single k Complex.I : Fin n → ℂ)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  conv_lhs => rw [h]
  simp only [map_sum, map_add, map_smul]

/-- A term of order zero takes smooth maps to forms. -/
theorem potential_mem (A : potentials S n) {w : S → Fin n → ℂ}
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w) : (fun p => A.1 p (w p)) ∈ antilinearForms S n := by
  have h1 : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun p => (w p k).re) := fun k =>
    (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ)
      k)).contMDiff.comp hw
  have h2 : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun p => (w p k).im) := fun k =>
    (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ)
      k)).contMDiff.comp hw
  have h3 : (fun p => A.1 p (w p)) = ∑ k, ((fun p => (w p k).re • A.1 p (Pi.single k 1)) +
      fun p => (w p k).im • A.1 p (Pi.single k Complex.I)) := funext fun p => by
    rw [potential_apply]
    simp [Finset.sum_apply]
  rw [h3]
  exact Submodule.sum_mem _ fun k _ => Submodule.add_mem _ (smul_mem_forms (h1 k) (A.2 _))
    (smul_mem_forms (h2 k) (A.2 _))

/-- The operator `w ↦ dw + i dw ∘ i` from the smooth functions to the smooth forms. -/
def dbarForm : realFunctions S n →ₗ[ℝ] antilinearForms S n where
  toFun w := ⟨dbar w.1, dbar_mem_antilinearForms w.2.1⟩
  map_add' w u := by
    refine Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => ?_)
    have h : ∀ v, curveDeriv (E := Fin n → ℂ) (w.1 + u.1) p v =
        curveDeriv (E := Fin n → ℂ) w.1 p v + curveDeriv (E := Fin n → ℂ) u.1 p v := fun v =>
      congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ => T v) (mfderiv_add
        (w.2.1.mdifferentiable (by simp) p) (u.2.1.mdifferentiable (by simp) p))
    refine (congrArg₂ (fun a b : Fin n → ℂ => a + Complex.I • b) (h v) (h (turn v))).trans ?_
    rw [smul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c w := by
    refine Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => ?_)
    have h : ∀ v, curveDeriv (E := Fin n → ℂ) (c • w.1) p v =
        c • curveDeriv (E := Fin n → ℂ) w.1 p v := fun v =>
      congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ => T v) (const_smul_mfderiv
        (w.2.1.mdifferentiable (by simp) p) c)
    refine (congrArg₂ (fun a b : Fin n → ℂ => a + Complex.I • b) (h v) (h (turn v))).trans ?_
    rw [smul_comm Complex.I c, ← smul_add]
    rfl

/-- A term of order zero as a map from the smooth functions to the smooth forms. -/
def termForm (A : potentials S n) : realFunctions S n →ₗ[ℝ] antilinearForms S n where
  toFun w := ⟨fun p => A.1 p (w.1 p), potential_mem A w.2.1⟩
  map_add' w u := Subtype.ext (funext fun p => map_add (A.1 p) (w.1 p) (u.1 p))
  map_smul' c w := Subtype.ext (funext fun p => map_smul (A.1 p) c (w.1 p))

/-- The differential of a function. -/
def differential (χ : S → ℝ) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) χ p

/-- The term of order zero `z ↦ (dχ + i dχ ∘ i) z` of a function. -/
def gradTerm (n : ℕ) (χ : S → ℝ) (p : S) :
    (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.smulRightL ℝ _ (Fin n → ℂ) (differential χ p) +
    Complex.I • ContinuousLinearMap.smulRightL ℝ _ (Fin n → ℂ) ((differential χ p).comp turn)

omit [BorderedRiemannSurface S] in
theorem gradTerm_apply (χ : S → ℝ) (p : S) (z : Fin n → ℂ) (v : EuclideanSpace ℝ (Fin 2)) :
    gradTerm n χ p z v = differential χ p v • z + Complex.I • differential χ p (turn v) • z := rfl

omit [BorderedRiemannSurface S] in
/-- The term of order zero of a function that is constant near a point. -/
theorem gradTerm_eq_zero {χ : S → ℝ} {p : S} {c : ℝ} (h : χ =ᶠ[𝓝 p] fun _ => c) (n : ℕ) :
    gradTerm n χ p = 0 := by
  have h1 : ∀ v, differential χ p v = 0 := fun v =>
    congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T v) (h.mfderiv_eq.trans mfderiv_const)
  ext z v k
  simp [gradTerm_apply, h1]

/-- The term of order zero of a function in coordinates. -/
theorem gradTerm_inward {χ : S → ℝ} {x : S} {q : ℝ × ℝ} (hq : q ∈ region x)
    (hχ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) χ (param x q)) (z : Fin n → ℂ) :
    gradTerm n χ (param x q) z (inward x (param x q)) =
      fderivWithin ℝ (χ ∘ param x) halfPlane q (1, 0) • z +
        Complex.I • fderivWithin ℝ (χ ∘ param x) halfPlane q (0, 1) • z := by
  rw [fderivWithin_comp_param hq hχ, fderivWithin_comp_param hq hχ, planeCoord_symm_one,
    planeCoord_symm_I, tangentCoordChange_turn (param_mem hq) (mem_extChartAt_source _)]
  rfl

/-- **The product rule.** -/
theorem dbar_smul {χ : S → ℝ} {w : S → Fin n → ℂ} {p : S}
    (hχ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) χ p)
    (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w p) :
    dbar (fun r => χ r • w r) p = χ p • dbar w p + gradTerm n χ p (w p) := by
  have hp := mem_extChartAt_source (I := 𝓡∂ 2) p
  have hq := coord_mem hp
  have hv : ∀ v, (χ p • dbar w p + gradTerm n χ p (w p)) v =
    χ p • dbar w p v + gradTerm n χ p (w p) v := fun v => rfl
  refine eq_of_apply_inward hp (dbar_turn _ p) (fun v => ?_) ?_
  · rw [hv, hv, dbar_turn, gradTerm_apply, gradTerm_apply, turn_turn, map_neg]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, neg_smul,
      Pi.neg_apply]
    linear_combination ((differential χ p (turn v) : ℂ) * w p k) * Complex.I_sq
  · have hpc := param_coord hp
    have hχ' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) χ (param p (coord p p)) := by rwa [hpc]
    have hw' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w (param p (coord p p)) := by rwa [hpc]
    have h1 := dbar_inward hq (hχ'.smul hw')
    have h2 := dbar_inward hq hw'
    have h3 := gradTerm_inward hq hχ' (w p)
    have h4 := fderivWithin_fun_smul (uniqueDiffOn_halfPlane _ (region_subset p hq))
      (hasFDerivWithinAt_comp_param hq hχ').differentiableWithinAt
      (hasFDerivWithinAt_comp_param hq hw').differentiableWithinAt
    rw [hpc] at h1 h2 h3
    rw [hv, h2, h3]
    refine h1.trans ?_
    have h5 : ((χ • w) ∘ param p) = fun r => (χ ∘ param p) r • (w ∘ param p) r := rfl
    rw [h5, h4]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply, hpc,
      smul_add, smul_comm Complex.I]
    abel

/-- The gradient term is smooth. -/
theorem gradTerm_mem {χ : S → ℝ} (hχ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ χ) :
    gradTerm n χ ∈ potentials S n := fun z => by
  have h := dbar_mem_antilinearForms (S := S) (hχ.smul (contMDiff_const (c := z)))
  refine (congrArg (· ∈ antilinearForms S n) (funext fun p => ?_)).mp h
  have h1 := dbar_smul (hχ.mdifferentiable (by simp) p)
    (contMDiff_const (c := z) (I := 𝓡∂ 2) (I' := 𝓘(ℝ, Fin n → ℂ)) (n := 1)
      |>.mdifferentiable (by simp) p)
  have h2 : ∀ v, dbar (fun _ : S => z) p v = 0 := fun v => by
    have h3 : ∀ u, curveDeriv (E := Fin n → ℂ) (fun _ : S => z) p u = 0 := fun u =>
      congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => T u) mfderiv_const
    refine (congrArg₂ (fun a b : Fin n → ℂ => a + Complex.I • b) (h3 v) (h3 (turn v))).trans ?_
    rw [smul_zero, add_zero]
  refine ContinuousLinearMap.ext fun v => (congrArg
    (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => T v) h1).trans ?_
  refine (congrArg (fun a : Fin n → ℂ => χ p • a + gradTerm n χ p z v) (h2 v)).trans ?_
  rw [smul_zero, zero_add]

end BareCurves

end
