/-
Smooth functions of configurations through functions of single points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Differential
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm

/-!
# Functions of the points of a configuration

A weight on configurations is a smooth function of finitely many numbers, each a smooth function
of one point.  Its differential is a combination of one-forms at single points, so a weight and
the product of its differential with regular factors are integrable where the factors are.

* `BVBFV.PointFunction`: these functions, with `BVBFV.PointFunction.covector`.
* `BVBFV.PointFunction.hasFDerivAt_eval`: the differential in a product of charts.
* `BVBFV.PointFunction.isConfigurationIntegrable_covector`: integrability.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

variable (k m M N) in
/-- A real function of one point of a configuration. -/
inductive PointArgument
  | point (p : Fin k ⊕ Fin m) (h : M → ℝ)
  | boundary (b : Fin m) (h : N → ℝ)

/-- The function is smooth. -/
def PointArgument.IsSmooth (a : PointArgument k m M N) : Prop :=
  match a with
  | PointArgument.point _ h => ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ h
  | PointArgument.boundary _ h => ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h

/-- The value at a configuration. -/
def PointArgument.eval (incl : N → M) (x : Fin k → M) (y : Fin m → N) :
    PointArgument k m M N → ℝ
  | PointArgument.point p h => h (configurationPoint incl x y p)
  | PointArgument.boundary b h => h (y b)

/-- The differential as a factor of degree one. -/
def PointArgument.factor : PointArgument k m M N → PointFactor n k m M N
  | PointArgument.point p h => PointFactor.point p 1 (Manifold.differential (𝓡∂ (n + 1)) h)
  | PointArgument.boundary b h => PointFactor.boundary b 1 (Manifold.differential (𝓡 n) h)

/-- The differential, as a form of degree one on the tangent vectors of a configuration. -/
def PointArgument.covector (G : GaugeData n M N) (x : Fin k → M) (y : Fin m → N) :
    PointArgument k m M N → ConfigurationVector n k m [⋀^Fin 1]→L[ℝ] ℝ
  | PointArgument.point p h =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 1]→L[ℝ] ℝ from
        Manifold.differential (𝓡∂ (n + 1)) h (configurationPoint G.incl x y p)
        ).compContinuousLinearMap (configurationPointDeriv G.incl y p)
  | PointArgument.boundary b h =>
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ from
        Manifold.differential (𝓡 n) h (y b)).compContinuousLinearMap
          ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))

theorem PointArgument.factor_value (G : GaugeData n M N) (a : PointArgument k m M N)
    (x : Fin k → M) (y : Fin m → N) :
    (⟨(a.factor (n := n)).degree, a.factor.value G x y⟩ : HomForm (ConfigurationVector n k m)) =
      ⟨1, a.covector G x y⟩ := by
  cases a <;> rfl

theorem PointArgument.isRegular_factor {P : PolarisedManifold n} {a : PointArgument k m P.M P.N}
    (ha : a.IsSmooth (n := n)) :
    (a.factor (n := n)).IsRegular := by
  cases a <;> exact Manifold.isSmoothForm_differential ha

/-- The point with a given index as a function of the coordinates, with its differential. -/
theorem hasMFDerivAt_configurationPoint {incl : N → M}
    (hincl : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ incl) {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) (p : Fin k ⊕ Fin m) :
    HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡∂ (n + 1))
      (fun u => configurationPoint incl (configurationBulkPoint c u)
        (configurationBoundaryPoint e u) p) u
      ((configurationPointDeriv incl (configurationBoundaryPoint e u) p).comp
        (chartTangent c e u)) := by
  rcases p with v | b
  · exact hasMFDerivAt_configurationBulkPoint hu v
  · have h2 := hasMFDerivAt_configurationBoundaryPoint hu b
    have h1 := ((hincl (configurationBoundaryPoint e u b)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    exact (HasMFDerivAt.comp (f := fun u => configurationBoundaryPoint e u b) (g := incl)
      u h1 h2).congr_mfderiv rfl

/-- The point with a given index depends smoothly on the coordinates. -/
theorem contMDiffAt_configurationPoint {incl : N → M}
    (hincl : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ incl) {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) (p : Fin k ⊕ Fin m) :
    ContMDiffAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡∂ (n + 1)) ∞
      (fun u => configurationPoint incl (configurationBulkPoint c u)
        (configurationBoundaryPoint e u) p) u := by
  rcases p with v | b
  · exact contMDiffAt_configurationBulkPoint hu v
  · exact (hincl _).comp u (contMDiffAt_configurationBoundaryPoint hu b)

variable (k m M N) in
/-- A function of finitely many functions of one point. -/
structure PointFunction where
  /-- The number of arguments. -/
  arity : ℕ
  /-- The arguments. -/
  arg : Fin arity → PointArgument k m M N
  /-- The function of their values. -/
  outer : (Fin arity → ℝ) → ℝ

namespace PointFunction

/-- The function and its arguments are smooth. -/
structure IsSmooth (φ : PointFunction k m M N) : Prop where
  /-- The arguments are smooth. -/
  arg : ∀ i, (φ.arg i).IsSmooth (n := n)
  /-- The function of their values is smooth. -/
  outer : ContDiff ℝ ∞ φ.outer

/-- The values of the arguments. -/
def values (incl : N → M) (φ : PointFunction k m M N) (x : Fin k → M) (y : Fin m → N) :
    Fin φ.arity → ℝ :=
  fun i => (φ.arg i).eval incl x y

/-- The value at a configuration. -/
def eval (incl : N → M) (φ : PointFunction k m M N) (x : Fin k → M) (y : Fin m → N) : ℝ :=
  φ.outer (φ.values incl x y)

/-- The derivative in one argument. -/
def partialValue (incl : N → M) (φ : PointFunction k m M N) (x : Fin k → M) (y : Fin m → N)
    (i : Fin φ.arity) : ℝ :=
  fderiv ℝ φ.outer (φ.values incl x y) (Pi.single i 1)

/-- The differential, as a form of degree one on the tangent vectors of a configuration. -/
def covector (G : GaugeData n M N) (φ : PointFunction k m M N) (x : Fin k → M) (y : Fin m → N) :
    ConfigurationVector n k m [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ i, φ.partialValue G.incl x y i • (φ.arg i).covector G x y

/-- The product of two functions. -/
def mul (φ ψ : PointFunction k m M N) : PointFunction k m M N where
  arity := φ.arity + ψ.arity
  arg := Fin.append φ.arg ψ.arg
  outer v := φ.outer (v ∘ Fin.castAdd ψ.arity) * ψ.outer (v ∘ Fin.natAdd φ.arity)

/-- A function of a function. -/
def comp (θ : ℝ → ℝ) (φ : PointFunction k m M N) : PointFunction k m M N where
  arity := φ.arity
  arg := φ.arg
  outer := θ ∘ φ.outer

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] in
theorem values_mul_castAdd (incl : N → M) (φ ψ : PointFunction k m M N) (x : Fin k → M)
    (y : Fin m → N) : (φ.mul ψ).values incl x y ∘ Fin.castAdd ψ.arity = φ.values incl x y :=
  funext fun i => congrArg (fun a => PointArgument.eval incl x y a) (Fin.append_left _ _ i)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] in
theorem values_mul_natAdd (incl : N → M) (φ ψ : PointFunction k m M N) (x : Fin k → M)
    (y : Fin m → N) : (φ.mul ψ).values incl x y ∘ Fin.natAdd φ.arity = ψ.values incl x y :=
  funext fun i => congrArg (fun a => PointArgument.eval incl x y a) (Fin.append_right _ _ i)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] in
theorem eval_mul (incl : N → M) (φ ψ : PointFunction k m M N) (x : Fin k → M) (y : Fin m → N) :
    (φ.mul ψ).eval incl x y = φ.eval incl x y * ψ.eval incl x y :=
  congrArg₂ (fun a b => φ.outer a * ψ.outer b) (values_mul_castAdd incl φ ψ x y)
    (values_mul_natAdd incl φ ψ x y)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] in
theorem eval_comp (incl : N → M) (θ : ℝ → ℝ) (φ : PointFunction k m M N) (x : Fin k → M)
    (y : Fin m → N) : (φ.comp θ).eval incl x y = θ (φ.eval incl x y) :=
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
theorem IsSmooth.mul {φ ψ : PointFunction k m M N} (hφ : φ.IsSmooth (n := n))
    (hψ : ψ.IsSmooth (n := n)) : (φ.mul ψ).IsSmooth (n := n) where
  arg i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [PointFunction.mul] using hφ.arg j
    · simpa [PointFunction.mul] using hψ.arg j
  outer := (hφ.outer.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (Fin.castAdd ψ.arity i))).mul
    (hψ.outer.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (Fin.natAdd φ.arity i)))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
theorem IsSmooth.comp {φ : PointFunction k m M N} (hφ : φ.IsSmooth (n := n)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) : (φ.comp θ).IsSmooth (n := n) where
  arg := hφ.arg
  outer := hθ.comp hφ.outer

/-- The Leibniz rule for the differentials. -/
theorem covector_mul (G : GaugeData n M N) {φ ψ : PointFunction k m M N}
    (hφ : φ.IsSmooth (n := n)) (hψ : ψ.IsSmooth (n := n)) (x : Fin k → M) (y : Fin m → N) :
    (φ.mul ψ).covector G x y =
      φ.eval G.incl x y • ψ.covector G x y + ψ.eval G.incl x y • φ.covector G x y := by
  let L : (Fin (φ.arity + ψ.arity) → ℝ) →L[ℝ] (Fin φ.arity → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd ψ.arity i)
  let R : (Fin (φ.arity + ψ.arity) → ℝ) →L[ℝ] (Fin ψ.arity → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd φ.arity i)
  have hl : L ((φ.mul ψ).values G.incl x y) = φ.values G.incl x y :=
    values_mul_castAdd G.incl φ ψ x y
  have hr : R ((φ.mul ψ).values G.incl x y) = ψ.values G.incl x y :=
    values_mul_natAdd G.incl φ ψ x y
  have h1 := ((hφ.outer.differentiable (by simp)) (L ((φ.mul ψ).values G.incl x y))).hasFDerivAt.comp
    _ L.hasFDerivAt
  have h2 := ((hψ.outer.differentiable (by simp)) (R ((φ.mul ψ).values G.incl x y))).hasFDerivAt.comp
    _ R.hasFDerivAt
  have hd := h1.mul h2
  rw [hl, hr] at hd
  have hl1 : ∀ i : Fin φ.arity, L (Pi.single (Fin.castAdd ψ.arity i) 1) = Pi.single i 1 :=
    fun i => funext fun i' => by simp [L, Pi.single_apply]
  have hl0 : ∀ i : Fin ψ.arity, L (Pi.single (Fin.natAdd φ.arity i) 1) = 0 :=
    fun i => funext fun i' => by
      simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
      exact Pi.single_eq_of_ne (fun h => by simp [Fin.ext_iff] at h; omega) 1
  have hr0 : ∀ i : Fin φ.arity, R (Pi.single (Fin.castAdd ψ.arity i) 1) = 0 :=
    fun i => funext fun i' => by
      simp only [R, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
      exact Pi.single_eq_of_ne (fun h => by simp [Fin.ext_iff] at h; omega) 1
  have hr1 : ∀ i : Fin ψ.arity, R (Pi.single (Fin.natAdd φ.arity i) 1) = Pi.single i 1 :=
    fun i => funext fun i' => by simp [R, Pi.single_apply]
  have hpl : ∀ i, (φ.mul ψ).partialValue G.incl x y (Fin.castAdd ψ.arity i) =
      ψ.eval G.incl x y * φ.partialValue G.incl x y i := fun i => by
    simp only [partialValue, eval]
    rw [show fderiv ℝ (φ.mul ψ).outer ((φ.mul ψ).values G.incl x y) = _ from hd.fderiv]
    change φ.outer (L ((φ.mul ψ).values G.incl x y)) *
        fderiv ℝ ψ.outer (ψ.values G.incl x y) (R (Pi.single (Fin.castAdd ψ.arity i) 1)) +
      ψ.outer (R ((φ.mul ψ).values G.incl x y)) *
        fderiv ℝ φ.outer (φ.values G.incl x y) (L (Pi.single (Fin.castAdd ψ.arity i) 1)) = _
    rw [hl, hr, hl1, hr0, map_zero, mul_zero, zero_add]
  have hpr : ∀ i, (φ.mul ψ).partialValue G.incl x y (Fin.natAdd φ.arity i) =
      φ.eval G.incl x y * ψ.partialValue G.incl x y i := fun i => by
    simp only [partialValue, eval]
    rw [show fderiv ℝ (φ.mul ψ).outer ((φ.mul ψ).values G.incl x y) = _ from hd.fderiv]
    change φ.outer (L ((φ.mul ψ).values G.incl x y)) *
        fderiv ℝ ψ.outer (ψ.values G.incl x y) (R (Pi.single (Fin.natAdd φ.arity i) 1)) +
      ψ.outer (R ((φ.mul ψ).values G.incl x y)) *
        fderiv ℝ φ.outer (φ.values G.incl x y) (L (Pi.single (Fin.natAdd φ.arity i) 1)) = _
    rw [hl, hr, hl0, hr1, map_zero, mul_zero, add_zero]
  simp only [covector]
  rw [show ∑ i, (φ.mul ψ).partialValue G.incl x y i • ((φ.mul ψ).arg i).covector G x y =
    _ from Fin.sum_univ_add _]
  simp only [hpl, hpr, Finset.smul_sum, smul_smul]
  refine (add_comm _ _).trans ?_
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp [PointFunction.mul]

/-- The chain rule for the differentials. -/
theorem covector_comp (G : GaugeData n M N) {φ : PointFunction k m M N}
    (hφ : φ.IsSmooth (n := n)) {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (x : Fin k → M)
    (y : Fin m → N) :
    (φ.comp θ).covector G x y = deriv θ (φ.eval G.incl x y) • φ.covector G x y := by
  simp only [covector, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  change fderiv ℝ (θ ∘ φ.outer) (φ.values G.incl x y) (Pi.single (M := fun _ : Fin φ.arity => ℝ) i 1) =
    deriv θ (φ.outer (φ.values G.incl x y)) * φ.partialValue G.incl x y i
  rw [fderiv_comp _ (hθ _) (hφ.outer.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rfl

/-- **The differential in a product of charts.** -/
theorem hasFDerivAt_eval {G : GaugeData n M N} (hincl : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl)
    {φ : PointFunction k m M N} (hφ : φ.IsSmooth (n := n)) {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) :
    ∃ L : ConfigurationVector n k m →L[ℝ] ℝ,
      HasFDerivAt (fun u => φ.eval G.incl (configurationBulkPoint c u)
        (configurationBoundaryPoint e u)) L u ∧
      ∀ w, L w = φ.covector G (configurationBulkPoint c u) (configurationBoundaryPoint e u)
        ![chartTangent c e u w] := by
  have hpt := hasMFDerivAt_configurationPoint (k := k) (m := m) hincl hu
  have harg : ∀ i, ∃ L : ConfigurationVector n k m →L[ℝ] ℝ,
      HasFDerivAt (fun u => (φ.arg i).eval G.incl (configurationBulkPoint c u)
        (configurationBoundaryPoint e u)) L u ∧
      ∀ w, L w = (φ.arg i).covector G (configurationBulkPoint c u)
        (configurationBoundaryPoint e u) ![chartTangent c e u w] := by
    intro i
    have hreg := hφ.arg i
    generalize φ.arg i = a at hreg ⊢
    rcases a with ⟨p, h⟩ | ⟨b, h⟩
    · have hh : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) h (configurationPoint G.incl
          (configurationBulkPoint c u) (configurationBoundaryPoint e u) p) :=
        (hreg _).mdifferentiableAt (by simp)
      refine ⟨_, hasMFDerivAt_iff_hasFDerivAt.1 (hh.hasMFDerivAt.comp u (hpt p)), fun w => ?_⟩
      refine (Manifold.differential_apply hh _).symm.trans ?_
      exact congrArg (Manifold.differential (𝓡∂ (n + 1)) h _) (funext fun j => by fin_cases j; rfl)
    · have hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) h (configurationBoundaryPoint e u b) :=
        (hreg _).mdifferentiableAt (by simp)
      refine ⟨_, hasMFDerivAt_iff_hasFDerivAt.1
        (hh.hasMFDerivAt.comp u (hasMFDerivAt_configurationBoundaryPoint hu b)), fun w => ?_⟩
      refine (Manifold.differential_apply hh _).symm.trans ?_
      exact congrArg (Manifold.differential (𝓡 n) h _) (funext fun j => by fin_cases j; rfl)
  choose L hL hLw using harg
  refine ⟨(fderiv ℝ φ.outer (φ.values G.incl (configurationBulkPoint c u)
    (configurationBoundaryPoint e u))).comp (ContinuousLinearMap.pi L),
    ((hφ.outer.differentiable (by simp)) _).hasFDerivAt.comp u (hasFDerivAt_pi.2 hL), fun w => ?_⟩
  rw [covector, ContinuousAlternatingMap.sum_apply, ContinuousLinearMap.comp_apply,
    pi_eq_sum_univ' (ContinuousLinearMap.pi L w), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.pi_apply, hLw,
    smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- The value is smooth in a product of charts. -/
theorem contDiffAt_eval {incl : N → M} (hincl : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ incl)
    {φ : PointFunction k m M N} (hφ : φ.IsSmooth (n := n)) {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) :
    ContDiffAt ℝ ∞ (fun u => φ.eval incl (configurationBulkPoint c u)
      (configurationBoundaryPoint e u)) u := by
  refine hφ.outer.contDiffAt.comp u (contDiffAt_pi.2 fun i => ?_)
  have hreg := hφ.arg i
  simp only [values]
  generalize φ.arg i = a at hreg ⊢
  rcases a with ⟨p, h⟩ | ⟨b, h⟩
  · exact contMDiffAt_iff_contDiffAt.1
      ((hreg _).comp u (contMDiffAt_configurationPoint hincl hu p))
  · exact contMDiffAt_iff_contDiffAt.1
      ((hreg _).comp u (contMDiffAt_configurationBoundaryPoint hu b))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The value is continuous in the configuration. -/
theorem continuous_eval {incl : N → M} (hincl : Continuous incl) {φ : PointFunction k m M N}
    (hφ : φ.IsSmooth (n := n)) :
    Continuous fun z : (Fin k → M) × (Fin m → N) => φ.eval incl z.1 z.2 := by
  refine hφ.outer.continuous.comp (continuous_pi fun i => ?_)
  have hreg := hφ.arg i
  simp only [values]
  generalize φ.arg i = a at hreg ⊢
  rcases a with ⟨p, h⟩ | ⟨b, h⟩
  · refine hreg.continuous.comp ?_
    rcases p with v | b
    · exact (continuous_apply v).comp continuous_fst
    · exact hincl.comp ((continuous_apply b).comp continuous_snd)
  · exact hreg.continuous.comp ((continuous_apply b).comp continuous_snd)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The derivatives in the arguments are continuous in the configuration. -/
theorem continuous_partialValue {incl : N → M} (hincl : Continuous incl)
    {φ : PointFunction k m M N} (hφ : φ.IsSmooth (n := n)) (i : Fin φ.arity) :
    Continuous fun z : (Fin k → M) × (Fin m → N) => φ.partialValue incl z.1 z.2 i := by
  let ψ : PointFunction k m M N :=
    ⟨φ.arity, φ.arg, fun v => fderiv ℝ φ.outer v (Pi.single i 1)⟩
  exact continuous_eval (n := n) hincl (φ := ψ)
    ⟨hφ.arg, (hφ.outer.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩

end PointFunction

section Integrable

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- A continuous weight keeps integrability. -/
theorem IsConfigurationIntegrable.mul_continuous
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) {χ : (Fin k → M) × (Fin m → N) → ℝ}
    (hχ : Continuous χ) :
    IsConfigurationIntegrable oM oN fun x y w => (χ (x, y) : ℂ) * F x y w := by
  refine ⟨hF.1.mul fun x y => (χ (x, y) : ℂ), fun c e => ?_⟩
  obtain ⟨R, hR⟩ := (isCompact_range hχ).exists_bound_of_continuousOn continuousOn_id
  have hpts : ContinuousOn (fun u => χ (configurationBulkPoint c u,
      configurationBoundaryPoint e u)) (configurationBox (n := n) c e) :=
    hχ.comp_continuousOn ((continuousOn_pi.2 continuousOn_configurationBulkPoint).prodMk
      (continuousOn_pi.2 continuousOn_configurationBoundaryPoint))
  have hsub : configurationTarget (n := n) c e ⊆ configurationBox c e :=
    fun u hu => ⟨hu.1, hu.2.1⟩
  have h := (hF.2 c e).bdd_mul (Complex.continuous_ofReal.comp_continuousOn
    (hpts.mono hsub) |>.aestronglyMeasurable measurableSet_target) (c := R)
    (Eventually.of_forall fun u => by
      rw [Function.comp_apply, Complex.norm_real]
      exact hR _ (mem_range_self _))
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [configurationIntegrand, Function.comp_apply]
  exact mul_left_comm _ _ _

end Integrable

/-- A finite sum as first factor of a product. -/
theorem wedgeValue_cons_finsetSum {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℕ}
    (T : Finset J) (r : J → ℝ) (a : J → V [⋀^Fin q]→L[ℝ] ℝ) (l : List (HomForm V)) {d : ℕ}
    (w : Fin d → V) :
    wedgeValue (⟨q, ∑ i ∈ T, r i • a i⟩ :: l) w =
      ∑ i ∈ T, r i * wedgeValue (⟨q, a i⟩ :: l) w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact wedgeValue_eq_zero_of_mem (List.mem_cons_self ..) w
  | insert j T hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    refine (wedgeValue_add [] l (r j • a j) (∑ i ∈ T, r i • a i) w).trans ?_
    exact congrArg (· + _) (wedgeValue_smul [] l (r j) (a j) w)

namespace PointFunction

variable {P : PolarisedManifold n} {G : GaugeData n P.M P.N}

/-- The product of the differential of a smooth function with regular factors is absolutely
integrable over configurations. -/
theorem isConfigurationIntegrable_covector (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) {φ : PointFunction k m P.M P.N}
    (hφ : φ.IsSmooth (n := n)) (L : List (PointFactor n k m P.M P.N))
    (hL : ∀ j ∈ L, j.IsRegular) (ς : ℂ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (fun x y w =>
      ς * (wedgeValue (⟨1, φ.covector G x y⟩ :: L.map fun j => (⟨j.degree, j.value G x y⟩ :
        HomForm (ConfigurationVector n k m))) w : ℂ)) := by
  have hL' : ∀ i, ∀ j ∈ (φ.arg i).factor :: L, j.IsRegular := fun i j hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact PointArgument.isRegular_factor (hφ.arg i)
    · exact hL j hj
  have hcont : Continuous G.incl := hincl ▸ P.smooth_incl.continuous
  have hterm : ∀ i, IsConfigurationIntegrable P.orientation P.boundaryOrientation (fun x y w =>
      (φ.partialValue G.incl x y i : ℂ) * (ς * (wedgeValue (((φ.arg i).factor :: L).map fun j =>
        (⟨j.degree, j.value G x y⟩ : HomForm (ConfigurationVector n k m))) w : ℂ))) := fun i =>
    IsConfigurationIntegrable.mul_continuous
      (χ := fun z => φ.partialValue G.incl z.1 z.2 i)
      (isConfigurationIntegrable_regular hincl heta ((φ.arg i).factor :: L) (hL' i) ς)
      (continuous_partialValue hcont hφ i)
  refine Eq.mp (congrArg _ (funext fun x => funext fun y => funext fun w => ?_))
    (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
      Finset.univ _ fun i _ => hterm i).1
  symm
  rw [covector, wedgeValue_cons_finsetSum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_cons, PointArgument.factor_value]
  ring

end PointFunction

end BVBFV
