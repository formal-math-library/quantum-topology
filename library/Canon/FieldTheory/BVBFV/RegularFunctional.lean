/-
Regular functionals of the fields of abelian BF theory.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.FieldTheory.BVBFV.ConfigurationIntegral

/-!
# Regular functionals

The functionals called regular here are series of integrals of products of boundary fields
against smooth kernels on powers of the boundary; they are the distributional functionals with
smooth kernels, as they occur in abelian BF theory.  As a formal function of residual and
boundary fields it has, for given residual arguments and given degrees of the boundary arguments,
a complex smooth form on `N ^ m` as kernel, and its value is the integral of the kernel times the
fields over all `m`-tuples of boundary points.

## Main definitions

* `BVBFV.boundaryPowerIntegral oM oN F`: the integral over all tuples of points of `N`.
* `BVBFV.IsRegular f`: the formal function is regular.
-/

open scoped Manifold ContDiff
open MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The integral over all `m`-tuples of points of the boundary of a form of top degree on `N ^ m`,
oriented as the product in the order of the entries: the integrand of
`BVBFV.configurationIntegral` for no bulk points, over whole products of charts, so that tuples
with equal entries, which matter in dimension zero, are included. -/
def boundaryPowerIntegral (P : PolarisedManifold n) {m : ℕ}
    (F : (Fin 0 → P.M) → (Fin m → P.N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ) : ℂ :=
  ∑ᶠ ce : (Fin 0 → P.M) × (Fin m → P.N),
    ∫ u in {u : (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) × (Fin m → EuclideanSpace ℝ (Fin n)) |
        ∀ v, u.2 v ∈ (extChartAt (𝓡 n) (ce.2 v)).target},
      configurationIntegrand P.orientation P.boundaryOrientation F ce.1 ce.2 u

/-- The tangent vectors of `N ^ m` as vectors of configurations without bulk points. -/
abbrev PowerVector (n m : ℕ) : Type :=
  Fin m → EuclideanSpace ℝ (Fin n)

/-- The field at the `k`-th entry, as an alternating form on the vectors of `N ^ m` at `y`. -/
def fieldAt {m : ℕ} (i : Fin m → (boundaryFields P).Index)
    (β : ∀ k, (boundaryFields P).space (i k)) (y : Fin m → P.N) (k : Fin m) :
    HomForm (PowerVector n m) :=
  match i k, β k with
  | Sum.inl q, a => ⟨q, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
      a.1 (y k)).compContinuousLinearMap (ContinuousLinearMap.proj k)⟩
  | Sum.inr q, a => ⟨q, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
      a.1 (y k)).compContinuousLinearMap (ContinuousLinearMap.proj k)⟩

/-- A real form of degree `q` on `N ^ m`, given pointwise, is smooth in the products of charts. -/
def IsSmoothKernel {m q : ℕ} (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ c : Fin m → P.N, ContDiffOn ℝ ∞
    (fun u : PowerVector n m =>
      (γ fun v => (extChartAt (𝓡 n) (c v)).symm (u v)).compContinuousLinearMap
        (ContinuousLinearMap.pi fun v =>
          (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
            tangentCoordChange (𝓡 n) (c v) ((extChartAt (𝓡 n) (c v)).symm (u v))
              ((extChartAt (𝓡 n) (c v)).symm (u v))).comp (ContinuousLinearMap.proj v)))
    {u | ∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target}

/-- The formal function `f` of residual and boundary fields has **smooth kernels**: for every
list `r` of residual arguments and every list `i` of kinds of boundary fields there are smooth
real forms `γ`, `γ'` on `N ^ m` of one degree such that the value of `f` on `r` followed by
boundary fields `β` of these kinds is the integral over `N ^ m` of
`(γ + I γ') ∧ π₁*β 1 ∧ ⋯ ∧ πₘ*β m`.  The states of abelian BF theory have such kernels. -/
def IsRegular {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) : Prop :=
  f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ ∧
    ∀ (r : List (GradedSpace.ofDegrees V).Point) (m : ℕ)
      (i : Fin m → (boundaryFields P).Index),
      ∃ (q : ℕ) (γ γ' : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ),
        IsSmoothKernel γ ∧ IsSmoothKernel γ' ∧
        ∀ β : ∀ k, (boundaryFields P).space (i k),
          f (r.map (fun x => ⟨Sum.inl x.1, x.2⟩) ++ List.ofFn fun k => ⟨Sum.inr (i k), β k⟩) =
            boundaryPowerIntegral P fun _ y w =>
              (wedgeValue (⟨q, γ y⟩ :: List.ofFn (fieldAt i β y)) fun a => (w a).2 : ℂ) +
                Complex.I *
                  (wedgeValue (⟨q, γ' y⟩ :: List.ofFn (fieldAt i β y)) fun a => (w a).2 : ℂ)

end BVBFV
