/-
Stable Hamiltonian structures on three-manifolds.
-/
import Canon.Manifold.DifferentialForm
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Stable Hamiltonian structures

A stable Hamiltonian structure on a three-manifold is a one-form `α` and a closed two-form `η` with
a vector field `R` such that `α(R) = 1` and `R` is in the kernels of `η` and `dα`.  A complex
structure `J` on `ker α`, extended by zero on `R`, gives an almost complex structure on the product
with the line.  A contact form `α` with its Reeb field is the case `η = dα`.

## Main definitions

* `EmbeddedContact.IsStableStructure α η R J`: these data.
* `EmbeddedContact.invariantStructure α R J`: the almost complex structure on the product with the
  line.
-/

open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The endomorphisms `J` of the tangent spaces are smooth. -/
def IsSmoothEndomorphism (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) : Prop :=
  ∀ x₀ : M, ContDiffOn ℝ ∞
    (fun z : EuclideanSpace ℝ (Fin 3) =>
      let x := (extChartAt (𝓡 3) x₀).symm z
      (tangentCoordChange (𝓡 3) x x₀ x).comp
        ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J x).comp
          (tangentCoordChange (𝓡 3) x₀ x x)))
    (extChartAt (𝓡 3) x₀).target

/-- The forms `α` and `η` are a stable Hamiltonian structure with the field `R`, and `J` is a
compatible complex structure on `ker α`, extended by zero on `R`. -/
structure IsStableStructure (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (R : (x : M) → TangentSpace (𝓡 3) x)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) : Prop where
  isSmoothForm : Manifold.IsSmoothForm (𝓡 3) α
  isSmoothForm_area : Manifold.IsSmoothForm (𝓡 3) η
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, R x⟩ : TangentBundle (𝓡 3) M)
  isSmoothEndomorphism : IsSmoothEndomorphism J
  extDeriv_area (x : M) : Manifold.extDeriv (𝓡 3) η x = 0
  form_field (x : M) : α x (fun _ => R x) = 1
  extDeriv_field (x : M) (v : TangentSpace (𝓡 3) x) : Manifold.extDeriv (𝓡 3) α x ![R x, v] = 0
  area_field (x : M) (v : TangentSpace (𝓡 3) x) : η x ![R x, v] = 0
  complex_field (x : M) : J x (R x) = 0
  form_complex (x : M) (v : TangentSpace (𝓡 3) x) : α x (fun _ => J x v) = 0
  complex_complex (x : M) (v : TangentSpace (𝓡 3) x) : α x (fun _ => v) = 0 → J x (J x v) = -v
  area_pos (x : M) (v : TangentSpace (𝓡 3) x) : α x (fun _ => v) = 0 → v ≠ 0 →
    0 < η x ![v, J x v]

/-- The structure `(a, v) ↦ (-α v, a R + J v)` of the product with the line at a point over `x`. -/
def invariantStructure (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (R : (x : M) → TangentSpace (𝓡 3) x)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (x : M) :
    ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (-((show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from α x).toContinuousLinearMap 0 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight
        (show EuclideanSpace ℝ (Fin 3) from R x) +
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J x).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))

end EmbeddedContact
