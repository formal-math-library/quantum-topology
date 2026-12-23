import Canon.Algebra.Vertex.Conformal.Basic
import Canon.Algebra.Vertex.FreeBoson.HigherGenus
import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Dual.Defs

open Complex ConformalFieldTheory
open scoped ContDiff Manifold

noncomputable section

structure ProjectiveConnection (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] where
  coeff : atlas ℂ X → ℂ → ℂ
  coeff_eq_zero : ∀ (e : atlas ℂ X) (z : ℂ), z ∉ e.1.target → coeff e z = 0
  differentiableOn : ∀ e : atlas ℂ X, DifferentiableOn ℂ (coeff e) e.1.target
  transform : ∀ (e e' : atlas ℂ X) (w : ℂ), w ∈ (e'.1.symm.trans e.1).source →
    coeff e' w = coeff e ((e.1 ∘ e'.1.symm) w) * deriv (e.1 ∘ e'.1.symm) w ^ 2 -
      1 / 2 * schwarzian (e.1 ∘ e'.1.symm) w

namespace VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def virasoroGenerator (T : VertexOperator ℂ V) (ξ : LaurentSeries ℂ) : Module.End ℂ V :=
  -HVertexOperator.coeff (ξ • T) (-1)

end VertexOperator

namespace CFT

variable {ι : Type} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def RadialQuantization.capBras (R : RadialQuantization ι H) : Submodule ℂ (Module.Dual ℂ H) :=
  Submodule.span ℂ {φ | ∃ (n : ℕ) (q : Fin n → ι) (z : Fin n → ℂ), (∀ i, 1 < ‖z i‖) ∧
    StrictAnti (fun i => ‖z i‖) ∧
    φ = innerₛₗ ℂ R.vacuum ∘ₗ (List.ofFn fun i => R.op (q i) (z i)).prod}

structure SurfaceState (P : PathIntegral ι X) (c : BoundaryCoordinates X 1)
    (R : RadialQuantization ι H) where
  state : R.capBras →ₗ[ℂ] ℂ
  nPointFunction_eq : ∀ (n : ℕ) (q : Fin n → ι) (z : Fin n → ℂ) (hz : ∀ i, 1 < ‖z i‖)
    (hz' : StrictAnti (fun i => ‖z i‖)),
    nPointFunction P q (fun i => (c.coord 0).symm (z i)⁻¹) =
      state ⟨_, Submodule.subset_span ⟨n, q, z, hz, hz', rfl⟩⟩

structure DensityMatrix (P : PathIntegral ι X) (c : BoundaryCoordinates X 2)
    (R : RadialQuantization ι H) where
  density : R.capBras →ₗ[ℂ] R.capBras →ₗ[ℂ] ℂ
  nPointFunction_eq : ∀ (m n : ℕ) (q : Fin m → ι) (z : Fin m → ℂ) (q' : Fin n → ι)
    (z' : Fin n → ℂ) (hz : ∀ i, 1 < ‖z i‖) (hz' : StrictAnti (fun i => ‖z i‖))
    (hw : ∀ j, 1 < ‖z' j‖) (hw' : StrictAnti (fun j => ‖z' j‖)),
    nPointFunction P (Fin.append q q')
        (Fin.append (fun i => (c.coord 0).symm (z i)⁻¹) (fun j => (c.coord 1).symm (z' j)⁻¹)) =
      density ⟨_, Submodule.subset_span ⟨m, q, z, hz, hz', rfl⟩⟩
        ⟨_, Submodule.subset_span ⟨n, q', z', hw, hw', rfl⟩⟩

end CFT
