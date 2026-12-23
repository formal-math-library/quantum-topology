import Canon.Geometry.Manifold.Instances.Stiefel
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace StiefelRegimeProbe

open Matrix ContinuousMap

/-- At the target `SO(n)` the setoid relates two maps `X → SO(n)` exactly when they are freely
homotopic. -/
theorem homotopicSetoid_so_iff (X : Type*) [TopologicalSpace X] (n : ℕ)
    (f g : C(X, specialOrthogonalGroup (Fin n) ℝ)) :
    (homotopicSetoid X (specialOrthogonalGroup (Fin n) ℝ)) f g ↔ f.Homotopic g :=
  Iff.rfl

/-- At the target group `SO(n)` the congruence relates two maps `X → SO(n)` exactly when they are
freely homotopic. -/
theorem homotopicCon_so_iff (X : Type*) [TopologicalSpace X] (n : ℕ)
    (f g : C(X, specialOrthogonalGroup (Fin n) ℝ)) :
    homotopicCon X (specialOrthogonalGroup (Fin n) ℝ) f g ↔ f.Homotopic g :=
  Iff.rfl

/-- In the group `[X, SO(n)]` the product of the classes of `f` and `g` is the class of the
pointwise product `x ↦ f(x) g(x)`. -/
theorem so_mk_mul_mk (X : Type*) [TopologicalSpace X] (n : ℕ)
    (f g : C(X, specialOrthogonalGroup (Fin n) ℝ)) :
    (Quotient.mk (homotopicSetoid X _) f * Quotient.mk (homotopicSetoid X _) g :
        HomotopyClasses X (specialOrthogonalGroup (Fin n) ℝ)) =
      Quotient.mk (homotopicSetoid X _) (f * g) :=
  rfl

/-- In the group `[X, U(n)]` the product of the classes of `f` and `g` is the class of the
pointwise product `x ↦ f(x) g(x)`. -/
theorem unitary_mk_mul_mk (X : Type*) [TopologicalSpace X] (n : ℕ)
    (f g : C(X, unitaryGroup (Fin n) ℂ)) :
    (Quotient.mk (homotopicSetoid X _) f * Quotient.mk (homotopicSetoid X _) g :
        HomotopyClasses X (unitaryGroup (Fin n) ℂ)) =
      Quotient.mk (homotopicSetoid X _) (f * g) :=
  rfl

/-- For `n ≤ k` the space `V_n(ℝᵏ)` of orthonormal `n`-frames of `ℝᵏ` is nonempty: the first `n`
standard basis vectors form such a frame. -/
theorem nonempty_of_le {n k : ℕ} (h : n ≤ k) :
    Nonempty (OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin k)) n) :=
  ⟨⟨fun i => EuclideanSpace.basisFun (Fin k) ℝ (Fin.castLE h i),
    (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.comp _ (Fin.castLE_injective h)⟩⟩

end StiefelRegimeProbe
