import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Affine spaces modulo a group

The algebra beneath spaces of connections modulo gauge: the translate of a subspace in an affine
space, its orbit space for a group action, the classes of zeros of a map and the index of a
family of linear maps.
-/

namespace InstantonFloer

variable {Ω 𝒜 𝒢 Λ : Type} [AddCommGroup Ω] [Module ℝ Ω] [AddTorsor Ω 𝒜] [Group 𝒢]
  [MulAction 𝒢 𝒜] [AddCommGroup Λ]

/-- The points `A` of the affine space with `A - A₀` in the subspace `W`. -/
def connectionSpace (A₀ : 𝒜) (W : Submodule ℝ Ω) : Set 𝒜 := {A | A -ᵥ A₀ ∈ W}

variable (𝒢) in
/-- The translate `A₀ + W` with two points identified when they lie in one orbit of `𝒢`. -/
abbrev OrbitSpace (A₀ : 𝒜) (W : Submodule ℝ Ω) : Type :=
  Quotient (Setoid.comap (Subtype.val : connectionSpace A₀ W → 𝒜) (MulAction.orbitRel 𝒢 𝒜))

variable (𝒢) in
/-- The classes in the orbit space with a representative at which `curv + pert` vanishes. -/
def zeroClasses (A₀ : 𝒜) (W : Submodule ℝ Ω) (curv pert : 𝒜 → Λ) : Set (OrbitSpace 𝒢 A₀ W) :=
  {b | ∃ A, Quotient.mk _ A = b ∧ curv A.1 + pert A.1 = 0}

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The index `dim ker - dim coker` of the linear map `D A` of a family `D`. -/
noncomputable def relativeGrading (D : 𝒜 → E →ₗ[ℝ] F) (A : 𝒜) : ℤ :=
  (D A).index

end InstantonFloer
