/-
Unitary representations of compact Lie groups with a projection to the Lie algebra.
-/
import Canon.Lemmas.ChernSimons.Universal.Frames
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal

/-!
# Framing representations

A framing representation of a Lie group is a smooth unitary representation on a finite-dimensional
inner product space with an immersed image, together with an equivariant projection of the
operators to the Lie algebra that is injective on `P ↦ P ∘ 𝔤` for every positive invertible `P`.
-/

open ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- A faithful unitary representation of `G` on `ℂ^n` with a projection to the Lie algebra. -/
structure FrameRep where
  /-- The degree. -/
  n : ℕ
  /-- The representation. -/
  rep : G →* (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
  /-- It is smooth. -/
  contMDiff_rep : ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∞ rep
  /-- It is faithful. -/
  injective : Function.Injective rep
  /-- It is unitary. -/
  star_mul_self : ∀ g, star (rep g) * rep g = 1
  /-- Its differential at the identity. -/
  deriv : GroupLieAlgebra I G →L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
  /-- The differential is that of the representation. -/
  hasMFDerivAt_rep : HasMFDerivAt I
    𝓘(ℝ, EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) rep 1 deriv
  /-- The differential intertwines the adjoint action with conjugation. -/
  deriv_adjoint : ∀ (g : G) (ξ : GroupLieAlgebra I G),
    deriv (LieGroup.adjoint I G g ξ) = rep g * deriv ξ * rep g⁻¹
  /-- The projection of the operators to the Lie algebra. -/
  proj : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ] E
  /-- It is left inverse to the differential. -/
  proj_deriv : ∀ ξ, proj (deriv ξ) = ξ
  /-- It is equivariant. -/
  proj_conj : ∀ (g : G) (X : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
    proj (rep g * X * rep g⁻¹) = LieGroup.adjoint I G g (proj X)
  /-- It vanishes on self-adjoint operators. -/
  proj_selfAdjoint : ∀ X, IsSelfAdjoint X → proj X = 0
  /-- It stays injective on the Lie algebra after multiplying by a positive invertible operator. -/
  proj_mul_injective : ∀ P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
    IsStrictlyPositive P → Function.Injective fun ξ => proj (P * deriv ξ)

end ChernSimons.Universal
