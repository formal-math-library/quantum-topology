import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Maximal.Defs

universe u v w

namespace MvPolynomial

variable (k : Type u) {σ : Type v} [Field k]

def IsAffineAlgebraicSet (X : Set (σ → k)) : Prop :=
  ∃ I : Ideal (MvPolynomial σ k), zeroLocus k I = X

abbrev CoordinateRing (X : Set (σ → k)) : Type (max u v) :=
  MvPolynomial σ k ⧸ vanishingIdeal k X

namespace CoordinateRing

variable {k} {X : Set (σ → k)}

noncomputable def character (x : X) : CoordinateRing k X →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (aeval (x : σ → k)) fun _ hp => hp x x.2

noncomputable def toMaximalSpectrum (x : X) : MaximalSpectrum (CoordinateRing k X) where
  asIdeal := RingHom.ker (character x)
  isMaximal := RingHom.ker_isMaximal_of_surjective _ fun c =>
    ⟨algebraMap k _ c, (character x).commutes c⟩

end CoordinateRing

end MvPolynomial

namespace Representation

variable {R : Type u} {G : Type v} {N : Type w} [CommRing R] [Group G] [AddCommGroup N]
  [Module R N]

structure ReynoldsOperator (ρ : Representation R G N) where
  toLinearMap : N →ₗ[R] N
  isProj : LinearMap.IsProj ρ.invariants toLinearMap
  map_apply : ∀ (g : G) (v : N), toLinearMap (ρ g v) = toLinearMap v
  ker_le : LinearMap.ker toLinearMap ≤ Coinvariants.ker ρ

structure NaturalReynoldsOperator (ρ : Representation R G N) extends ReynoldsOperator ρ where
  natural : ∀ (N' : Type w) [AddCommGroup N'] [Module R N'] (ρ' : Representation R G N')
    (φ' : ReynoldsOperator ρ') (f : N →ₗ[R] N'), (∀ (g : G) (v : N), f (ρ g v) = ρ' g (f v)) →
    φ'.toLinearMap ∘ₗ f = f ∘ₗ toLinearMap
  map_mul : ∀ μ : N →ₗ[R] N →ₗ[R] N, (∀ (g : G) (a b : N), ρ g (μ a b) = μ (ρ g a) (ρ g b)) →
    ∀ x ∈ ρ.invariants, ∀ y : N,
      toLinearMap (μ x y) = μ x (toLinearMap y) ∧ toLinearMap (μ y x) = μ (toLinearMap y) x

end Representation
