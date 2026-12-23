import Canon.AlgebraicTopology.TQFT.SmoothCob
import Canon.AlgebraicTopology.TQFT.LinearRepresentation.BasedOn


open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold
open scoped TensorProduct

noncomputable section

universe u v

namespace SmoothCob.TQFT

variable {K : Type v} [Field K] {n : ℕ}

def IsBasedOn (Z : SmoothCob.TQFT.{u, v} K n) (A : Type*) [CommRing A] [Algebra K A]
    (τ : A →ₗ[K] K) : Prop :=
  ∀ (Y : SmoothCob.{u} n) (m : Cobordism (Y ⊗ Y).toManifold Y.toManifold)
    (e : Cobordism (𝟙_ (SmoothCob.{u} n)).toManifold Y.toManifold)
    (c : Cobordism Y.toManifold (𝟙_ (SmoothCob.{u} n)).toManifold),
    m.IsElementary 2 1 → e.IsElementary 0 1 → c.IsElementary 1 0 →
    LinearRepresentation.IsBasedOn Z (m.toClass : Y ⊗ Y ⟶ Y)
      (e.toClass : 𝟙_ (SmoothCob.{u} n) ⟶ Y) (c.toClass : Y ⟶ 𝟙_ (SmoothCob.{u} n)) A τ

def IsSimple (Z : SmoothCob.TQFT.{u, v} K n) : Prop :=
  ∃ l : Kˣ, Z.IsBasedOn K (LinearMap.oneDimFrobeniusCounit l)

def IsNilpotent (Z : SmoothCob.TQFT.{u, v} K n) : Prop :=
  ∃ (A : Type v) (_ : CommRing A) (_ : Algebra K A) (τ : A →ₗ[K] K),
    LinearMap.IsNilpotentFrobenius K τ ∧ Z.IsBasedOn A τ

end SmoothCob.TQFT
