import Canon.Bordism.UnitaryTQFT
import Canon.Lemmas.Bordism.Dagger

/-!
# The form of the empty manifold in a unitary theory

A field theory identifies the module of the empty manifold with the scalars.  If the theory is unitary,
the form on this module is the standard one, `⟨a, b⟩ = star a * b`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace BordismB.TQFT

variable {m : ℕ} {A : Type u} [CommRing A]

/-- The identification of the scalars with the module of the empty manifold is injective. -/
theorem ε_injective (Z : TQFT m (ModuleCat.{u} A)) :
    Function.Injective fun a : A => (ε Z.toFunctor).hom a := fun a b hab => by
  have h₁ := congrArg (fun v => ((η Z.toFunctor).hom v : A)) hab
  have h₂ : ∀ a : A, (η Z.toFunctor).hom ((ε Z.toFunctor).hom a) = a := fun a =>
    congrArg (fun f : 𝟙_ (ModuleCat.{u} A) ⟶ 𝟙_ (ModuleCat.{u} A) => (f.hom a : A))
      (Functor.Monoidal.ε_η Z.toFunctor)
  exact (h₂ a).symm.trans (h₁.trans (h₂ b))

/-- In a unitary theory the form of the empty manifold, whose module is the scalars, is the standard
form `⟨a, b⟩ = star a * b`. -/
theorem IsUnitary.form_unit [StarRing A] {Z : TQFT m (ModuleCat.{u} A)}
    {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[A] Z.obj S →ₗ[A] A} (hZ : Z.IsUnitary h)
    (a b : A) : h (𝟙_ (ClosedOrientedManifold m)) ((ε Z.toFunctor).hom a) ((ε Z.toFunctor).hom b) =
      star a * b := by
  have hid : ∀ v : Z.obj (𝟙_ (ClosedOrientedManifold m)),
      (Z.map (𝟙 (𝟙_ (ClosedOrientedManifold m)))).hom v = v := fun v =>
    congrArg (fun f : Z.obj (𝟙_ (ClosedOrientedManifold m)) ⟶ _ => f.hom v) (Z.toFunctor.map_id _)
  have key := hZ.map_reverse_vector (𝟙 (𝟙_ (ClosedOrientedManifold m))) ((ε Z.toFunctor).hom b)
  rw [Hom.reverse_id_eq, hid, hid] at key
  have ha : (ε Z.toFunctor).hom a = a • (ε Z.toFunctor).hom (1 : A) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [ha, LinearMap.map_smulₛₗ, LinearMap.smul_apply, ← ε_injective Z key, smul_eq_mul,
    starRingEnd_apply]

end BordismB.TQFT
