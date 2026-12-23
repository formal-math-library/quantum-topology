/-
The action of a group of automorphisms on derivations.
-/
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Derivation.Lie

/-!
# The action on derivations

A group that acts on a commutative algebra by automorphisms acts on its derivations by conjugation,
and this respects the Lie bracket.
-/

noncomputable section

namespace ComplementaryLemmas

variable {k G A : Type*} [CommRing k] [Group G] [CommRing A] [Algebra k A] (σ : G →* (A ≃ₐ[k] A))

/-- The action on the derivations by conjugation. -/
def derivationRepresentation : Representation k G (Derivation k A A) where
  toFun g :=
    { toFun D := Derivation.mk' ((σ g).toLinearMap ∘ₗ (D : A →ₗ[k] A) ∘ₗ (σ g⁻¹).toLinearMap)
        fun a b ↦ by simp
      map_add' D E := by ext; simp
      map_smul' c D := by ext; simp }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_inv_rev]

/-- The values of the action. -/
theorem derivationRepresentation_apply (g : G) (D : Derivation k A A) (a : A) :
    derivationRepresentation σ g D a = σ g (D ((σ g).symm a)) :=
  congrArg (fun e : A ≃ₐ[k] A ↦ σ g (D (e a))) (map_inv σ g)

/-- The action respects the bracket. -/
theorem derivationRepresentation_lie (g : G) (D E : Derivation k A A) :
    derivationRepresentation σ g ⁅D, E⁆ =
      ⁅derivationRepresentation σ g D, derivationRepresentation σ g E⁆ :=
  Derivation.ext fun a ↦ by simp [derivationRepresentation_apply, Derivation.commutator_apply]

end ComplementaryLemmas
