import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric.Proofs
import Canon.Lemmas.Lie.TrigonometricRMatrix.InnerMonodromy

/-!
# The trigonometric solutions equivalent to those of triples

A trigonometric solution is equivalent to the solution of a triple of the extended diagram exactly
when the automorphisms through which the generators of its group of poles act on it lie on entire
families of automorphisms through the identity.

## Main results

* `FurtherTheorems.TwistedTrigonometric.exists_isHolomorphicallyEquivalent_iff`: the solutions
  equivalent to one of a triple.
-/

noncomputable section

open TensorProduct Module Filter Set
open LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld

namespace FurtherTheorems.TwistedTrigonometric

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  {b : (rootSystem H).Base} {θ : H.root} {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {E F : Option b.support → g}

/-- **The solutions equivalent to those of triples.**  A nondegenerate trigonometric solution is
holomorphically equivalent to the solution of a triple exactly when the automorphisms through which
the generators of its group of poles act on it lie on entire families through the identity. -/
theorem exists_isHolomorphicallyEquivalent_iff (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1) {r : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ)
    (htrig : IsTrigonometric r) :
    (∃ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (e : Dual ℂ H → g)
        (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
          rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
        IsNormalisedRootVectors B H e ∧ IsTripleIsomorphism T E F ϑ ∧
          IsCompatibleCartanPart T r₀ ∧
          IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀)) ↔
      ∀ (p : ℂ) (A : g ≃ₗ⁅ℂ⁆ g), poleSet r = AddSubgroup.zmultiples p →
        ((fun u => r (u + p)) =ᶠ[codiscrete ℂ]
          fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u)) →
        ∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
          (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) ∧ φ 1 = A :=
  ⟨fun ⟨_, _, _, _, he, hϑ, hr₀, heq⟩ _ _ _ hA ↦ exists_path_of_isHolomorphicallyEquivalent hB
      hB_symm hB_inv hEF he hϑ hr₀ hr.1 heq hA,
    (trigonometric_classification_proved B hB hB_symm hB_inv H b θ hθ E F hEF).2.2.2.2.1
      r hr hnd htrig⟩

end FurtherTheorems.TwistedTrigonometric

end
