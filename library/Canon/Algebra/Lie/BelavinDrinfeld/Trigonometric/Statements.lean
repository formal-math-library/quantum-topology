import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric
import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric.Twisted
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open TensorProduct Module Set FurtherNotions

namespace LieAlgebra.BelavinDrinfeld

/-- The classification by Belavin and Drinfeld of trigonometric solutions.  For the extended
diagram the graded components `t_j` of the Casimir tensor add up to it and `t_0` is its part on
the Cartan subalgebra, each first set of labels of a triple is independent, the triple acts on
`Δ₁` preserving the sums of coefficients on the first set and has a unique isomorphism, the
tensors built from them do not depend on the root vectors, each gives a nondegenerate
trigonometric solution, and up to equivalence every such solution with inner monodromy is
obtained.  For the Coxeter automorphisms each triple of simple weights has an operator, each such
operator gives a nondegenerate trigonometric solution, and up to equivalence every such solution
is obtained.  These are the automorphisms of finite order with commuting fixed points whose order is
least among all such automorphisms that differ from them by an inner one: this is
`FurtherNotions.isCoxeterAutomorphism_iff`.

First proved or stated (we believe): Belavin–Drinfeld (1982), Solutions of the classical Yang–Baxter equation for simple Lie algebras.
See more: abedin-geometrization-solutions-generalized p.56
Convention: in the exhaustion by r_{T,r₀} every monodromy along a period generating the poles lies in the identity component of the automorphisms. Without this it is false: equivalence keeps the component, and sl₃ has a solution of twisted type A₂⁽²⁾ with an outer one. The last two clauses cover all solutions. A monodromy in the identity component is the value at 1 of an entire family starting at the identity.
Catalogue: qt-thm-w-belavindrinfeld-classification-of-trigonometric
-/
theorem trigonometric_classification {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] (B : LinearMap.BilinForm ℂ g) (hB : B.Nondegenerate)
    (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g) (H : LieSubalgebra ℂ g)
    [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base) (θ : H.root)
    (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (E F : Option b.support → g)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1) :
    (∀ e : Dual ℂ H → g, IsNormalisedRootVectors B H e →
      (∑ j ∈ Finset.range ((b.height θ).toNat + 1),
          coxeterCasimir B b e ((b.height θ).toNat + 1) (j : ZMod ((b.height θ).toNat + 1)) =
        casimirTensor B) ∧
      coxeterCasimir B b e ((b.height θ).toNat + 1) 0 =
        TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) (cartanCasimir B H)) ∧
    (∀ T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ),
      (∃ o, o ∉ T.source) ∧
      LinearIndependent ℂ (fun γ : T.source => extendedSimpleRoot b θ hθ γ) ∧
      (∀ x, IsSourceRoot hθ T.source x →
        ∃ β : H.root, T.Maps x ((IsKilling.rootSystem H).root β)) ∧
      (∀ c c' : T.source → ℕ, IsSourceRoot hθ T.source (∑ γ, c γ • extendedSimpleRoot b θ hθ γ) →
        T.Maps (∑ γ, c γ • extendedSimpleRoot b θ hθ γ) (∑ γ, c' γ • extendedSimpleRoot b θ hθ γ) →
        ∑ γ, c γ = ∑ γ, c' γ) ∧
      ∃! ϑ, IsTripleIsomorphism T E F ϑ) ∧
    (∀ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (e e' : Dual ℂ H → g) ϑ (r₀ : H ⊗[ℂ] H), IsNormalisedRootVectors B H e →
      IsNormalisedRootVectors B H e' → IsTripleIsomorphism T E F ϑ →
      trigonometricRMatrix T e ϑ r₀ = trigonometricRMatrix T e' ϑ r₀) ∧
    (∀ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (e : Dual ℂ H → g) ϑ (r₀ : H ⊗[ℂ] H), IsNormalisedRootVectors B H e →
      IsTripleIsomorphism T E F ϑ → IsCompatibleCartanPart T r₀ →
      IsDifferenceYangBaxterSolution (trigonometricRMatrix T e ϑ r₀) univ ∧
        IsNondegenerateOn (trigonometricRMatrix T e ϑ r₀) univ ∧
        IsTrigonometric (trigonometricRMatrix T e ϑ r₀)) ∧
    (∀ r : ℂ → g ⊗[ℂ] g, IsDifferenceYangBaxterSolution r univ → IsNondegenerateOn r univ →
      IsTrigonometric r →
      (∀ (p : ℂ) (A : g ≃ₗ⁅ℂ⁆ g), poleSet r = AddSubgroup.zmultiples p →
        ((fun u => r (u + p)) =ᶠ[Filter.codiscrete ℂ]
          fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u)) →
        ∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
          (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) ∧ φ 1 = A) →
      ∃ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (e : Dual ℂ H → g) (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
          rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
        IsNormalisedRootVectors B H e ∧ IsTripleIsomorphism T E F ϑ ∧
          IsCompatibleCartanPart T r₀ ∧
          IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀)) ∧
    (∀ (C : g ≃ₗ⁅ℂ⁆ g) (h : ℕ) (A : LieSubalgebra ℂ g) (hC : IsCoxeterAutomorphism C h A)
        (T : BelavinDrinfeldTriple (A.dualForm B) ((↑) : simpleWeights hC → Dual ℂ A)),
      (∃ ϑ, IsTripleExtension T ϑ) ∧
      ∀ (ϑ : End ℂ g) (r₀ : A ⊗[ℂ] A), IsTripleExtension T ϑ → IsCompatibleCartanPart T r₀ →
        IsDifferenceYangBaxterSolution (coxeterRMatrix B C h ϑ r₀) univ ∧
          IsNondegenerateOn (coxeterRMatrix B C h ϑ r₀) univ ∧
          IsTrigonometric (coxeterRMatrix B C h ϑ r₀)) ∧
    ∀ r : ℂ → g ⊗[ℂ] g, IsDifferenceYangBaxterSolution r univ → IsNondegenerateOn r univ →
      IsTrigonometric r →
      ∃ (C : g ≃ₗ⁅ℂ⁆ g) (h : ℕ) (A : LieSubalgebra ℂ g) (hC : IsCoxeterAutomorphism C h A)
        (T : BelavinDrinfeldTriple (A.dualForm B) ((↑) : simpleWeights hC → Dual ℂ A))
        (ϑ : End ℂ g) (r₀ : A ⊗[ℂ] A), IsTripleExtension T ϑ ∧ IsCompatibleCartanPart T r₀ ∧
          IsHolomorphicallyEquivalent r (coxeterRMatrix B C h ϑ r₀) :=
  sorry

end LieAlgebra.BelavinDrinfeld

end
