import Canon.Algebra.Lie.BelavinDrinfeld.Constant
import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open TensorProduct Module

namespace LieAlgebra.BelavinDrinfeld

/-- The classification by Belavin and Drinfeld of constant r-matrices with symmetric part the
Casimir tensor: adapted root vectors exist for every triple, the constant r-matrix of a triple is
such a solution, and up to an automorphism of the Lie algebra every solution is one of them.  The
first clause identifies the tensor `Ω₀` with the Cartan component of the Casimir tensor.

Catalogue: qt-thm-w-belavindrinfeld-classification-of-constant-r-mat
First proved or stated (we believe): Belavin, Drinfeld (1984), Triangle equations and simple Lie algebras. -/
theorem constant_classification {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] (B : LinearMap.BilinForm ℂ g) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g) (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) :
    (∀ e : Dual ℂ H → g, IsNormalisedRootVectors B H e →
      open Classical in
      casimirTensor B =
        TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) (cartanCasimir B H) +
          ∑ β : H.root, if b.IsPos β then
            e ((IsKilling.rootSystem H).root β) ⊗ₜ[ℂ] e (-(IsKilling.rootSystem H).root β) +
              e (-(IsKilling.rootSystem H).root β) ⊗ₜ[ℂ] e ((IsKilling.rootSystem H).root β)
            else 0) ∧
    (∀ T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b), ∃ e, IsAdapted b T e) ∧
    (∀ (T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)) (e : Dual ℂ H → g)
        (r₀ : H ⊗[ℂ] H), IsAdapted b T e → IsCompatibleCartanPart T r₀ →
      IsClassicalYangBaxter ℂ (constantRMatrix b T e r₀) ∧
        constantRMatrix b T e r₀ + TensorProduct.comm ℂ g g (constantRMatrix b T e r₀) =
          casimirTensor B) ∧
    ∀ r : g ⊗[ℂ] g, IsClassicalYangBaxter ℂ r →
      r + TensorProduct.comm ℂ g g r = casimirTensor B →
      ∃ (φ : g ≃ₗ⁅ℂ⁆ g) (T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b))
        (e : Dual ℂ H → g) (r₀ : H ⊗[ℂ] H), IsAdapted b T e ∧ IsCompatibleCartanPart T r₀ ∧
          TensorProduct.map (φ : g →ₗ[ℂ] g) (φ : g →ₗ[ℂ] g) r = constantRMatrix b T e r₀ :=
  sorry

end LieAlgebra.BelavinDrinfeld

end
