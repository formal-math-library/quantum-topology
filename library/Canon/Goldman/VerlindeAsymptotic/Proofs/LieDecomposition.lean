/-
The simple factors of the complexified Lie algebra of a compact simply connected Lie group.
-/
import Canon.Goldman.VerlindeAsymptotic.Proofs.NormalisedDecomposition
import Canon.Lemmas.LowDimensionalTopology.LieDecomposition.ComplexifiedLieAlgebra
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The simple factors

For a compact simply connected Lie group, a Cartan subalgebra of the complexified Lie algebra and
a form `B` whose negative extension has long roots of square length `2`, the complexified Lie
algebra is the sum of the Serre algebras of indecomposable Cartan data of finite type, with the
coroots in the Cartan subalgebra and the values of the form on them.

## Main results

* `LowDimensionalTopology.exists_cartanData_complexifiedLieAlgebra`
-/

open QuantumGroup
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace LowDimensionalTopology

/-- **The simple factors of the complexified Lie algebra**, with the values of the normalised
form on the coroots. -/
theorem exists_cartanData_complexifiedLieAlgebra {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G]
    [CompactSpace G] [SimplyConnectedSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (hB : H.IsLongRootNormalized (-(B.baseChange ℂ))) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (I : J → Type) (_ : ∀ j, Fintype (I j))
      (_ : ∀ j, DecidableEq (I j)) (C : ∀ j, CartanDatum (I j))
      (ψ : (⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ≃ₗ⁅ℂ⁆
        ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G),
      (∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable) ∧
      Submodule.span ℂ (Set.range fun p : Σ j, I j =>
        ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) p.1
          (CartanMatrix.serreH (C p.1).cartan p.2))) = H.toSubmodule ∧
      (∀ j j', j ≠ j' → ∀ x y,
        -(B.baseChange ℂ) (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j x))
          (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j' y)) = 0) ∧
      ∀ j i l, 2 * ((C j).d i : ℂ) *
          -(B.baseChange ℂ) (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
              (CartanMatrix.serreH (C j).cartan l)))
            (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
              (CartanMatrix.serreH (C j).cartan i))) =
          ((C j).rootNorm (C j).highestRoot : ℂ) * ((C j).cartan l i : ℂ) := by
  have : Module.Finite ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (Module.Finite ℝ E)
  have := isKilling_complexifiedLieAlgebra (E := E) (G := G)
  have := hB.1
  obtain ⟨J, iJ, dJ, I, iI, dI, C, ψ, hC, hspan, hκ⟩ :=
    SerreDecomposition.exists_serreDecomposition H
  obtain ⟨h1, h2⟩ := hκ _ hB
  exact ⟨J, iJ, dJ, I, iI, dI, C, ψ, hC, hspan, h1, fun j i l => (h2 j i).2 l⟩

end LowDimensionalTopology

end
