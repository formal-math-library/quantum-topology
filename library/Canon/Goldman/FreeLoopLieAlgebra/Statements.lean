/-
The Goldman Lie algebra of free loops and its trace representation.
-/
import Canon.Algebra.Lie.Structure
import Canon.FundamentalGroup.FreeLoop
import Canon.Geometry.Manifold.Symplectic.OverField
import Canon.Geometry.Manifold.Symplectic.PoissonBracketAt
import Canon.Goldman.AbsolutelyIrreducible
import Canon.Goldman.CupPairing
import Canon.Goldman.LoopBracket
import Canon.Goldman.TangentIdentification
import Canon.Surface.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The Goldman Lie algebra

The free abelian group on the free homotopy classes of loops of an oriented surface is a Lie
algebra under Goldman's bracket.  For a closed surface the trace functions of the absolutely
irreducible representations in `GL(n)` represent it by Poisson brackets.  Over `ℂ` a curve of
representations is asked to be holomorphic only near its parameter `0`.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open groupCohomology

noncomputable section

namespace Goldman

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- **The Goldman Lie algebra of free loops and its trace representation.**  Let `S` be an
oriented surface and `π̂` the set of its free homotopy classes of loops.

* The brackets of generic pairs of homotopic curves agree, and every pair of classes has a
  generic pair of representatives.
* There is a structure of Lie algebra over `ℤ` on the free abelian group on `π̂` whose bracket on
  a generic pair is the sum over the crossings of sign times class of product.
* Let `S` be closed and connected of genus at least one, `K = ℝ` or `ℂ` and `U` the set of
  absolutely irreducible representations of `π₁ S` in `GL(n, K)`.  Then `U` is open with a smooth
  quotient manifold over `K`.  On every such quotient `M` the tangent space at a class is `H¹`,
  there is a symplectic form whose value is the cup product paired by `tr (X Y)` on the
  fundamental class, the traces give smooth functions `f_x`, and `x ↦ f_x` carries the bracket to
  the Poisson bracket.

Catalogue: qt-thm-w-goldman-lie-algebra-of-free-loops-and-its-trace
Convention: `π₁ S` has the product that runs through the first loop first; the Poisson bracket is `{F, H} = dF (X_H)` with `σ (X_H, ·) = dH`.
First proved or stated (we believe): Goldman (1986), Invariant functions on Lie groups and Hamiltonian flows of surface group representations. -/
theorem loopLieAlgebra_traceRepresentation
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ChartedSpace H S]
    [IsManifold J ∞ S] (o : Manifold.Orientation J S) :
    let cls := fun α : C^∞⟮𝓡 1, Circle; J, S⟯ =>
      FreeLoopClass.mk (⟨α, α.contMDiff.continuous⟩ : C(Circle, S))
    (∀ α β α' β', IsGenericPair α β → IsGenericPair α' β' → cls α = cls α' → cls β = cls β' →
      loopBracket o α β = loopBracket o α' β') ∧
    (∀ a b : FreeLoopClass S, ∃ α β, IsGenericPair α β ∧ cls α = a ∧ cls β = b) ∧
    ∃ L : LieAlgebraStructure ℤ (FreeLoopClass S →₀ ℤ),
      (∀ α β, IsGenericPair α β →
        L.bracket (Finsupp.single (cls α) 1) (Finsupp.single (cls β) 1) = loopBracket o α β) ∧
      ∀ (g : ℕ), Surface.IsOfType S g 0 0 → 1 ≤ g → ∀ (x : S) (K : Type) [RCLike K] (n : ℕ),
        let I := 𝓘(K, Matrix (Fin n) (Fin n) K)
        let U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* (Matrix (Fin n) (Fin n) K)ˣ) :=
          {φ | IsAbsolutelyIrreducible φ}
        let trForm : LinearMap.BilinForm K (Matrix (Fin n) (Fin n) K) :=
          (LinearMap.mul K (Matrix (Fin n) (Fin n) K)).compr₂ (Matrix.traceLinearMap (Fin n) K K)
        IsOpen[homTopology (FundamentalGroup S x)ᵐᵒᵖ (Matrix (Fin n) (Fin n) K)ˣ] U ∧
        (∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
          (_ : ChartedSpace (EuclideanSpace K (Fin d)) M)
          (_ : IsManifold 𝓘(K, EuclideanSpace K (Fin d)) ∞ M) (p : U → M),
          IsSmoothQuotient I 𝓘(K, EuclideanSpace K (Fin d)) U p) ∧
        (∃ c, IsFundamentalGroupCycle o x c) ∧
        ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace K (Fin d)) M]
          [IsManifold 𝓘(K, EuclideanSpace K (Fin d)) ∞ M] (p : U → M),
          IsSmoothQuotient I 𝓘(K, EuclideanSpace K (Fin d)) U p →
          ∃ Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation I
              (Matrix (Fin n) (Fin n) K)ˣ).comp φ.1)) ≃ₗ[K]
              TangentSpace 𝓘(K, EuclideanSpace K (Fin d)) (p φ),
            IsTangentIdentification I 𝓘(K, EuclideanSpace K (Fin d)) U p Θ ∧
            ∃ σ : ∀ m : M, TangentSpace 𝓘(K, EuclideanSpace K (Fin d)) m [⋀^Fin 2]→L[K] K,
              Manifold.IsSymplecticOver 𝓘(K, EuclideanSpace K (Fin d)) σ ∧
              (∀ (φ : U) (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ),
                IsFundamentalGroupCycle o x c →
                ∀ u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation I
                    (Matrix (Fin n) (Fin n) K)ˣ).comp φ.1)),
                  σ (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] = cupPairing I trForm φ.1 c u v) ∧
              ∃ f : FreeLoopClass S → M → K,
                (∀ a, ContMDiff 𝓘(K, EuclideanSpace K (Fin d)) 𝓘(K, K) ∞ (f a)) ∧
                (∀ (φ : U) (γ : (FundamentalGroup S x)ᵐᵒᵖ) (l : C(Circle, S)),
                  FundamentalGroup.RepresentsLoop γ.unop l →
                  f (FreeLoopClass.mk l) (p φ) =
                    Matrix.trace (φ.1 γ : Matrix (Fin n) (Fin n) K)) ∧
                let F := fun (u : FreeLoopClass S →₀ ℤ) (m : M) => u.sum fun a k => k • f a m
                ∀ u v m, Manifold.IsPoissonBracketAt 𝓘(K, EuclideanSpace K (Fin d)) σ (F u) (F v) m
                  (F (L.bracket u v) m) :=
  sorry

end Goldman
