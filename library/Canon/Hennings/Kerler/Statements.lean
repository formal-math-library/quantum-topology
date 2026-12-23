/-
The Hennings invariant of a factorizable ribbon Hopf algebra and the Reshetikhin–Turaev
invariant of its category of representations: statement.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Hennings.Invariant
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.FDRep.Dual
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Hopf.Integral
import Canon.Hopf.Ribbon
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.Modular
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The Hennings invariant and the Reshetikhin–Turaev invariant

Kerler's theorem: for a finite-dimensional ribbon Hopf algebra `H` over an algebraically closed
field that is factorizable and semisimple, the category of finite-dimensional representations
of `H` is modular, and the Hennings invariant of `H` is the Reshetikhin–Turaev invariant of this
category up to normalisation: `Hen_H(M) = a · b ^ β₁(M) · RT(M)` for two non-zero scalars `a`,
`b` that do not depend on the closed connected oriented 3-manifold `M`.  Conversely, a factorizable
ribbon Hopf algebra whose Hennings invariant agrees in this way with the Reshetikhin–Turaev
invariant of a modular category is semisimple.
-/

open CategoryTheory
open scoped Manifold ContDiff TensorProduct

universe u v w₁ w₂

namespace Hennings

/-- The Hennings invariant is the Reshetikhin–Turaev invariant up to normalisation, exactly for
semisimple Hopf algebras.  Let `H` be a finite-dimensional ribbon Hopf algebra over an
algebraically closed field `k`, with universal R-matrix `R` and ribbon element `v`, and suppose
that `H` is factorizable.  Let `λ` be a non-zero right integral on `H`.  The balancing element
`u v⁻¹` of `H` is invertible; let `G` be this unit.  The Hennings invariant of a closed connected
oriented 3-manifold is computed with `λ`, `G` and the ribbon structure `(R₂₁⁻¹, v⁻¹)` of `H`, where
`R⁻¹ = ∑ j, s j ⊗ t j`.

* Suppose that `H` is semisimple.  The category of finite-dimensional representations of `H` is
  taken with the braiding of `R` and the twist of `v`, the two components of the ribbon category
  of `(H, R, v)` (`Hopf.FDRep.ribbonCategory`).  This ribbon category is modular, and for every
  square root `D` of its dimension there are non-zero scalars `a`, `b` such that for every closed
  connected oriented 3-manifold `M` the Hennings invariant of `M` has exactly one value
  `Hen_H(M)`, the Reshetikhin–Turaev invariant of `M` for this category, normalised by `D`, has
  exactly one value `RT(M)`, and `Hen_H(M) = a · b ^ β₁(M) · RT(M)`, with `β₁(M)` the first Betti
  number.
* Conversely, suppose that there are a modular category over `k`, a square root `D` of its
  dimension and non-zero scalars `a`, `b` such that `Hen_H(M) = a · b ^ β₁(M) · RT(M)` for every
  closed connected oriented 3-manifold `M`, with `RT` the Reshetikhin–Turaev invariant of that
  category.  Then `H` is semisimple.  So for `H` that is not semisimple the two invariants differ,
  whatever modular category is taken in place of that of all representations: on `S¹ × S²` the
  first is `0` and the second is `1`.

First proved or stated (we believe): Kerler (1997), Genealogy of non-perturbative quantum-invariants of 3-manifolds: the surgical family.
See more: rggpr-3-dimensional-tqfts p.7; rggpr-3-dimensional-tqfts p.6
Convention: sources differ on the crossings; here a curl of writhe `1` gives `v⁻¹`, the twist of `Rep H`: `Hennings.IsValue`, which gives its ribbon element there, is applied to `(R₂₁⁻¹, v⁻¹)`. The last claim is added from the page: for other `H`, `Hen_H(S¹ × S²) = 0`, while `RT(S¹ × S²) = 1`.
Catalogue: qt-thm-newst-062 -/
theorem exists_isValue_eq_mul_pow_bettiNumber_mul_isInvariant
    (k : Type u) [Field k] [IsAlgClosed k] (H : Type v) [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] (R : H ⊗[k] H) (v : H) (hv : Hopf.IsRibbonElement k R v)
    (hfac : Hopf.IsFactorizable k R)
    {ι : Type*} [Fintype ι] (s t : ι → H) (hR : Ring.inverse R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : H →ₗ[k] k) (hlam : Hopf.IsRightIntegralOn k lam) (hlam0 : lam ≠ 0) :
    ∃ G : Hˣ, (G : H) = Hopf.balancingElement k R v ∧
      (IsSemisimpleRing H →
        letI : BraidedCategory (Hopf.FDRep k H) := (Hopf.FDRep.ribbonCategory hv).1.1
        TensorCat.IsModular k (Hopf.FDRep.ribbonCategory hv).1.2 ∧
          ∀ D : k, D ^ 2 = TensorCat.premodularDim k (Hopf.FDRep.ribbonCategory hv).1.2 →
            ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧
              ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
                [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
                (o : Manifold.Orientation (𝓡∂ 3) M),
                ∃ h r : k,
                  (∀ z : k, IsValue lam G t s (Ring.inverse v) M o z ↔ z = h) ∧
                  (∀ z : k,
                    ReshetikhinTuraev.IsInvariant k (Hopf.FDRep.ribbonCategory hv).1.2 D M o z ↔
                      z = r) ∧
                  h = a * b ^ (AlgebraicTopology.bettiNumber 1 M).toNat * r) ∧
      ∀ (C : Type w₁) [Category.{w₂} C] [MonoidalCategory C] [BraidedCategory C]
        [RightRigidCategory C] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C) (D a b : k),
        TensorCat.IsModular k θ → D ^ 2 = TensorCat.premodularDim k θ → a ≠ 0 → b ≠ 0 →
        (∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o : Manifold.Orientation (𝓡∂ 3) M),
          ∃ h r : k, IsValue lam G t s (Ring.inverse v) M o h ∧
            ReshetikhinTuraev.IsInvariant k θ D M o r ∧
            h = a * b ^ (AlgebraicTopology.bettiNumber 1 M).toNat * r) →
        IsSemisimpleRing H :=
  sorry

end Hennings
