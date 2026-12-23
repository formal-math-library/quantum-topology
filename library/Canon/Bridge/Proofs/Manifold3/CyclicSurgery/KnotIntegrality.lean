/-
Integrality of cyclic surgeries on knots from the distance bound.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.KnotExterior
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.LowestUniverse
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Cyclic surgeries on knots are integral

The exterior of a knot that is no torus knot satisfies the hypotheses of the distance bound, and
the sphere is its filling along the meridian.

## Main results

* `Manifold3.CyclicSurgery.eq_one_or_eq_neg_one_of_forall`: cyclic surgeries are integral.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

variable (hmain : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
  IsEmpty (SeifertFibration M) → ∀ (T : BoundaryTori M 1) (r₁ r₂ : ℤ × ℤ),
  IsCoprime r₁.1 r₁.2 → IsCoprime r₂.1 r₂.2 →
  ∀ (W₁ : Type) [TopologicalSpace W₁] (W₂ : Type) [TopologicalSpace W₂],
  IsDehnFilling M (fun _ : Unit => range (T.torus 0)) (fun _ => T.curve 0 r₁.1 r₁.2) W₁ →
  IsDehnFilling M (fun _ : Unit => range (T.torus 0)) (fun _ => T.curve 0 r₂.1 r₂.2) W₂ →
  ∀ x₁ : W₁, IsCyclic (FundamentalGroup W₁ x₁) →
  ∀ x₂ : W₂, IsCyclic (FundamentalGroup W₂ x₂) → slopeDistance r₁ r₂ ≤ 1)

include hmain

/-- **Cyclic surgeries on knots that are no torus knots are integral.** The sphere is the filling
of the exterior along the meridian and is simply connected. -/
theorem eq_one_or_eq_neg_one_of_forall
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : Knot.IsTube K ν) (hK : ¬ Knot.IsTorusKnot K) (p q : ℤ) (hq : q ≠ 0)
    (W : Type*) [TopologicalSpace W] (hW : IsDehnSurgeryAlong ν p q W)
    (x : W) (hc : IsCyclic (FundamentalGroup W x)) : q = 1 ∨ q = -1 := by
  have hpq : IsCoprime p q := hW.2.2.1
  obtain ⟨M, _, _, _, _, _, _, _, T, W₁, _, hor, hirr, hsf, ⟨e⟩, hW₁, hW₂⟩ :=
    Knot.exists_exterior_and_fillings K ν hν hK p q W hW
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨y⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    PathConnectedSpace.nonempty
  have hd := hmain hor hirr hsf T (p, q) (1, 0) hpq isCoprime_one_left W₁ _ hW₁ hW₂ (e.symm x)
    (isCyclic_fundamentalGroup_of_homeomorph e.symm hc) y inferInstance
  simp only [slopeDistance, mul_zero, mul_one, zero_sub, Int.natAbs_neg] at hd
  omega

end Manifold3.CyclicSurgery

end
