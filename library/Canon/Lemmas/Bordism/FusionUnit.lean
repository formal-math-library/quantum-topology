import Canon.Lemmas.HandleCalculus.Domain.SurgeryVectors
import Canon.Lemmas.HandleCalculus.SemisimpleEulerLocal

/-!
# The unit of the fusion algebra

The unit of the fusion algebra `Z(S² × S¹)` is the vector of `D³ × S¹`.  The product
`S² × (pair of pants)` makes the same space an algebra with the vector of `S² × D²` as unit.  In
the semisimple theory of the Euler characteristic the two vectors differ, so that the algebras do.

## Main results

* `BordismB.TQFT.exists_isSemisimple_and_unit_ne`: the two vectors differ in a semisimple theory.
-/

open CategoryTheory Functor.LaxMonoidal MonoidalCategory
open scoped Manifold ContDiff

namespace BordismB.TQFT

/-- **The two algebras on `Z(S² × S¹)` are different.**  In some semisimple theory the vector of
`D³ × S¹`, the unit of the fusion algebra, is not the vector of `S² × D²`, the unit for the product
of `S²` with the pair of pants. -/
theorem exists_isSemisimple_and_unit_ne :
    ∃ (Z : TQFT 3 (ModuleCat.{0} ℂ)) (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (W Q : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
      (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle)
      (κ : Q.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
      Z.IsSemisimple ∧
        Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e ∧
        IsThickenedCircle W e ι ∧
        IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) Q κ ∧
        Set.range κ = Set.univ ×ˢ Metric.closedBall 0 1 ∧
        (∀ y, κ (Q.outEnd y) = ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
        (ε Z.toFunctor ≫ Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : ℂ) ≠
          (ε Z.toFunctor ≫ Z.map (Hom.mk Q : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : ℂ) := by
  obtain ⟨W, ι, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_thickenedCircle
  obtain ⟨Q, κ, hQ, hQr, hQo⟩ := HandleCalculus.exists_sphereDisc
  refine ⟨eulerTQFT 3 1 0, SphereCircle.manifold, SphereCircle.prod, W, Q, ι, κ,
    _root_.HandleCalculus.isSemisimple_eulerTQFT 1 0, SphereCircle.preserves_prod,
    ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩, hQ, hQr, hQo, fun e => ?_⟩
  replace e : eulerWeight 1 0 W * (1 : ℂ) = eulerWeight 1 0 Q * (1 : ℂ) := e
  rw [mul_one, mul_one] at e
  exact HandleCalculus.eulerWeight_ne_of_range_eq 0 h₂.continuous h₁ h₅
    hQ.2.1.continuous hQ.1 hQr e

end BordismB.TQFT
