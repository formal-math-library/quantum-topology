import Canon.Lemmas.Bordism.CircleLaws
import Canon.Lemmas.Bordism.StateSumTQFT
import Canon.Lemmas.Frobenius.IsStructure
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Frobenius.Hom

/-!
# The value on the circle of the state sum theory

The state sum theory `BordismB.stateSumTQFT G k A` of a commutative Frobenius algebra `A` has the
value `A` on the circle, and the four maps which the theory induces there are the product, the
unit, the coproduct and the counit of `A`.

## Main results

* `BordismB.exists_isHom_stateSumTQFT`: the value of the theory on the circle is `A`, with its
  product, unit, coproduct and counit.
-/

noncomputable section

universe u

namespace BordismB

variable (G : GenusData) (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
  [Coalgebra k A] [FrobeniusAlgebra k A]

/-- The counit which the state sum theory induces on the circle is the counit of `A`. -/
theorem stateSumTQFT_circleCounit_apply (x : (stateSumTQFT G k A).obj circle) :
    (stateSumTQFT G k A).circleCounit x = Coalgebra.counit (stateSumCircleEquiv k A x) := by
  unfold TQFT.circleCounit
  rw [η_stateSumTQFT]
  exact (LinearMap.congr_fun (counit_comp_stateSumCircleEquiv G k A) x).symm

/-- The coproduct which the state sum theory induces on the circle is the coproduct of `A`. -/
theorem stateSumTQFT_circleComul_apply (x : (stateSumTQFT G k A).obj circle) :
    TensorProduct.map (stateSumCircleEquiv k A).toLinearMap (stateSumCircleEquiv k A).toLinearMap
        ((stateSumTQFT G k A).circleComul x) =
      Coalgebra.comul (stateSumCircleEquiv k A x) := by
  unfold TQFT.circleComul
  rw [δ_stateSumTQFT]
  exact (LinearMap.congr_fun (comul_comp_stateSumCircleEquiv G k A) x).symm

/-- The value of the state sum theory on the circle is `A`, with its product, unit, coproduct
and counit. -/
theorem exists_isHom_stateSumTQFT :
    ∃ φ : (stateSumTQFT G k A).obj circle ≃ₗ[k] A,
      FrobeniusAlgebra.IsHom (stateSumTQFT G k A).circleMul (stateSumTQFT G k A).circleUnit
        (stateSumTQFT G k A).circleComul (stateSumTQFT G k A).circleCounit
        (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit
        φ.toLinearMap := by
  refine ⟨stateSumCircleEquiv k A, TQFT.isStructure_circle (stateSumTQFT G k A),
    FrobeniusAlgebra.isStructure k A, stateSumCircleEquiv_comp_stateSumMap_pants G k A,
    stateSumCircleEquiv_comp_stateSumMap_disc G k A, ?_, ?_⟩
  · unfold TQFT.circleComul
    rw [δ_stateSumTQFT]
    exact comul_comp_stateSumCircleEquiv G k A
  · unfold TQFT.circleCounit
    rw [η_stateSumTQFT]
    exact counit_comp_stateSumCircleEquiv G k A

end BordismB
