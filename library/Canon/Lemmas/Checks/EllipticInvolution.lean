/-
The elliptic involution of the torus is a hyperelliptic involution of genus one.
-/
import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Surface.Hyperelliptic

/-!
# The elliptic involution

The map `q ↦ -q` of the flat torus has four fixed points, so in genus one its class is a
hyperelliptic involution in the sense of `Surface.IsHyperellipticInvolution`, and the number
`2 g + 2` of fixed points is four.

## Main results

* `Checks.EllipticInvolution.isHyperellipticInvolution`: the class of `q ↦ -q`.
-/

open Surface Manifold
open scoped Manifold

namespace Checks.EllipticInvolution

/-- The map `q ↦ -q` of the flat torus is an involution with four fixed points, and its class is a
hyperelliptic involution of genus one. -/
theorem isHyperellipticInvolution :
    (Function.fixedPoints ((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2)
      (∅ : Set (FlatTorus 2))) : FlatTorus 2 ≃ₜ FlatTorus 2)).ncard = 4 ∧
    IsHyperellipticInvolution flatTorusClosedOriented (QuotientGroup.mk (flatSL (-1))) := by
  refine ⟨ncard_fixedPoints_flatSL_neg_one, flatSL (-1), ⟨fun x => ?_, ?_⟩, rfl⟩
  · have h : flatSL (-1) * flatSL (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
    exact congrArg (fun f : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) =>
      (f : FlatTorus 2 ≃ₜ FlatTorus 2) x) h
  · exact ncard_fixedPoints_flatSL_neg_one

end Checks.EllipticInvolution
