/-
The stacking product of the state space of the standard handlebody.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionAlgebra

/-!
# The stacking product of the state space

The skeins of the thickened planar region with zero vector are a two-sided ideal, so the product
of the region by stacking descends to the state space of the standard handlebody, where it is
bilinear and associative, with the vector of the empty skein as unit.

## Main definitions

* `Canon.BHMVPlanar.stateMul`: the product, the first factor above.

## Main results

* `Canon.BHMVPlanar.stateMul_regionState`: on skeins of the region it is their product.
-/

noncomputable section

open Function
open Canon.Skein.Torus (planeManifoldOrientation)

namespace Canon.BHMVPlanar

variable (g : ℕ) (R : Type*) [CommRing R] (A : Rˣ)

/-- Skeins with the same vectors have products with the same vector. -/
theorem regionState_mul_congr
    {a a' b b' : SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) R A}
    (ha : regionState g R A a = regionState g R A a')
    (hb : regionState g R A b = regionState g R A b') :
    regionState g R A (a * b) = regionState g R A (a' * b') := by
  rw [← sub_eq_zero, ← map_sub, show a * b - a' * b' = (a - a') * b + a' * (b - b') by
    rw [sub_mul, mul_sub]; abel, map_add,
    regionState_mul_eq_zero g R A (.inl (by rw [map_sub, ha, sub_self])),
    regionState_mul_eq_zero g R A (.inr (by rw [map_sub, hb, sub_self])), add_zero]

/-- The product of two vectors of the handlebody: the first stacked over the second. -/
def stateMul : bhmvStateSpace R A [g] →ₗ[R] bhmvStateSpace R A [g] →ₗ[R] bhmvStateSpace R A [g] :=
  LinearMap.mk₂ R
    (fun x y => regionState g R A (surjInv (regionState_surjective g R A) x *
      surjInv (regionState_surjective g R A) y))
    (fun x x' y => by
      rw [← map_add, ← add_mul]
      refine regionState_mul_congr g R A ?_ rfl
      simp only [map_add, surjInv_eq (regionState_surjective g R A)])
    (fun c x y => by
      rw [← map_smul, ← smul_mul_assoc]
      refine regionState_mul_congr g R A ?_ rfl
      simp only [map_smul, surjInv_eq (regionState_surjective g R A)])
    (fun x y y' => by
      rw [← map_add, ← mul_add]
      refine regionState_mul_congr g R A rfl ?_
      simp only [map_add, surjInv_eq (regionState_surjective g R A)])
    (fun c x y => by
      rw [← map_smul, ← mul_smul_comm]
      refine regionState_mul_congr g R A rfl ?_
      simp only [map_smul, surjInv_eq (regionState_surjective g R A)])

/-- The product of the vectors of two skeins is the vector of their product. -/
@[simp] theorem stateMul_regionState
    (a b : SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) R A) :
    stateMul g R A (regionState g R A a) (regionState g R A b) = regionState g R A (a * b) :=
  regionState_mul_congr g R A (surjInv_eq _ _) (surjInv_eq _ _)

/-- The product is associative. -/
theorem stateMul_assoc (x y z : bhmvStateSpace R A [g]) :
    stateMul g R A (stateMul g R A x y) z = stateMul g R A x (stateMul g R A y z) := by
  obtain ⟨a, rfl⟩ := regionState_surjective g R A x
  obtain ⟨b, rfl⟩ := regionState_surjective g R A y
  obtain ⟨c, rfl⟩ := regionState_surjective g R A z
  simp only [stateMul_regionState, mul_assoc]

/-- The vector of the unit skein is a left unit. -/
theorem stateMul_regionState_one (x : bhmvStateSpace R A [g]) :
    stateMul g R A (regionState g R A 1) x = x := by
  obtain ⟨a, rfl⟩ := regionState_surjective g R A x
  rw [stateMul_regionState, one_mul]

/-- The vector of the unit skein is a right unit. -/
theorem stateMul_one_right (x : bhmvStateSpace R A [g]) :
    stateMul g R A x (regionState g R A 1) = x := by
  obtain ⟨a, rfl⟩ := regionState_surjective g R A x
  rw [stateMul_regionState, mul_one]

end Canon.BHMVPlanar

end
