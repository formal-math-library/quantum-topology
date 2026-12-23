/-
Framed points are the free monoid with involution.
-/
import Canon.FurtherTheorems.NormalTangle.Duals
import Canon.FurtherTheorems.NormalTangle.Free

/-!
# The tangle hypothesis in dimension zero

## Main results

* `FurtherTheorems.FramedPoints.exists_isFreeStarMonoidOn`: the isotopy classes of framed points are
  the free monoid with involution on a point.
-/

namespace FurtherTheorems.FramedPoints

universe v

/-- The isotopy classes of framed points are the free monoid with involution on a single point,
commutative in at least two dimensions. -/
theorem exists_isFreeStarMonoidOn (k : ℕ) : ∃ S : FramedPoints k, S.carrier.ncard = 1 ∧
    IsFreeStarMonoidOn.{v, 0} k (isotopyClass S) := by
  refine ⟨point k, ?_, fun hk => IsotopyClass.mul_comm_of_pos hk, fun N _ _ hN y =>
    existsUnique_monoidHom (k.eq_zero_or_pos.imp_right hN) y⟩
  rw [Set.ncard_eq_one]
  exact ⟨_, Set.range_const⟩

end FurtherTheorems.FramedPoints
