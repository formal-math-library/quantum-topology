/-
Maps of exterior algebras behind an element that commutes or anticommutes with all vectors.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Congruence of maps of exterior algebras

Behind an element that commutes or anticommutes with all vectors, two linear maps that agree on
vectors induce maps of exterior algebras that agree on all elements.

* `ExteriorAlgebra.mul_map_eq_mul_map`: the congruence.
-/

namespace ExteriorAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Let `P` commute or anticommute with all vectors.  If two linear maps agree on vectors behind
`P`, the induced algebra maps agree behind `P`. -/
theorem mul_map_eq_mul_map {P : ExteriorAlgebra R N} {c : R}
    (hP : ∀ w, P * ι R w = c • (ι R w * P)) {f g : M →ₗ[R] N}
    (h : ∀ v, P * ι R (f v - g v) = 0) (x : ExteriorAlgebra R M) : P * map f x = P * map g x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, mul_add, mul_add, hx, hy]
  | ι_mul x m hx =>
    have e := h m
    rw [map_sub, mul_sub, sub_eq_zero] at e
    rw [map_mul, map_mul, show CliffordAlgebra.ι (0 : QuadraticForm R M) m = ι R m from rfl,
      map_apply_ι, map_apply_ι, ← mul_assoc, ← mul_assoc, e, hP, smul_mul_assoc, smul_mul_assoc,
      mul_assoc, mul_assoc, hx]

/-- A vector anticommutes with every vector. -/
theorem ι_mul_ι_eq_neg (v w : N) : ι R v * ι R w = (-1 : R) • (ι R w * ι R v) := by
  rw [neg_smul, one_smul]
  exact eq_neg_of_add_eq_zero_left (ι_add_mul_swap v w)

/-- A product of two vectors commutes with every vector. -/
theorem ι_mul_ι_mul_eq (u v w : N) :
    ι R u * ι R v * ι R w = (1 : R) • (ι R w * (ι R u * ι R v)) := by
  rw [one_smul, mul_assoc, ι_mul_ι_eq_neg v w, mul_smul_comm, ← mul_assoc, ι_mul_ι_eq_neg u w,
    smul_mul_assoc, smul_smul, neg_one_mul, neg_neg, one_smul, mul_assoc]

end ExteriorAlgebra
