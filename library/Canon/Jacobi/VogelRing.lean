import Canon.Jacobi.VertexAction
import Canon.Lemmas.Jacobi.VogelRing
import Mathlib.Algebra.Algebra.Defs

/-!
# Vogel's `Λ` is a commutative algebra

With the product given by insertion at a trivalent vertex and the class of the tripod as unit,
`Λ` is a commutative algebra over the rationals.
-/

noncomputable section

namespace Jacobi

namespace Lambda

protected theorem mul_assoc (x y z : Lambda) : x * y * z = x * (y * z) :=
  val_injective (act_mul x y (val z))

protected theorem one_mul (x : Lambda) : 1 * x = x :=
  val_injective (act_one_of_mem_conn_three (val_mem_conn x))

protected theorem mul_one (x : Lambda) : x * 1 = x :=
  val_injective (act_tripod x)

protected theorem mul_comm (x y : Lambda) : x * y = y * x :=
  val_injective (act_comm x y)

protected theorem mul_add (x y z : Lambda) : x * (y + z) = x * y + x * z :=
  val_injective (map_add (act (Fin 3) x) (val y) (val z))

protected theorem add_mul (x y z : Lambda) : (x + y) * z = x * z + y * z :=
  val_injective (LinearMap.congr_fun (map_add (act (Fin 3)) x y) (val z))

protected theorem zero_mul (x : Lambda) : 0 * x = 0 :=
  val_injective (LinearMap.congr_fun (map_zero (act (Fin 3))) (val x))

protected theorem mul_zero (x : Lambda) : x * 0 = 0 :=
  val_injective (map_zero (act (Fin 3) x))

protected theorem smul_mul (c : ℚ) (x y : Lambda) : c • x * y = c • (x * y) :=
  val_injective (LinearMap.congr_fun (map_smul (act (Fin 3)) c x) (val y))

protected theorem mul_smul (c : ℚ) (x y : Lambda) : x * c • y = c • (x * y) :=
  val_injective (map_smul (act (Fin 3) x) c (val y))

/-- Vogel's algebra: the ring structure of `Λ`. The product `x * y` is the element of `Λ` obtained
by inserting `x` at a trivalent vertex of `y`; it is associative and commutative, and its unit is
the class of the tripod, the diagram with one trivalent vertex joined to the three points.

See more: ohtsuki-problems-invariants p.149 ; cdm-vassiliev-book p.223
Convention: the product x * y is the action of x on y, so x is inserted at a trivalent vertex of y in compliance with the cyclic order at that vertex and with no sign; the unit is the class of the tripod whose leg i sits on slot i of its vertex; the product is bilinear over ℚ. -/
instance commRing : CommRing Lambda where
  __ := (inferInstance : AddCommGroup Lambda)
  mul_assoc := Lambda.mul_assoc
  one_mul := Lambda.one_mul
  mul_one := Lambda.mul_one
  left_distrib := Lambda.mul_add
  right_distrib := Lambda.add_mul
  zero_mul := Lambda.zero_mul
  mul_zero := Lambda.mul_zero
  mul_comm := Lambda.mul_comm

/-- `Λ` is an algebra over the rationals. -/
instance : Algebra ℚ Lambda := Algebra.ofModule Lambda.smul_mul Lambda.mul_smul

end Lambda

end Jacobi
