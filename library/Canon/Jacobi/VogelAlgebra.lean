import Canon.Jacobi.VogelRing

/-!
# Vogel's algebra

Vogel's algebra is the space `Λ` of the antisymmetric elements of the connected part of the space
of diagrams with three numbered legs, with the product that inserts the second factor at a
trivalent vertex of the first. It is a commutative algebra over the rationals, whose unit is the
class of the tripod.
-/

noncomputable section

namespace Jacobi

/-- The vector space of Vogel's algebra: the space `Λ` of the antisymmetric elements of the
connected part of the space of diagrams with three numbered legs. -/
def VogelAlgebra : Type := Lambda

namespace VogelAlgebra

instance : AddCommGroup VogelAlgebra := inferInstanceAs (AddCommGroup Lambda)

instance : Module ℚ VogelAlgebra := inferInstanceAs (Module ℚ Lambda)

/-- An element of Vogel's algebra as an element of the space `Λ`. -/
def toLambda : VogelAlgebra ≃ₗ[ℚ] Lambda := LinearEquiv.refl ℚ Lambda

/-- Vogel's algebra `Λ`: the space of the antisymmetric elements of the connected part `X³` of
the space of diagrams with three numbered legs, with its product. The product of `x` and `y` is
obtained by inserting `y` at a trivalent vertex of each connected diagram of `x`, the legs of `y`
being attached to the three half-edges at that vertex in their cyclic order; the vertex may be
chosen freely. The product is associative and commutative, and the class of the tripod is its
unit.

See more: cdm-vassiliev-book p.222
See more: cdm-vassiliev-book p.223
See more: ohtsuki-problems-invariants p.148
Convention: the ground field is ℚ; the product of x and y is the action of y on x, so y is inserted in x with no sign; the associativity, the commutativity and the unit, the class of the tripod whose leg i sits on the half-edge i of its vertex, are part of the structure. -/
instance commRing : CommRing VogelAlgebra where
  __ := (inferInstance : AddCommGroup VogelAlgebra)
  mul x y := toLambda.symm
    ⟨Lambda.act (Fin 3) (toLambda y) (Lambda.val (toLambda x)),
      Lambda.act_mem (toLambda y) (toLambda x)⟩
  one := toLambda.symm ⟨Diagram.tripod.cls ℚ, Diagram.tripod_cls_mem_lambda⟩
  mul_assoc x y z := (Lambda.mul_assoc (toLambda z) (toLambda y) (toLambda x)).symm
  one_mul x := Lambda.mul_one (toLambda x)
  mul_one x := Lambda.one_mul (toLambda x)
  left_distrib x y z := Lambda.add_mul (toLambda y) (toLambda z) (toLambda x)
  right_distrib x y z := Lambda.mul_add (toLambda z) (toLambda x) (toLambda y)
  zero_mul x := Lambda.mul_zero (toLambda x)
  mul_zero x := Lambda.zero_mul (toLambda x)
  mul_comm x y := Lambda.mul_comm (toLambda y) (toLambda x)

/-- Vogel's algebra is an algebra over the rationals. -/
instance : Algebra ℚ VogelAlgebra :=
  Algebra.ofModule (fun c x y => map_rat_smul (AddMonoidHom.mulRight y) c x)
    (fun c x y => map_rat_smul (AddMonoidHom.mulLeft x) c y)

end VogelAlgebra

end Jacobi
