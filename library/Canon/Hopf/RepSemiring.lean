/-
The semiring of finite-dimensional representations of a Hopf algebra, with its duality.
-/
import Canon.Lemmas.Hopf.RepIso
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Ring.Opposite

/-!
# The semiring of representations of a Hopf algebra

Let `A` be a Hopf algebra over a field `k`. The isomorphism classes of finite-dimensional
representations of `A` form a semiring `R(A)`: the sum of the classes of `X` and `Y` is the class
of the direct sum `X ⊕ Y`, their product is the class of the tensor product `X ⊗ Y`, on which `A`
acts through the coproduct, the zero is the class of the zero representation and the one is the
class of the trivial representation on `k`, on which `A` acts through the counit. The duality
sends the class of `X` to the class of the dual representation `X* = Hom_k(X, k)`, on which
`a` acts by `(a • f) x = f (S a • x)`; it is additive and reverses products.

## Main definitions

* `Hopf.RepSemiring k A`: the semiring of representations `R(A)` with its duality, as a pair of
  a semiring and a homomorphism from it to its opposite.
* `Hopf.RepSemiring.Carrier k A`: the type of isomorphism classes of finite-dimensional
  representations of `A`, with its semiring structure `Hopf.RepSemiring.instSemiring`.
* `Hopf.RepSemiring.mk M`: the class of a representation `M`.
* `Hopf.RepSemiring.dualHom`: the duality, a homomorphism of semirings from the semiring of
  classes to its opposite.
-/

namespace Hopf

universe u v

open CategoryTheory MonoidalCategory

namespace RepSemiring

/-- The type of isomorphism classes of finite-dimensional representations of a bialgebra `A`
over a field `k`: the quotient of the type of these representations by the relation of being
isomorphic in the category `Hopf.FDRep k A`. -/
def Carrier (k : Type u) (A : Type v) [Field k] [Ring A] [Bialgebra k A] :
    Type (max (u + 1) v) :=
  Quotient (isIsomorphicSetoid (FDRep k A))

variable {k : Type u} {A : Type v} [Field k] [Ring A]

section Bialgebra

variable [Bialgebra k A]

/-- The isomorphism class of a finite-dimensional representation. -/
def mk (M : FDRep k A) : Carrier k A :=
  Quotient.mk _ M

/-- Two representations have the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {M N : FDRep k A} : mk M = mk N ↔ Nonempty (M ≅ N) :=
  Quotient.eq

/-- Isomorphic representations have the same class. -/
theorem mk_eq_mk {M N : FDRep k A} (e : M ≅ N) : mk M = mk N :=
  mk_eq_mk_iff.2 ⟨e⟩

/-- Every class is the class of a representation. -/
theorem induction_on {p : Carrier k A → Prop} (x : Carrier k A)
    (h : ∀ M : FDRep k A, p (mk M)) : p x :=
  Quotient.inductionOn x h

/-- The class of a direct sum depends only on the classes of the two summands. -/
theorem mk_prod_congr {M M' N N' : FDRep k A} (h : mk M = mk M') (h' : mk N = mk N') :
    mk (FDRep.prod M N) = mk (FDRep.prod M' N') :=
  (Nonempty.map2 FDRep.prodIso (mk_eq_mk_iff.1 h) (mk_eq_mk_iff.1 h')).elim mk_eq_mk

/-- The class of a tensor product depends only on the classes of the two factors. -/
theorem mk_tensor_congr {M M' N N' : FDRep k A} (h : mk M = mk M') (h' : mk N = mk N') :
    mk (FDRep.tensor M N) = mk (FDRep.tensor M' N') :=
  (Nonempty.map2 (fun e e' => (e ⊗ᵢ e' : M ⊗ N ≅ M' ⊗ N')) (mk_eq_mk_iff.1 h)
    (mk_eq_mk_iff.1 h')).elim mk_eq_mk

/-- The sum of two classes of representations: the class of the direct sum. -/
def add (x y : Carrier k A) : Carrier k A :=
  Quotient.liftOn₂ x y (fun M N => mk (FDRep.prod M N)) fun _ _ _ _ h h' =>
    mk_prod_congr (Quotient.sound h) (Quotient.sound h')

/-- The product of two classes of representations: the class of the tensor product, on which
the bialgebra acts through the coproduct. -/
noncomputable def mul (x y : Carrier k A) : Carrier k A :=
  Quotient.liftOn₂ x y (fun M N => mk (FDRep.tensor M N)) fun _ _ _ _ h h' =>
    mk_tensor_congr (Quotient.sound h) (Quotient.sound h')

/-- The semiring structure on the isomorphism classes of finite-dimensional representations of
a bialgebra: the sum is the class of the direct sum, the product is the class of the tensor
product, the zero is the class of the zero representation and the one is the class of the
trivial representation on the ground field. -/
noncomputable instance instSemiring : Semiring (Carrier k A) where
  add := add
  zero := mk (FDRep.zeroRep k A)
  mul := mul
  one := mk (FDRep.trivial k A)
  add_assoc x y z := by
    induction x using induction_on with | h M => ?_
    induction y using induction_on with | h N => ?_
    induction z using induction_on with | h P => ?_
    exact mk_eq_mk (FDRep.prodAssocIso M N P)
  zero_add x := by
    induction x using induction_on with | h M => ?_
    exact mk_eq_mk (FDRep.zeroProdIso M)
  add_zero x := by
    induction x using induction_on with | h M => ?_
    exact mk_eq_mk (FDRep.prodZeroIso M)
  add_comm x y := by
    induction x using induction_on with | h M => ?_
    induction y using induction_on with | h N => ?_
    exact mk_eq_mk (FDRep.prodCommIso M N)
  nsmul n x := n.rec (mk (FDRep.zeroRep k A)) fun _ y => add y x
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  left_distrib x y z := by
    induction x using induction_on with | h M => ?_
    induction y using induction_on with | h N => ?_
    induction z using induction_on with | h P => ?_
    exact mk_eq_mk (FDRep.tensorProdIso M N P)
  right_distrib x y z := by
    induction x using induction_on with | h M => ?_
    induction y using induction_on with | h N => ?_
    induction z using induction_on with | h P => ?_
    exact mk_eq_mk (FDRep.prodTensorIso M N P)
  zero_mul x := by
    induction x using induction_on with | h M => ?_
    exact mk_eq_mk (FDRep.zeroTensorIso M)
  mul_zero x := by
    induction x using induction_on with | h M => ?_
    exact mk_eq_mk (FDRep.tensorZeroIso M)
  mul_assoc x y z := by
    induction x using induction_on with | h M => ?_
    induction y using induction_on with | h N => ?_
    induction z using induction_on with | h P => ?_
    exact mk_eq_mk (α_ M N P)
  one_mul x := by
    induction x using induction_on with | h M => ?_
    exact mk_eq_mk (λ_ M)
  mul_one x := by
    induction x using induction_on with | h M => ?_
    exact mk_eq_mk (ρ_ M)

end Bialgebra

section HopfAlgebra

variable [HopfAlgebra k A]

/-- The class of the dual of a representation depends only on the class of the
representation. -/
theorem mk_dual_congr {M N : FDRep k A} (h : mk M = mk N) :
    mk (FDRep.dual M) = mk (FDRep.dual N) :=
  ((mk_eq_mk_iff.1 h).map FDRep.dualIso).elim mk_eq_mk

/-- The dual of a class of representations of a Hopf algebra: the class of the dual
representation, which is the dual space with the action `(a • f) x = f (S a • x)`. -/
noncomputable def dualClass (x : Carrier k A) : Carrier k A :=
  Quotient.liftOn x (fun M => mk (FDRep.dual M)) fun _ _ h => mk_dual_congr (Quotient.sound h)

/-- The dual of the class of the trivial representation is that class. -/
theorem dualClass_one : dualClass (1 : Carrier k A) = 1 :=
  mk_eq_mk (FDRep.dualTrivialIso k A)

/-- The dual of a product is the product of the duals in the reverse order. -/
theorem dualClass_mul (x y : Carrier k A) :
    dualClass (x * y) = dualClass y * dualClass x := by
  induction x using induction_on with | h M => ?_
  induction y using induction_on with | h N => ?_
  exact mk_eq_mk (FDRep.dualTensorIso M N)

/-- The dual of the class of the zero representation is that class. -/
theorem dualClass_zero : dualClass (0 : Carrier k A) = 0 :=
  mk_eq_mk (FDRep.dualZeroIso k A)

/-- The dual of a sum is the sum of the duals. -/
theorem dualClass_add (x y : Carrier k A) :
    dualClass (x + y) = dualClass x + dualClass y := by
  induction x using induction_on with | h M => ?_
  induction y using induction_on with | h N => ?_
  exact mk_eq_mk (FDRep.dualProdIso M N)

/-- The duality of the classes of representations of a Hopf algebra as a homomorphism of
semirings to the opposite semiring: the dual is additive, preserves the one and reverses
products. -/
noncomputable def dualHom : Carrier k A →+* (Carrier k A)ᵐᵒᵖ where
  toFun x := MulOpposite.op (dualClass x)
  map_one' := congrArg MulOpposite.op dualClass_one
  map_mul' x y := congrArg MulOpposite.op (dualClass_mul x y)
  map_zero' := congrArg MulOpposite.op dualClass_zero
  map_add' x y := congrArg MulOpposite.op (dualClass_add x y)

end HopfAlgebra

end RepSemiring

/-- The **semiring of representations** `R(A)` of a Hopf algebra `A` over a field `k`, with its
**duality**: the pair of the semiring and of the duality. The elements of `R(A)` are the
isomorphism classes of finite-dimensional representations of `A`; the sum of the classes of `X`
and `Y` is the class of the direct sum `X ⊕ Y`, their product is the class of the tensor product
`X ⊗ Y` with the action through the coproduct, the zero is the class of the zero representation
and the one is the class of the ground field with the action through the counit. The duality
sends the class of `X` to the class of the dual space `X* = Hom_k(X, k)` with the action
`(a • f) x = f (S a • x)`, where `S` is the antipode; it is additive, preserves the one and
reverses products, so it is given here as a homomorphism of semirings from `R(A)` to the
opposite semiring.

See more: standard textbooks
Convention: the source takes a ribbon Hopf algebra; its R-matrix and ribbon element are not used, and `A` is any Hopf algebra over the field. -/
noncomputable abbrev RepSemiring (k : Type u) (A : Type v) [Field k] [Ring A] [HopfAlgebra k A] :
    Σ R : SemiRingCat.{max (u + 1) v}, R →+* Rᵐᵒᵖ :=
  ⟨SemiRingCat.of (RepSemiring.Carrier k A), RepSemiring.dualHom⟩

end Hopf
