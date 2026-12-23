/-
Morita contexts compatible with symmetric Frobenius algebras.
-/
import Canon.Lemmas.Frobenius.Copairing
import Canon.FurtherTheorems.SeparableFrobenius.TransferElement
import Canon.Morita.Compatible

/-!
# Morita contexts compatible with symmetric Frobenius algebras

Let `A` and `B` be algebras over a commutative ring `k` and `f` a Morita context between them. A
symmetric Frobenius algebra `(A, e, λ)` has a bicentral element `e` of `A ⊗ A` and a linear form `λ`
on `A`, and both can be transferred along `f`.

## Main definition

* `FurtherTheorems.SeparableFrobenius.IsFrobeniusCompatible f e_A l_A e_B l_B`: the Morita context `f`
  is compatible with the symmetric Frobenius algebras `(A, e_A, l_A)` and `(B, e_B, l_B)`.
-/

universe u

open Morita

open scoped TensorProduct

namespace FurtherTheorems.SeparableFrobenius

/-- The element of a symmetric Frobenius algebra is bicentral. -/
theorem isBicentralElement_of_isSymmetricFrobeniusTriple {k A : Type*} [CommRing k] [Ring A]
    [Algebra k A] {l : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : Frobenius.IsSymmetricFrobeniusTriple l e) : Frobenius.IsBicentralElement e :=
  h.frobenius.symmetric_iff_isBicentralElement.1 h.symmetric

/-- The Morita context `f` between `A` and `B` is **compatible with the symmetric Frobenius
algebras** `(A, e_A, l_A)` and `(B, e_B, l_B)` if `f_* e_A = e_B` and `f_* l_A = l_B`. Here
`f_* l_A` is the form that corresponds to `l_A` under the isomorphism `A/[A, A] ≅ B/[B, B]` given by
`f`.

See more: schommer-pries-thesis-2d-extended-tqft p.265
See more: schommer-pries-thesis-2d-extended-tqft p.264 -/
structure IsFrobeniusCompatible {k : Type u} [CommRing k] {A B : Alg2.{u} k} (f : Context A B)
    (eA : A.carrier ⊗[k] A.carrier) (lA : A.carrier →ₗ[k] k) (eB : B.carrier ⊗[k] B.carrier)
    (lB : B.carrier →ₗ[k] k) : Prop where
  /-- `(A, e_A, l_A)` is a symmetric Frobenius algebra. -/
  left : Frobenius.IsSymmetricFrobeniusTriple lA eA
  /-- `(B, e_B, l_B)` is a symmetric Frobenius algebra. -/
  right : Frobenius.IsSymmetricFrobeniusTriple lB eB
  /-- The element `e_A` is transferred to `e_B`. -/
  element : transferElement f ⟨eA, isBicentralElement_of_isSymmetricFrobeniusTriple left⟩ =
    ⟨eB, isBicentralElement_of_isSymmetricFrobeniusTriple right⟩
  /-- The form `l_A` is transferred to `l_B`. -/
  form : f.IsCompatible lA lB

end FurtherTheorems.SeparableFrobenius
