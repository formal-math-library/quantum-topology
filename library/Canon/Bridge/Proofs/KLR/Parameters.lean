/-
Parameter polynomials in the two parts of the library.
-/
import Canon.KLR.ParameterPolynomials
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Other.Proofs.DiagramAlgebra.KLR.Parameters

/-!
# Parameter polynomials in the two parts of the library

A choice of parameter polynomials of this library is a choice of parameters of the other one,
with the same polynomials.

## Main definitions

* `KLR.IsParameterPolynomials.toOther`: the parameters.
-/

noncomputable section

namespace KLR

variable {I : Type*} {C : QuantumGroup.CartanDatum I} {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- A choice of parameter polynomials, as parameters of the other part of the library. -/
@[simps]
def IsParameterPolynomials.toOther (h : IsParameterPolynomials C Q) :
    Canon.KLRParameters C.toOther k where
  Q := Q
  Q_self := h.diag
  Q_swap i j := (h.symm i j).symm
  isWeightedHomogeneous i j hij := by
    simpa [Canon.CartanDatum.dot, C.cartan_diag, mul_comm, mul_left_comm, mul_assoc]
      using h.isWeightedHomogeneous i j hij
  isUnit_coeff := h.isUnit_coeff

end KLR

end
