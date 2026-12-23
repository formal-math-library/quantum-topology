/-
The cotangent bundle on two chosen factors of a Hamiltonian algebra.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentFields

/-!
# The cotangent bundle of a group on two factors

A Hamiltonian algebra of `G^α`, for a set `α` of two factors, is the cotangent bundle of `G` on
these factors if and only if it is `T*G` with its canonical symplectic form, one factor acting by
left and the other by right translations.

## Main results

* `HamiltonianAlgebra.isCotangentAlong_iff_vectorFields`
-/

open ComplexAlgebraicGroup HopfAlgebra SymmetricAlgebra

namespace HamiltonianAlgebra

/-- **The cotangent bundle on two factors** is `T*G` with its canonical symplectic form, on which
the first factor acts by left and the second by right translations, with moment maps linear along
the fibres. -/
theorem isCotangentAlong_iff_vectorFields {G : ComplexAlgebraicGroup} {α : Type}
    {X : HamiltonianAlgebra fun _ : α ↦ G} {u : Unit ⊕ Unit ≃ α} : X.IsCotangentAlong u ↔
      ∃ e : SymmetricAlgebra G.functions (Derivation ℂ G.functions G.functions) ≃ₐ[ℂ] X.carrier,
        IsCanonicalBracket X.poisson e ∧
        (∀ (g : G.Point) f, (X.action (u (.inl ()))).act g (e (algebraMap G.functions _ f)) =
          e (algebraMap G.functions _ (leftShift (pointInv g) f))) ∧
        (∀ (g : G.Point) f, (X.action (u (.inr ()))).act g (e (algebraMap G.functions _ f)) =
          e (algebraMap G.functions _ (rightShift g f))) ∧
        (∀ ξ : G.LieAlg, ∃ v, (X.action (u (.inl ()))).comoment ξ = e (ι _ _ v)) ∧
        ∀ η : G.LieAlg, ∃ v, (X.action (u (.inr ()))).comoment η = e (ι _ _ v) :=
  isCotangent_iff_vectorFields

end HamiltonianAlgebra
