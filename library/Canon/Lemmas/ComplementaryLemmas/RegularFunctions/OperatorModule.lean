/-
Equivariant modules over the differential operators.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.DifferentialOperators
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Tensor

/-!
# Equivariant modules over the differential operators

Let `K` be an affine group that acts algebraically on an algebra `A` of finite type and on a module
`M` over the differential operators of `A`, compatibly.  Then the derivatives `b` of the action on
`M` and `δ` of the action on `A` satisfy `b(ξ)(P m) = [δ(ξ), P] m + P b(ξ) m`.

## Main results

* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.apply_derivative₂`: the derivative of an equivariant
  bilinear map.
* `ComplementaryLemmas.DifferentialOperators.derivative_smul`: the derivative of an equivariant action of
  the differential operators.
-/

noncomputable section

universe u

open DiffOpCat HopfAlgebra

namespace ComplementaryLemmas

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K}

/-- **The derivative of an equivariant bilinear map** obeys the Leibniz rule. -/
theorem RegularFunctions.IsAlgebraic.apply_derivative₂ {V W U : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U] {ρ : Representation k K V}
    {σ : Representation k K W} {τ : Representation k K U}
    {a : PointDerivation k S.Ring → Module.End k V} {b : PointDerivation k S.Ring → Module.End k W}
    {c : PointDerivation k S.Ring → Module.End k U} (h : S.IsAlgebraic ρ a)
    (h' : S.IsAlgebraic σ b) (h'' : S.IsAlgebraic τ c) (B : V →ₗ[k] W →ₗ[k] U)
    (hB : ∀ x v w, B (ρ x v) (σ x w) = τ x (B v w)) (ξ : PointDerivation k S.Ring) (v : V) (w : W) :
    c ξ (B v w) = B (a ξ v) w + B v (b ξ w) := by
  have := (h.tprod h').map_derivative h'' (TensorProduct.lift B) (fun x t ↦ by
    induction t with
    | zero => simp
    | add t u ht hu => simp only [_root_.map_add, ht, hu]
    | tmul v w => simpa using hB x v w) ξ (v ⊗ₜ w)
  simpa using this.symm

/-- **The derivative of an equivariant action of the differential operators.** -/
theorem DifferentialOperators.derivative_smul {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {σ : K →* (A ≃ₐ[k] A)} {a : PointDerivation k S.Ring → Module.End k A}
    (h : S.IsAlgebraic ((AlgEquiv.toLinearMapHom k A).comp σ) a) {M : Type*} [AddCommGroup M]
    [Module k M] [Module (DiffOps k A) M] [IsScalarTower k (DiffOps k A) M]
    {ρ : Representation k K M} {b : PointDerivation k S.Ring → Module.End k M}
    (h' : S.IsAlgebraic ρ b)
    (hρ : ∀ x (P : DiffOps k A) m, ρ x (P • m) = conjugateOp (σ x) P • ρ x m)
    (ξ : PointDerivation k S.Ring) (P : DiffOps k A) (m : M) :
    b ξ (P • m) = (derivationOp (h.vectorField ξ) * P - P * derivationOp (h.vectorField ξ)) • m +
      P • b ξ m :=
  (isAlgebraic_representation h).apply_derivative₂ h' h' (Algebra.lsmul k k M).toLinearMap
    (fun x P m ↦ (hρ x P m).symm) ξ P m

end ComplementaryLemmas
