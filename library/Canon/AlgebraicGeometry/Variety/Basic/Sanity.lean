import Canon.AlgebraicGeometry.Variety.Basic
import Canon.Lemmas.RingTheory.InseparableSqrt
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Tests for affine algebras

`Algebra.IsAffineAlgebra k A`: `A` is finitely generated over the field `k` and stays reduced
after base change to an algebraic closure of `k`.
-/

namespace IsAffineAlgebraSanity

open TensorProduct Polynomial

/-- Agreement with the printed definition: `A` is an affine `k`-algebra exactly when it is
finitely generated and `K ⊗[k] A` is reduced, for any algebraic closure `K` of `k`. -/
theorem isAffineAlgebra_iff (k A K : Type*) [Field k] [CommRing A] [Algebra k A] [Field K]
    [Algebra k K] [IsAlgClosure k K] :
    Algebra.IsAffineAlgebra k A ↔ Algebra.FiniteType k A ∧ IsReduced (K ⊗[k] A) := by
  have : Algebra.IsAlgebraic k K := IsAlgClosure.isAlgebraic
  refine ⟨fun h => ⟨h.toFiniteType, inferInstance⟩, fun ⟨h1, h2⟩ => ?_⟩
  have : Algebra.IsGeometricallyReduced k A := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective
      (Algebra.TensorProduct.congr (IsAlgClosure.equiv k (AlgebraicClosure k) K)
        (AlgEquiv.refl (R := k) (A₁ := A))).toAlgHom (AlgEquiv.injective _)
  exact { }

/-- Property: an affine algebra is reduced. -/
theorem isReduced_of_isAffineAlgebra (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.IsAffineAlgebra k A] : IsReduced A :=
  Algebra.isReduced_of_isGeometricallyReduced k

/-- Property: polynomial rings over `k`, in any set of variables, are geometrically reduced:
`k̄ ⊗[k] k[σ]` is the domain `k̄[σ]`. -/
theorem isGeometricallyReduced_mvPolynomial (k σ : Type*) [Field k] :
    Algebra.IsGeometricallyReduced k (MvPolynomial σ k) := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  exact isReduced_of_injective
    (MvPolynomial.scalarRTensorAlgEquiv (R := k) (σ := σ) (N := AlgebraicClosure k)).toAlgHom
    (AlgEquiv.injective _)

/-- Instance: the coordinate ring `k[x₁, …, xₙ]` of affine space is an affine `k`-algebra. -/
theorem isAffineAlgebra_mvPolynomial (k σ : Type*) [Field k] [Finite σ] :
    Algebra.IsAffineAlgebra k (MvPolynomial σ k) :=
  haveI := isGeometricallyReduced_mvPolynomial k σ
  { }

/-- Degenerate case: `k` itself (the coordinate ring of a point) is an affine `k`-algebra. -/
theorem isAffineAlgebra_self (k : Type*) [Field k] : Algebra.IsAffineAlgebra k k :=
  haveI := isGeometricallyReduced_mvPolynomial k PEmpty.{1}
  haveI : Algebra.IsGeometricallyReduced k k :=
    Algebra.IsGeometricallyReduced.of_injective
      (MvPolynomial.isEmptyAlgEquiv k PEmpty.{1}).symm.toAlgHom (AlgEquiv.injective _)
  { }

/-- Non-instance: the dual numbers `k[ε]/(ε²)` are finitely generated but not reduced, so they
are not an affine algebra. -/
theorem not_isAffineAlgebra_dualNumber (k : Type*) [Field k] :
    ¬ Algebra.IsAffineAlgebra k (DualNumber k) := fun h => by
  have := isReduced_of_isAffineAlgebra k (DualNumber k)
  have h0 : (DualNumber.eps : DualNumber k) = 0 :=
    this.eq_zero _ ⟨2, by rw [sq, DualNumber.eps_mul_eps]⟩
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h0 : (1 : k) = 0)

/-- The monoid of exponents of monomials in infinitely many variables is not finitely
generated. -/
theorem not_fg_finsupp_nat : ¬ AddMonoid.FG (ℕ →₀ ℕ) := by
  rintro ⟨S, hS⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ f ∈ S, f n = 0 := by
    obtain ⟨n, hn⟩ := (S.biUnion Finsupp.support).exists_notMem
    exact ⟨n, fun f hf => by
      by_contra h
      exact hn (Finset.mem_biUnion.2 ⟨f, hf, Finsupp.mem_support_iff.2 h⟩)⟩
  have key : ∀ g ∈ AddSubmonoid.closure (S : Set (ℕ →₀ ℕ)), g n = 0 := fun g hg => by
    induction hg using AddSubmonoid.closure_induction with
    | mem f hf => exact hn f hf
    | zero => rfl
    | add f g _ _ hf hg => rw [Finsupp.add_apply, hf, hg]
  have := key (Finsupp.single n 1) (hS ▸ AddSubmonoid.mem_top _)
  simp at this

/-- Non-instance: a polynomial ring in infinitely many variables is a domain, and stays one
over an algebraic closure, but it is not finitely generated, so it is not an affine algebra. -/
theorem not_isAffineAlgebra_mvPolynomial_nat (k : Type*) [Field k] :
    ¬ Algebra.IsAffineAlgebra k (MvPolynomial ℕ k) := fun h =>
  not_fg_finsupp_nat (AddMonoidAlgebra.finiteType_iff_fg.1 h.toFiniteType)

/-- Non-instance separating "geometrically reduced" from "reduced": over `k = 𝔽₂(t)` the field
`k[Y]/(Y² - t)` is a finitely generated reduced `k`-algebra, but it is not an affine algebra:
over an algebraic closure `t` has a square root `s`, and `s ⊗ 1 - 1 ⊗ Y` is nilpotent. -/
theorem not_isAffineAlgebra_adjoinRoot_sqrt :
    Algebra.FiniteType (RatFunc (ZMod 2)) (AdjoinRoot (X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2)))) ∧
      IsReduced (AdjoinRoot (X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2)))) ∧
      ¬ Algebra.IsAffineAlgebra (RatFunc (ZMod 2))
        (AdjoinRoot (X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2)))) := by
  refine ⟨inferInstance, InseparableSqrt.isReduced_adjoinRoot_X_sq_sub_C_ratFuncX _, fun h => ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (RatFunc (ZMod 2)) (AlgebraicClosure (RatFunc (ZMod 2))) RatFunc.X)
    (n := 2) two_pos
  exact InseparableSqrt.not_isReduced_tensorProduct_adjoinRoot_sq _ s hs inferInstance

end IsAffineAlgebraSanity
