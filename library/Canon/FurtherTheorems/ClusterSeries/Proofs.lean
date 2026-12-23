/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.ClusterSeries.Members
import Canon.Lemmas.StandardForms.ClusterType.SignSymmetrizable
import Canon.FurtherTheorems.ClusterSeries.Statements
import Canon.StandardForms.ClusterType.Proofs.Classification
import Canon.StandardForms.ClusterType.Proofs.SeriesClasses

/-!
# The Cartan–Killing type determines the series

The proof that series of finite type with one Cartan–Killing type are strongly isomorphic.

## Main results

* `FurtherTheorems.ClusterSeries.isStronglyIsomorphicSeries_of_sameCartanKillingType_proved`
-/

open Cluster StandardForms.ClusterType
open ClusterAlgebra (CoefficientSemifield)

universe u v w

namespace FurtherTheorems.ClusterSeries

/-- **Series of one Cartan–Killing type are strongly isomorphic.**

Route: as in the source, the matrices are joined by mutations and a renumbering.  The symmetrizer
comes from the counterpart (`isSkewSymmetrizable_of_isFiniteTypeCartan`).  A Dynkin diagram is a
forest, so matrices with one counterpart differ by mutations at sinks and sources; this is
`sameExchangeType_of_sameCartanKillingType`.  Each mutation acts bijectively on coefficient tuples
for a given matrix, which gives the bijection of the members
(`exists_equiv_isStronglyIsomorphic`). -/
theorem isStronglyIsomorphicSeries_of_sameCartanKillingType_proved (P : Type u)
    [CoefficientSemifield P] :
    (∀ {n n' : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (B' : Matrix (Fin n') (Fin n') ℤ),
      IsSignSkewSymmetric B → IsSignSkewSymmetric B' →
      B.cartanCounterpart.IsFiniteTypeCartan → B'.cartanCounterpart.IsFiniteTypeCartan →
      B.cartanCounterpart.SameCartanKillingType B'.cartanCounterpart →
        IsStronglyIsomorphicSeries P B B' ∧
        ∃ e : (Fin n → P) ≃ (Fin n' → P), ∀ {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
          {F' : Type w} [Field F'] [Algebra (MonoidAlgebra ℤ P) F'] (S : SemifieldSeed P F (Fin n))
          (S' : SemifieldSeed P F' (Fin n')), S.B = B → S'.B = B' → S'.y = e S.y →
            IsStronglyIsomorphic S S') ∧
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ), A.IsFiniteTypeCartan →
      ∀ B B' : Matrix (Fin n) (Fin n) ℤ, IsSignSkewSymmetric B → IsSignSkewSymmetric B' →
        B.cartanCounterpart = A → B'.cartanCounterpart = A → IsStronglyIsomorphicSeries P B B' := by
  have key {n n' : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {B' : Matrix (Fin n') (Fin n') ℤ}
      (hB : IsSignSkewSymmetric B) (hB' : IsSignSkewSymmetric B')
      (hf : B.cartanCounterpart.IsFiniteTypeCartan) (hf' : B'.cartanCounterpart.IsFiniteTypeCartan)
      (h : B.cartanCounterpart.SameCartanKillingType B'.cartanCounterpart) :
      IsStronglyIsomorphicSeries P B B' :=
    have hs := isSkewSymmetrizable_of_isFiniteTypeCartan hB hf
    have hs' := isSkewSymmetrizable_of_isFiniteTypeCartan hB' hf'
    isStronglyIsomorphicSeries_iff.2
      ⟨hs, hs', sameExchangeType_of_sameCartanKillingType hs hs' hf h⟩
  refine ⟨fun B B' hB hB' hf hf' h => ⟨key hB hB' hf hf' h, ?_⟩, ?_⟩
  · obtain ⟨e, he⟩ := exists_equiv_of_sameCartanKillingType (P := P)
      (isSkewSymmetrizable_of_isFiniteTypeCartan hB hf)
      (isSkewSymmetrizable_of_isFiniteTypeCartan hB' hf') hf h
    exact ⟨e, fun S S' => he _ _ S S'⟩
  · rintro n A hA B B' hB hB' rfl hAB
    exact key hB hB' hA (hAB ▸ hA) (hAB ▸ sameCartanKillingType_refl _)

end FurtherTheorems.ClusterSeries
