import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FunctorFibre
import Mathlib.Algebra.DualNumber

/-!
# The reduction of the dual numbers

## Main results

* `DerivedGeometry.nonempty_reducedPiZero_dualNumber_equiv`: for the dual numbers of a reduced ring
  `k` as a discrete animated algebra, `(π₀ A)_red` is `k`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

/-- The reduced quotient of the components of the dual numbers of a reduced ring is the ring. -/
theorem nonempty_reducedPiZero_dualNumber_equiv (k : Type u) [CommRing k] [IsReduced k] :
    Nonempty (((animatedAlgebras.reducedPiZero k).app _
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k (DualNumber k))))).obj 0 ≃ k) := by
  obtain ⟨e⟩ := nonempty_reducedPiZero_ofAlgebraFunctor_iso k (CommAlgCat.of k (DualNumber k))
  refine ⟨(CommAlgCat.algEquivOfIso e).toEquiv.trans (Equiv.ofBijective
    (fun c : k => Ideal.Quotient.mk (nilradical (DualNumber k)) (TrivSqZeroExt.inl c))
      ⟨fun c d h => ?_, fun y => ?_⟩).symm⟩
  · obtain ⟨n, hn⟩ := mem_nilradical.1 (Ideal.Quotient.eq.1 h)
    have : (c - d) ^ n = 0 := by
      simpa [← TrivSqZeroExt.inl_sub, ← TrivSqZeroExt.inl_pow] using congrArg TrivSqZeroExt.fst hn
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x.fst, (Ideal.Quotient.eq.2 (mem_nilradical.2 ⟨2, ?_⟩)).symm⟩
    rw [pow_two]
    ext <;> simp

end DerivedGeometry
