/-
The coordinate ring of a complex algebraic set is smooth exactly when the set is a submanifold.
-/
import Canon.Lemmas.Checks.NonsingularPoints
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Mathlib.RingTheory.Nullstellensatz

/-!
# Smooth coordinate rings and submanifolds

For a complex affine algebraic set `Z`, the algebra of its polynomial functions is smooth over `ℂ`
exactly when `Z` is a complex submanifold near each of its points.

## Main results

* `Checks.SmoothPoints.smooth_iff_isSubmanifoldAt`.
-/

open MvPolynomial Topology Filter FurtherNotions.WeightFiltration

namespace Checks.SmoothPoints

variable {σ : Type} [Fintype σ] {Z : Set (σ → ℂ)}

/-- **The coordinate ring of a complex algebraic set is smooth over `ℂ` exactly when the set is a
complex submanifold** near each of its points. -/
theorem smooth_iff_isSubmanifoldAt
    (hZ : ∀ x, (∀ p ∈ vanishingIdeal ℂ Z, eval x p = 0) → x ∈ Z) :
    Algebra.Smooth ℂ (MvPolynomial σ ℂ ⧸ vanishingIdeal ℂ Z) ↔ ∀ x ∈ Z, IsSubmanifoldAt Z x := by
  have hZ' (x) : ∀ᶠ y in 𝓝 x, (∀ p ∈ vanishingIdeal ℂ Z, eval y p = 0) → y ∈ Z :=
    Eventually.of_forall hZ
  refine ⟨fun _ x hx => ?_, fun h => ?_⟩
  · obtain ⟨m, hmp, hm⟩ := exists_pointIdeal (J := vanishingIdeal ℂ Z) (w := x) fun p hp => hp x hx
    refine isSubmanifoldAt hx (hZ' x) hm ?_
    exact Algebra.isRegularLocalRing_of_mem_smoothLocus ℂ ⟨m, hmp⟩
      (by rw [Algebra.smoothLocus_eq_univ]; trivial)
  · have : Algebra.FinitePresentation ℂ (MvPolynomial σ ℂ ⧸ vanishingIdeal ℂ Z) :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
    refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun q => ?_), this⟩
    -- a maximal ideal over a prime ideal is the ideal of a point
    obtain ⟨M, hM, hqM⟩ := q.asIdeal.exists_le_maximal q.2.ne_top
    have hc := Ideal.comap_isMaximal_of_surjective _
      (Ideal.Quotient.mk_surjective (I := vanishingIdeal ℂ Z)) (K := M)
    obtain ⟨x, hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hc
    have hm : M.comap (Ideal.Quotient.mk (vanishingIdeal ℂ Z)) = RingHom.ker (eval x) := by
      rw [hx]
      ext p
      rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, RingHom.mem_ker]
    have hxZ : x ∈ Z := hZ x fun p hp => by
      rw [← RingHom.mem_ker, ← hm, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hp]
      exact M.zero_mem
    have := isRegularLocalRing hxZ (hZ' x) hm (h x hxZ)
    exact (PrimeSpectrum.le_iff_specializes q ⟨M, hM.isPrime⟩).1 hqM |>.mem_open
      (Algebra.isOpen_smoothLocus) (Algebra.mem_smoothLocus_of_isRegularLocalRing ℂ ⟨M, hM.isPrime⟩)

end Checks.SmoothPoints
