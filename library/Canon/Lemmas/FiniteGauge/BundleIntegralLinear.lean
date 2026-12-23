/-
The integral over flat bundles is linear in the function and commutes with conjugation.
-/
import Canon.Lemmas.FiniteGauge.BundleIntegral

/-!
# Linearity of the integral over flat bundles

The integral `FiniteGauge.bundleIntegral B C F` over the flat bundles in a set `C`, with the
gauge fixed on `B`, is a sum over the gauge classes of `C`.  This file collects its behaviour
in the function `F`:

* `FiniteGauge.bundleIntegral_congr_of_mem`: it depends only on the values of `F` on `C`;
* `FiniteGauge.bundleIntegral_add`: it is additive, when `C` has finitely many classes;
* `FiniteGauge.conj_bundleIntegral`: it commutes with complex conjugation.

Homogeneity is `FiniteGauge.bundleIntegral_mul_const`.
-/

open scoped ComplexConjugate

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

/-- The integral over flat bundles depends only on the values of the function on the set. -/
theorem bundleIntegral_congr_of_mem (B : Set X) (C : Set (PathTransport X G))
    {F F' : PathTransport X G → ℂ} (h : ∀ ρ ∈ C, F ρ = F' ρ) :
    bundleIntegral B C F = bundleIntegral B C F' := by
  unfold bundleIntegral
  exact finsum_congr fun c => by rw [h _ c.out.2]

/-- The integral over flat bundles of a sum of two functions is the sum of the integrals, when
the set of bundles has finitely many gauge classes. -/
theorem bundleIntegral_add (B : Set X) (C : Set (PathTransport X G))
    [Finite (Quotient (gaugeSetoid B C))] (F F' : PathTransport X G → ℂ) :
    bundleIntegral B C (fun ρ => F ρ + F' ρ) = bundleIntegral B C F + bundleIntegral B C F' := by
  unfold bundleIntegral
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr fun c => add_div _ _ _

/-- The complex conjugate of an integral over flat bundles is the integral of the conjugate. -/
theorem conj_bundleIntegral (B : Set X) (C : Set (PathTransport X G))
    (F : PathTransport X G → ℂ) :
    conj (bundleIntegral B C F) = bundleIntegral B C fun ρ => conj (F ρ) := by
  have h := AddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).toAddMonoidHom
    (starRingEnd ℂ).injective (fun c : Quotient (gaugeSetoid B C) => F c.out.1 /
      (Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℂ))
  refine h.trans (finsum_congr fun c => ?_)
  change conj (F c.out.1 / _) = conj (F c.out.1) / _
  rw [map_div₀, Complex.conj_natCast]

end FiniteGauge
