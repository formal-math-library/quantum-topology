import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeLocal
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The degree is constant on a connected base

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.BundleClass.degree_baseChange_eq`.
-/

noncomputable section

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.BundleClass

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {R : Type u} [CommRing R]
  [Algebra k R] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

/-- The degree of a class over a field. -/
def degree : C.BundleClass K →* Multiplicative ℤ :=
  .mk' (fun a ↦ .ofAdd (a.euler - (1 : C.BundleClass K).euler)) fun a b ↦ by
    rw [euler_mul, ← ofAdd_add]
    congr 1
    ring

variable [Algebra R K] [IsScalarTower k R K] [Algebra R K'] [IsScalarTower k R K']

/-- The degree at the points of the base is locally constant. -/
theorem exists_degree_baseChange_eq_near (a : C.BundleClass R) :
    ∃ r, algebraMap R K r ≠ 0 ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] [Algebra R K']
      [IsScalarTower k R K'], algebraMap R K' r ≠ 0 →
        degree (baseChange K' a) = degree (baseChange K a) := by
  obtain ⟨r, hr, h⟩ := exists_euler_baseChange_eq_near a (K := K)
    ((baseChange K a).euler - (1 : C.BundleClass K).euler) (by ring)
  refine ⟨r, hr, fun K' _ _ _ _ hr' ↦ congrArg Multiplicative.ofAdd ?_⟩
  rw [h K' hr']
  ring

variable (K K') in
/-- **The degree at the points of a connected base is constant.** -/
theorem degree_baseChange_eq [PreconnectedSpace (PrimeSpectrum R)] (a : C.BundleClass R) :
    degree (baseChange K a) = degree (baseChange K' a) := by
  let d (p : PrimeSpectrum R) := degree (baseChange p.asIdeal.ResidueField a)
  have hd : IsLocallyConstant d := (IsLocallyConstant.iff_exists_open _).2 fun p ↦ by
    obtain ⟨r, hr, h⟩ := exists_degree_baseChange_eq_near (K := p.asIdeal.ResidueField) a
    refine ⟨PrimeSpectrum.basicOpen r, (PrimeSpectrum.basicOpen r).2, ?_, fun q hq ↦ h _ ?_⟩
    · simpa [Ideal.algebraMap_residueField_eq_zero] using hr
    · simpa [Ideal.algebraMap_residueField_eq_zero] using hq
  have key (K : Type u) [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] :
      d ⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩ = degree (baseChange K a) := by
    obtain ⟨r, hr, h⟩ := exists_degree_baseChange_eq_near (K := K) a
    exact h _ (by simpa [Ideal.algebraMap_residueField_eq_zero] using hr)
  rw [← key K, ← key K']
  exact hd.apply_eq_of_preconnectedSpace _ _

end ClassicalLanglands.Picard.TwoChartCurve.BundleClass
