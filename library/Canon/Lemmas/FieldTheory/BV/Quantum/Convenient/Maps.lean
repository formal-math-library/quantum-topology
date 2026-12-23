/-
Bounded operations on quantum observables.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Probe

/-!
# Bounded operations on quantum observables

A probe on a larger open is a probe on the smaller one, so the inclusion is bounded; the value of
a multiple by a formal series in `ħ` on a probe is a combination of values of the lower orders,
so the multiplication is bounded.

## Main results

* `BVTheory.isScalarlyBoundedMap_eval_id`: the inclusion into a larger open is bounded.
* `BVTheory.ObservableProbe.eval_powerSeries_smul`: the value of a multiple.
* `BVTheory.isScalarlyBounded_eval_image2_smul`: multiples of bounded sets are bounded.
-/

open scoped Manifold ContDiff
open MeasureTheory Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {U : Set M}
  {B : Set (QuantumSeries G)} {O : QuantumSeries G}

/-- A probe on a larger open restricts to one on the smaller. -/
def ObservableProbe.restrictOpen {V : Set M} (q : ObservableProbe G V) (hUV : U ⊆ V) :
    ObservableProbe G U :=
  ⟨q.index, q.parametrix, q.kernel, q.isTestKernel, fun W K C hW hK hC hc =>
    q.eventually_leaves W K C hW hK (hC.trans hUV) hc⟩

/-- The inclusion into a larger open is bounded. -/
theorem isScalarlyBoundedMap_eval_id {V : Set M} (hUV : U ⊆ V) (S : Set (QuantumSeries G)) :
    IsScalarlyBoundedMap (ObservableProbe.eval (G := G) (U := U))
      (ObservableProbe.eval (G := G) (U := V)) S id := fun _ _ hB q => by
  obtain ⟨c, hc⟩ := hB (q.restrictOpen hUV)
  refine ⟨c, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  exact hc O hO

/-- The same parametrices and kernels read at another order in `ħ`. -/
def ObservableProbe.atOrder (q : ObservableProbe G U) (i : ℕ) : ObservableProbe G U :=
  ⟨(i, q.index.2), q.parametrix, q.kernel, q.isTestKernel, q.eventually_leaves⟩

/-- The value of a multiple by a series in `ħ` combines those of the lower orders. -/
theorem ObservableProbe.eval_powerSeries_smul (q : ObservableProbe G U) (c : PowerSeries ℝ)
    (hO : HasSupportsOverCompacts U ({O} : Set (QuantumSeries G)))
    (hd : ∀ a Φ, IsDistribution (O a Φ)) :
    q.eval (c • O) =
      ∑ p ∈ antidiagonal q.index.1, PowerSeries.coeff p.1 c * (q.atOrder p.2).eval O := by
  choose N hN using fun i => hO.exists_forall_eq_zero (by rintro P rfl; exact hd) (q.atOrder i)
  let N' := (antidiagonal q.index.1).sup fun p => N p.2
  have hle : ∀ p ∈ antidiagonal q.index.1, N p.2 ≤ N' := fun p hp =>
    Finset.le_sup (f := fun p : ℕ × ℕ => N p.2) hp
  have hterm : ∀ j, (c • O) q.index (q.parametrix j) (q.kernel j) =
      ∑ p ∈ antidiagonal q.index.1,
        PowerSeries.coeff p.1 c * O (p.2, q.index.2) (q.parametrix j) (q.kernel j) := fun j => by
    rw [QuantumSeries.smul_apply, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
  have hp : ∀ p ∈ antidiagonal q.index.1, (q.atOrder p.2).eval O =
      ∑ j ∈ Finset.range N', O (p.2, q.index.2) (q.parametrix j) (q.kernel j) := fun p hp =>
    (q.atOrder p.2).eval_eq_sum (N := N') fun j hj => hN p.2 O rfl j ((hle p hp).trans hj)
  rw [q.eval_eq_sum (N := N') fun j hj => ?_, Finset.sum_congr rfl fun j _ => hterm j,
    Finset.sum_comm]
  · exact Finset.sum_congr rfl fun p h => by rw [hp p h, Finset.mul_sum]
  · rw [hterm j]
    exact Finset.sum_eq_zero fun p h =>
      mul_eq_zero_of_right _ (hN p.2 O rfl j ((hle p h).trans hj))

/-- **Multiples of bounded sets** by bounded sets of series in `ħ` are bounded. -/
theorem isScalarlyBounded_eval_image2_smul {A : Set (PowerSeries ℝ)}
    (hd : ∀ O ∈ B, ∀ a Φ, IsDistribution (O a Φ))
    (hsupp : ∀ O ∈ B, HasSupportsOverCompacts U ({O} : Set (QuantumSeries G)))
    (hA : IsScalarlyBounded (fun i c => PowerSeries.coeff i c) A)
    (hB : IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) B) :
    IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) (Set.image2 (· • ·) A B) := by
  intro q
  choose a ha using hA
  choose b hb using fun i => hB (q.atOrder i)
  refine ⟨∑ p ∈ antidiagonal q.index.1, |a p.1| * |b p.2|, ?_⟩
  rintro _ ⟨c, hc, O, hO, rfl⟩
  rw [q.eval_powerSeries_smul c (hsupp O hO) (hd O hO)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul ((ha p.1 c hc).trans (le_abs_self _)) ((hb p.2 O hO).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)

end BVTheory
