/-
The product of series in `ħ` of observables with compact support.
-/
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Algebra

/-!
# Products of series of observables

For series in `ħ` whose coefficients are functionals with compact support the product of series is
`ℝ[[ħ]]`-bilinear, graded commutative, associative and unital.  It is written with the product of
observables, which takes the value zero on arrays that are not smooth, so that the coefficients
are functionals again.

## Main definitions and results

* `BVTheory.seriesObservableMul`: the product; `BVTheory.seriesObservableMul_apply`.
* `BVTheory.seriesObservableMul_comm`, `BVTheory.seriesObservableMul_assoc`.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- The product of series in `ħ`, zero on arrays that are not smooth. -/
def seriesObservableMul (A B : Series E) : Series E :=
  fun i => ∑ q ∈ antidiagonal i, observableMul (A q.1) (B q.2)

/-- On smooth arrays it is the product of series. -/
theorem seriesObservableMul_apply (A B : Series E) (i m : ℕ) {s : Kernel E m}
    (hs : IsSmoothKernel s) : seriesObservableMul A B i m s = seriesMul A B i m s := by
  simp only [seriesObservableMul, seriesMul, Finset.sum_apply, observableMul]
  exact Finset.sum_congr rfl fun q _ => onSmooth_apply _ hs

/-- The coefficient at `ħ^i` of degree `m` sees the factors in orders up to `i` and degrees up
to `m`. -/
theorem seriesObservableMul_congr {A A' B B' : Series E} {i m : ℕ}
    (hA : ∀ j ≤ i, ∀ l ≤ m, A j l = A' j l) (hB : ∀ j ≤ i, ∀ l ≤ m, B j l = B' j l) :
    seriesObservableMul A B i m = seriesObservableMul A' B' i m := by
  simp only [seriesObservableMul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [observableMul_eq_sum, observableMul_eq_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hq hp
  rw [hA _ (by omega) _ (by omega), hB _ (by omega) _ (by omega)]

/-- The product is additive in the first factor. -/
theorem seriesObservableMul_add_left (A A' B : Series E) :
    seriesObservableMul (A + A') B = seriesObservableMul A B + seriesObservableMul A' B :=
  funext fun i => by
    simp only [seriesObservableMul, Pi.add_apply, observableMul_add_left, Finset.sum_add_distrib]

/-- The product of observables is additive on finite sums in the first factor. -/
theorem observableMul_sum_left {ι : Type*} (t : Finset ι) (X : ι → Jet E) (Y : Jet E) :
    observableMul (∑ r ∈ t, X r) Y = ∑ r ∈ t, observableMul (X r) Y :=
  map_sum (AddMonoidHom.mk' (observableMul · Y) fun A A' => observableMul_add_left A A' Y) X t

/-- The product commutes with formal series in `ħ` in the first factor. -/
theorem seriesObservableMul_seriesSMul_left (c : PowerSeries ℝ) (A B : Series E) :
    seriesObservableMul (seriesSMul c A) B = seriesSMul c (seriesObservableMul A B) :=
  funext fun i => by
    simp only [seriesObservableMul, seriesSMul, observableMul_sum_left, observableMul_smul_left,
      Finset.smul_sum]
    exact sum_antidiagonal_triple i fun a b b' => PowerSeries.coeff a c • observableMul (A b) (B b')

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {d e f : ℤ} {A B : Series E}

omit [T2Space M] in
/-- The product of observables is additive on finite sums in the second factor. -/
theorem observableMul_sum_right {ι : Type*} (t : Finset ι) {X : Jet E} {Y : ι → Jet E}
    (hX : IsClassicalObservable Set.univ d X)
    (hY : ∀ r ∈ t, IsClassicalObservable Set.univ e (Y r)) :
    observableMul X (∑ r ∈ t, Y r) = ∑ r ∈ t, observableMul X (Y r) := funext fun m => by
  simp only [Finset.sum_apply, observableMul_eq_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => mulTerm_sum_right (hX.isDistribution _)
    (hX.hasCompactSupportIn _).isCompact_distSupport t (fun r hr => (hY r hr).isDistribution _)
    fun r hr => ((hY r hr).hasCompactSupportIn _).isCompact_distSupport

/-- The coefficients of a product are observables. -/
theorem seriesObservableMul_mem (hA : ∀ j, IsClassicalObservable Set.univ d (A j))
    (hB : ∀ j, IsClassicalObservable Set.univ e (B j)) (i : ℕ) :
    IsClassicalObservable Set.univ (d + e) (seriesObservableMul A B i) :=
  isClassicalObservable_of_coeff fun m => by
    rw [seriesObservableMul, Finset.sum_apply]
    exact Submodule.sum_mem _ fun q _ => (observableMul_mem (hA q.1) (hB q.2)).coeff m

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Orders in `ħ` split in either order. -/
theorem sum_antidiagonal_swap' {G : Type*} [AddCommMonoid G] (i : ℕ) (f : ℕ → ℕ → G) :
    ∑ q ∈ antidiagonal i, f q.1 q.2 = ∑ q ∈ antidiagonal i, f q.2 q.1 :=
  Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun p => by simp [add_comm]) fun p _ => rfl

/-- **The product is graded commutative.** -/
theorem seriesObservableMul_comm (hA : ∀ j, IsClassicalObservable Set.univ d (A j))
    (hB : ∀ j, IsClassicalObservable Set.univ e (B j)) :
    seriesObservableMul A B = (d * e).negOnePow • seriesObservableMul B A := funext fun i => by
  simp only [seriesObservableMul, Pi.smul_apply, Finset.smul_sum]
  rw [sum_antidiagonal_swap' i fun a b => (d * e).negOnePow • observableMul (B a) (A b)]
  exact Finset.sum_congr rfl fun q _ => observableMul_comm (hA q.1) (hB q.2)

omit [T2Space M] in
/-- The product is additive in the second factor. -/
theorem seriesObservableMul_add_right {B' : Series E}
    (hA : ∀ j, IsClassicalObservable Set.univ d (A j))
    (hB : ∀ j, IsClassicalObservable Set.univ e (B j))
    (hB' : ∀ j, IsClassicalObservable Set.univ e (B' j)) :
    seriesObservableMul A (B + B') = seriesObservableMul A B + seriesObservableMul A B' :=
  funext fun i => by
    simp only [seriesObservableMul, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simpa [Fin.sum_univ_two] using observableMul_sum_right (Finset.univ : Finset (Fin 2))
      (hA q.1) (Y := ![B q.2, B' q.2]) fun r _ => by fin_cases r <;> [exact hB q.2; exact hB' q.2]

/-- **The product is associative.** -/
theorem seriesObservableMul_assoc {C : Series E}
    (hA : ∀ j, IsClassicalObservable Set.univ d (A j))
    (hB : ∀ j, IsClassicalObservable Set.univ e (B j))
    (hC : ∀ j, IsClassicalObservable Set.univ f (C j)) :
    seriesObservableMul (seriesObservableMul A B) C =
      seriesObservableMul A (seriesObservableMul B C) := funext fun i => by
  calc seriesObservableMul (seriesObservableMul A B) C i
      = ∑ q ∈ antidiagonal i, ∑ r ∈ antidiagonal q.1,
          observableMul (observableMul (A r.1) (B r.2)) (C q.2) := by
        simp only [seriesObservableMul, observableMul_sum_left]
    _ = ∑ q ∈ antidiagonal i, ∑ r ∈ antidiagonal q.2,
          observableMul (observableMul (A q.1) (B r.1)) (C r.2) :=
        sum_antidiagonal_triple i fun a b c => observableMul (observableMul (A a) (B b)) (C c)
    _ = seriesObservableMul A (seriesObservableMul B C) i := by
        simp only [seriesObservableMul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [observableMul_sum_right _ (hA q.1) fun r _ => observableMul_mem (hB r.1) (hC r.2)]
        exact Finset.sum_congr rfl fun r _ => observableMul_assoc (hA q.1) (hB r.1) (hC r.2)

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A series concentrated in order zero multiplies coefficient by coefficient. -/
theorem seriesObservableMul_single (hA : ∀ j, IsClassicalObservable Set.univ d (A j)) :
    seriesObservableMul (Pi.single 0 (observableOne E)) A = A := funext fun i => by
  rw [seriesObservableMul, Finset.sum_eq_single (0, i)]
  · rw [Pi.single_eq_same, observableOne_mul (hA i)]
  · rintro ⟨a, b⟩ hab hne
    have ha : a ≠ 0 := fun h => hne (by rw [Finset.mem_antidiagonal] at hab; subst h; simp_all)
    rw [Pi.single_eq_of_ne ha]
    simpa using observableMul_sum_left (∅ : Finset ℕ) (fun _ => (0 : Jet E)) (A b)
  · simp

end BVTheory
