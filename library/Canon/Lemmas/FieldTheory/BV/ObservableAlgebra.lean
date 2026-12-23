/-
Classical observables form a commutative factorization algebra of complexes.
-/
import Canon.FieldTheory.P0Algebra
import Canon.Lemmas.FieldTheory.AlgebraOfElements
import Canon.Lemmas.FieldTheory.WeissDescentCriterion
import Canon.Lemmas.FieldTheory.BV.CELeibniz
import Canon.Lemmas.FieldTheory.BV.DegreeBound
import Canon.Lemmas.FieldTheory.BV.WeissRows

/-!
# The factorization algebra of classical observables

On each open the classical observables are a commutative dg algebra.  Its prefactorization
algebra satisfies descent for Weiss covers, since in each polynomial degree the Čech rows are
exact and the degrees are bounded above.

## Main results

* `BVTheory.LInfinityTheory.observables_isCommDGAlgebraOn`
* `BVTheory.LInfinityTheory.exists_isAlgebraOfElements_observables`
* `BVTheory.LInfinityTheory.observables_satisfiesWeissDescent`
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

universe u

namespace BVTheory

namespace LInfinityTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] (T : LInfinityTheory n M)

/-- An observable is a sequence of coefficients. -/
theorem mem_observables_iff {U : Opens M} {q : ℤ} {O : Jet T.bundle} :
    O ∈ T.observables U q ↔ ∀ k, O k ∈ observableTerms T.bundle k (U : Set M) q :=
  ⟨fun h k => IsClassicalObservable.coeff h k, isClassicalObservable_of_coeff⟩

/-- The observables on a smaller open are observables on a larger one. -/
theorem observables_mono {U V : Opens M} (h : U ≤ V) (q : ℤ) :
    T.observables U q ⊆ T.observables V q :=
  fun _ hO => T.mem_observables_iff.2 fun k =>
    observableTerms_mono h (T.mem_observables_iff.1 hO k)

/-- **The observables on an open form a commutative dg algebra.** -/
theorem observables_isCommDGAlgebraOn (U : Opens M) :
    IsCommDGAlgebraOn ℝ (T.observables U) (observableOne T.bundle) observableMul
      T.ceDifferential where
  zero_mem _ := T.mem_observables_iff.2 fun _ => Submodule.zero_mem _
  add_mem _ _ ha _ hb := T.mem_observables_iff.2 fun k =>
    Submodule.add_mem _ (T.mem_observables_iff.1 ha k) (T.mem_observables_iff.1 hb k)
  smul_mem _ c a ha := T.mem_observables_iff.2 fun k =>
    Submodule.smul_mem _ c (T.mem_observables_iff.1 ha k)
  one_mem := observableOne_mem _
  mul_mem _ _ _ ha _ hb := observableMul_mem ha hb
  d_mem _ _ ha := T.ceDifferential_mem ha
  add_mul _ _ a _ a' _ b _ := observableMul_add_left a a' b
  smul_mul _ _ c a _ b _ := observableMul_smul_left c a b
  one_mul _ _ ha := observableOne_mul ha
  mul_assoc _ _ _ _ ha _ hb _ hc := observableMul_assoc ha hb hc
  mul_comm _ _ _ ha _ hb := observableMul_comm ha hb
  d_add _ a _ b _ := T.ceDifferential_add a b
  d_smul _ c a _ := T.ceDifferential_smul c a
  d_d _ _ ha := T.ceDifferential_ceDifferential ha
  d_mul _ _ _ ha _ hb := T.ceDifferential_observableMul ha hb

/-- **The prefactorization algebra of observables**: extensions are inclusions and the structure
maps are products of extensions. -/
theorem exists_isAlgebraOfElements_observables :
    ∃ (F : PrefactorizationAlgebra.{u} ℝ M) (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
      F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
          T.ceDifferential ∧
        ∀ (k : ℕ) (U : Fin k → Opens M) (W : Opens M) (hU : ∀ i, U i ≤ W)
          (h : Pairwise fun i j => Disjoint (U i) (U j)) (p : Fin k → ℤ) (r : ℤ)
          (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)),
          e W r (F.prod U hU h hr a) =
            (List.ofFn fun i => e (U i) (p i) (a i)).foldr observableMul (observableOne T.bundle) :=
  IsCommDGAlgebraOn.exists_isAlgebraOfElements T.observables_isCommDGAlgebraOn
    fun h q => T.observables_mono h q

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- **The differential is triangular**: its coefficient of degree `m` depends on those of degree
at most `m`. -/
theorem ceDifferential_congr_le {U : Set M} {q : ℤ} {A B : Jet T.bundle}
    (hA : IsClassicalObservable U q A) (hB : IsClassicalObservable U q B) {m : ℕ}
    (h : ∀ j ≤ m, A j = B j) : T.ceDifferential A m = T.ceDifferential B m := by
  refine onSmooth_congr fun w hw => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun π _ => ?_
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hp
  obtain _ | a := a
  · have h0 : ∀ u : Kernel T.bundle (0 + b), applyFirst (T.bracket 0) u = 0 := fun u =>
      funext fun y => funext fun γ => by simp [applyFirst_eq, T.bracket_zero]
    rw [h0, (hA.isDistribution _).map_zero, (hB.isDistribution _).map_zero]
  · rw [h (1 + b) (by omega)]

/-- The observables are cut out degree by degree, and the differential looks for each degree at
those up to it. -/
theorem isLocallyFiniteComplex_observables :
    Cech.IsLocallyFiniteComplex
      (fun (U : Opens M) q k => (observableTerms T.bundle k (U : Set M) q).toAddSubgroup)
      (fun k => Finset.range (k + 1)) T.ceDifferential where
  mono h _ _ := observableTerms_mono h
  bound k := by
    obtain ⟨N, hN⟩ := exists_observableTerms_eq_bot T.bundle k
    exact ⟨N, fun U q hq => by simp [hN (U : Set M) q hq]⟩
  d_mem _ _ _ hx := T.mem_observables_iff.1 (T.ceDifferential_mem (T.mem_observables_iff.2 hx))
  d_add _ _ x y _ _ := T.ceDifferential_add x y
  d_congr _ _ _ _ hx hy k h := T.ceDifferential_congr_le (T.mem_observables_iff.2 hx)
    (T.mem_observables_iff.2 hy) fun j hj => h j (Finset.mem_range.2 (by omega))
  d_d _ _ _ hx := T.ceDifferential_ceDifferential (T.mem_observables_iff.2 hx)

/-- **Observables satisfy descent for Weiss covers.** -/
theorem observables_satisfiesWeissDescent :
    SatisfiesWeissDescent T.observables T.ceDifferential :=
  satisfiesWeissDescent_of_exact T.isLocallyFiniteComplex_observables
    (fun _ _ => Finset.mem_range_succ_iff.1) (fun _ _ _ => T.mem_observables_iff)
    fun _ _ _ hV _ _ => isStablePiece_observableTerms.cech_exact hV

end LInfinityTheory

end BVTheory
