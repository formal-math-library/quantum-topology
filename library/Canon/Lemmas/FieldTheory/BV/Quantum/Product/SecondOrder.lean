/-
The operator of the linearised flow of a kernel of any degree on products of series.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Closure
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Series
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Series

/-!
# Flow operators on products of series

For a kernel of degree `e` and a series of degree zero with compact supports, the operator of the
linearised flow is of second order: on the product of two series of observables it is a signed
derivation up to `ħ` times the cross contraction of the two factors.

## Main results

* `BVTheory.flowOperator_seriesObservableMul_signed`: the rule.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {K : Kernel E 2} {e p q : ℤ}
  {G A B : Series E} {X a b : Jet E}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Signs as real numbers. -/
theorem negOnePow_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℤ) (x : V) :
    k.negOnePow • x = (-1 : ℝ) ^ k • x := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow]

/-- The cross contraction with an observable of degree zero is a signed derivation in the second
argument. -/
theorem observableCross_observableMul_right_signed (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (hX : IsClassicalObservable Set.univ 0 X)
    (ha : IsClassicalObservable Set.univ p a) (hb : IsClassicalObservable Set.univ q b) :
    observableCross K X (observableMul a b) =
      (-1 : ℝ) ^ (e * q) • observableMul (observableCross K X a) b +
        observableMul a (observableCross K X b) := by
  have hXa : IsClassicalObservable Set.univ (p + e) (observableCross K X a) := by
    simpa using hX.observableCross_self hK hKe ha
  rw [observableCross_comm_of_zero hK hX (observableMul_mem ha hb),
    observableCross_observableMul_left hK ha hb hX, ← observableCross_comm_of_zero hK hX hb,
    ← observableCross_comm_of_zero hK hX ha, observableMul_comm hb hXa,
    negOnePow_smul_eq, smul_smul, neg_one_zpow_mul, add_comm]
  refine congrArg (fun z : ℝ => z • _ + _) (neg_one_zpow_congr ?_)
  push_cast
  generalize (p : ZMod 2) = u
  generalize (q : ZMod 2) = v
  generalize (e : ZMod 2) = c
  revert u v c
  decide

variable (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0)
  (hG : ∀ j, IsClassicalObservable Set.univ 0 (G j))
  (hA : ∀ j, IsClassicalObservable Set.univ p (A j))
  (hB : ∀ j, IsClassicalObservable Set.univ q (B j))
include hK hKe hG hA hB

/-- **The operator of the linearised flow along a series with compact supports** is a signed
derivation up to the cross contraction of the factors. -/
theorem flowOperator_seriesObservableMul_signed (i : ℕ) :
    flowOperator K G (seriesObservableMul A B) i =
      (-1 : ℝ) ^ (e * q) • seriesObservableMul (flowOperator K G A) B i +
        seriesObservableMul A (flowOperator K G B) i +
          shiftSeq id (fun k => ∑ r ∈ antidiagonal k, observableCross K (A r.1) (B r.2)) i := by
  -- the terms with the series of degree zero
  have hT : ∑ c ∈ antidiagonal i, observableCross K (G c.1) (seriesObservableMul A B c.2) =
      (-1 : ℝ) ^ (e * q) • seriesObservableMul
          (fun j => ∑ r ∈ antidiagonal j, observableCross K (G r.1) (A r.2)) B i +
        seriesObservableMul A
          (fun j => ∑ r ∈ antidiagonal j, observableCross K (G r.1) (B r.2)) i := by
    calc _ = ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.2,
          observableCross K (G c.1) (observableMul (A r.1) (B r.2)) :=
          Finset.sum_congr rfl fun c _ => observableCross_finsetSum_right hK (hG c.1)
            fun r _ => observableMul_mem (hA r.1) (hB r.2)
      _ = (-1 : ℝ) ^ (e * q) • ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.2,
            observableMul (observableCross K (G c.1) (A r.1)) (B r.2) +
          ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.2,
            observableMul (A r.1) (observableCross K (G c.1) (B r.2)) := by
          simp only [observableCross_observableMul_right_signed hK hKe (hG _) (hA _) (hB _),
            Finset.sum_add_distrib, Finset.smul_sum]
      _ = _ := by
          refine congrArg₂ (· + ·) (congrArg _ ?_) ?_
          · rw [← sum_antidiagonal_triple i fun c r v => observableMul
              (observableCross K (G c) (A r)) (B v)]
            simp only [seriesObservableMul, observableMul_sum_left]
          · rw [sum_antidiagonal_antidiagonal i fun c u v => observableMul (A u)
              (observableCross K (G c) (B v))]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [observableMul_sum_right (e := q + e) _ (hA c.1) fun r _ => by
              simpa using (hG r.1).observableCross_self hK hKe (hB r.2)]
  -- the contractions
  have hC : shiftSeq (observableContract K) (seriesObservableMul A B) i =
      (-1 : ℝ) ^ (e * q) • seriesObservableMul (shiftSeq (observableContract K) A) B i +
        seriesObservableMul A (shiftSeq (observableContract K) B) i +
          shiftSeq id (fun k => ∑ r ∈ antidiagonal k, observableCross K (A r.1) (B r.2)) i := by
    have h0 : ∀ Y : Jet E, observableMul 0 Y = 0 := fun Y => by
      simpa using observableMul_sum_left (∅ : Finset ℕ) (fun _ => (0 : Jet E)) Y
    have h0' : ∀ j, observableMul (A j) 0 = 0 := fun j => by
      simpa using observableMul_sum_right (∅ : Finset ℕ) (hA j) (Y := fun _ => (0 : Jet E))
        (e := q) (by simp)
    rcases i with _ | k
    · simp [shiftSeq, seriesObservableMul, h0, h0']
    · have e₁ : seriesObservableMul (shiftSeq (observableContract K) A) B (k + 1) =
          ∑ r ∈ antidiagonal k, observableMul (observableContract K (A r.1)) (B r.2) := by
        rw [seriesObservableMul, Finset.Nat.sum_antidiagonal_succ]
        simp [shiftSeq, h0]
      have e₂ : seriesObservableMul A (shiftSeq (observableContract K) B) (k + 1) =
          ∑ r ∈ antidiagonal k, observableMul (A r.1) (observableContract K (B r.2)) := by
        rw [seriesObservableMul, Finset.Nat.sum_antidiagonal_succ']
        simp [shiftSeq, h0']
      rw [e₁, e₂]
      simp only [shiftSeq, id, seriesObservableMul, observableContract_finsetSum,
        Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ =>
        observableContract_observableMul hK hKe (hA r.1) (hB r.2)
  have hS : ∀ j, IsClassicalObservable Set.univ (q + e) (shiftSeq (observableContract K) B j) :=
    fun j => by
      rcases j with _ | j
      · exact isClassicalObservable_of_coeff fun m => Submodule.zero_mem _
      · exact (hB j).observableContract hK hKe
  have hsplit : ∀ O : Series E, flowOperator K G O = shiftSeq (observableContract K) O +
      fun j => ∑ r ∈ antidiagonal j, observableCross K (G r.1) (O r.2) := fun O =>
    funext fun j => flowOperator_eq_jets K G O j
  rw [flowOperator_eq_jets, hsplit A, hsplit B, seriesObservableMul_add_left,
    seriesObservableMul_add_right hA hS fun j => isClassicalObservable_of_coeff fun m => by
      rw [Finset.sum_apply]
      exact Submodule.sum_mem _ fun r _ => by
        simpa using ((hG r.1).observableCross_self hK hKe (hB r.2)).coeff m,
    Pi.add_apply, Pi.add_apply, hT, hC, smul_add]
  abel

end BVTheory
