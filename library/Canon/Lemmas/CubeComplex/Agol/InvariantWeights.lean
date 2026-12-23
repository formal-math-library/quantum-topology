/-
Natural weights that are invariant under a group and additive like a measure.
-/
import Canon.Lemmas.CubeComplex.Agol.IntegralWeights
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Invariant natural weights

Let a group act with finitely many orbits on an index type of measurable sets whose measures
are constant on orbits. Then the indices carry natural weights, constant on orbits, positive
exactly on the sets of positive measure, and obeying every equality between two finite disjoint
unions of the sets. These are the numbers of copies of the pieces in Agol's gluing.
-/

open MeasureTheory

namespace CubeComplex.Agol

variable {G Ω A : Type*} [Group G] [MulAction G A] [MeasurableSpace Ω]

/-- Invariant natural weights with the additivity and the support of a finite measure, divisible
by a given natural number. -/
theorem exists_invariant_nat_weights [Finite (MulAction.orbitRel.Quotient G A)] (μ : Measure Ω)
    [IsFiniteMeasure μ] (S : A → Set Ω) (hS : ∀ a, MeasurableSet (S a))
    (hinv : ∀ (g : G) (a : A), μ (S (g • a)) = μ (S a)) {m : ℕ} (hm : 0 < m) :
    ∃ N : A → ℕ, (∀ (g : G) (a : A), N (g • a) = N a) ∧ (∀ a, m ∣ N a) ∧
      (∀ a, 0 < N a ↔ 0 < μ (S a)) ∧
      ∀ s t : Finset A, (s : Set A).PairwiseDisjoint S → (t : Set A).PairwiseDisjoint S →
        ⋃ a ∈ s, S a = ⋃ a ∈ t, S a → ∑ a ∈ s, N a = ∑ a ∈ t, N a := by
  classical
  let I := MulAction.orbitRel.Quotient G A
  let _ : Fintype I := Fintype.ofFinite I
  let q : A → I := Quotient.mk''
  let w : I → ℝ := Quotient.lift (fun a => μ.real (S a)) fun a b hab => by
    obtain ⟨g, rfl⟩ : ∃ g : G, g • b = a := hab
    exact congrArg ENNReal.toReal (hinv g b)
  let J := {p : Finset A × Finset A // (p.1 : Set A).PairwiseDisjoint S ∧
    (p.2 : Set A).PairwiseDisjoint S ∧ ⋃ a ∈ p.1, S a = ⋃ a ∈ p.2, S a}
  let M : J → I → ℤ := fun j i =>
    ((j.1.1.filter fun a => q a = i).card : ℤ) - (j.1.2.filter fun a => q a = i).card
  have hcount : ∀ {R : Type} [CommRing R] (f : I → R) (s : Finset A),
      ∑ i, ((s.filter fun a => q a = i).card : R) * f i = ∑ a ∈ s, f (q a) := by
    intro R _ f s
    rw [← Finset.sum_fiberwise s q fun a => f (q a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun a (ha : a ∈ s.filter fun a => q a = i) =>
      congrArg f (Finset.mem_filter.1 ha).2]
    simp
  have hw : ∀ i, 0 ≤ w i := fun i => Quotient.inductionOn' i fun a => measureReal_nonneg
  have hM : ∀ j, ∑ i, (M j i : ℝ) * w i = 0 := fun j => by
    obtain ⟨⟨s, t⟩, hs, ht, hst⟩ := j
    simp only [M, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, hcount]
    change ∑ a ∈ s, μ.real (S a) - ∑ a ∈ t, μ.real (S a) = 0
    rw [← measureReal_biUnion_finset hs (fun a _ => hS a),
      ← measureReal_biUnion_finset ht (fun a _ => hS a), hst, sub_self]
  obtain ⟨N, hN, hpos⟩ := exists_nat_solution_same_support M w hw hM
  refine ⟨fun a => m * N (q a), fun g a => ?_, fun a => dvd_mul_right m _, fun a => ?_,
    fun s t hs ht hst => ?_⟩
  · simp only [q, show (Quotient.mk'' (g • a) : I) = Quotient.mk'' a from
      Quotient.sound' ⟨g, rfl⟩]
  · refine (Nat.mul_pos_iff_of_pos_left hm).trans ((hpos _).trans ?_)
    change 0 < μ.real (S a) ↔ _
    simp [Measure.real, ENNReal.toReal_pos_iff, measure_lt_top]
  · have h := hN ⟨(s, t), hs, ht, hst⟩
    simp only [M, sub_mul, Finset.sum_sub_distrib, hcount, sub_eq_zero] at h
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact congrArg (m * ·) (by exact_mod_cast h)

end CubeComplex.Agol
