/-
The wheels element of open Jacobi diagrams, degree by degree, from the Bernoulli numbers.
-/
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.RingTheory.GradedCompletionEuler

/-!
# The wheels element from the Bernoulli numbers

The wheels element `Ω = exp (∑ b_{2n} w_{2n})` has `1` as its term of degree `0`, and its term of
degree `d > 0` follows from the earlier ones: `2 d Ω_d` is the sum of
`(B_{2n} / (2n)!) w_{2n} Ω_{d - 2n}` over `1 ≤ n ≤ d / 2`, with the usual Bernoulli numbers
`B_{2n}`. Only the wheels with an even number of spokes occur, and no other series of open
diagrams satisfies these equations.

## Main results

* `Checks.WheelsElement.two_mul_smul_component`: the recursion.
* `Checks.WheelsElement.eq_wheelsElement_iff`: the recursion and the first term determine `Ω`.
-/

open GradedCompletion Jacobi

noncomputable section

namespace Checks.WheelsElement

/-- The graded pieces of the algebra of open Jacobi diagrams. -/
abbrev pieces (k : Type*) [CommRing k] [Invertible (2 : k)] : ℕ → Submodule k (OpenSpace k) :=
  TangleSpace.degreePart k fun _ : Unit => SiteKind.asterisk

variable (k : Type*) [Field k] [CharZero k]

/-- The first term of the wheels element is the empty diagram. -/
theorem component_zero : component (pieces k) 0 (wheelsElement k) = 1 := by
  obtain ⟨P, hΩ, hP0, -, -⟩ := exists_wheelsElement_eq_exp k
  rw [hΩ, component_exp]
  simp

/-- The recursion for the terms of the wheels element:
`2 d Ω_d = ∑ (B_{2n} / (2n)!) w_{2n} Ω_{d - 2n}`, summed over `1 ≤ n ≤ d / 2`. -/
theorem two_mul_smul_component (d : ℕ) :
    (2 * d : k) • component (pieces k) d (wheelsElement k) =
      ∑ n ∈ Finset.Icc 1 (d / 2), (algebraMap ℚ k (bernoulli (2 * n) / (2 * n).factorial)) •
        (wheel k (2 * n) * component (pieces k) (d - 2 * n) (wheelsElement k)) := by
  obtain ⟨P, hΩ, hP0, -, hP⟩ := exists_wheelsElement_eq_exp k
  have h := euler_exp hP0 d
  rw [← hΩ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (i : k) • (component _ i P * component _ j (wheelsElement k)))] at h
  rw [mul_smul, h, Finset.smul_sum]
  symm
  refine Finset.sum_of_injOn (fun n => 2 * n) (fun a _ b _ hab => by simpa using hab)
    (fun n hn => ?_) (fun m hm hm' => ?_) fun n hn => ?_
  · simp only [Finset.coe_Icc, Set.mem_Icc, Finset.coe_range, Set.mem_Iio] at hn ⊢
    omega
  · have hm0 : m = 0 ∨ Odd m := by
      by_contra hne
      rw [not_or, Nat.not_odd_iff_even] at hne
      obtain ⟨n, rfl⟩ := hne.2
      refine hm' ⟨n, ?_, by ring⟩
      simp only [Finset.mem_range] at hm
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    rcases hm0 with rfl | hodd
    · simp
    · rw [hP, modifiedBernoulli_of_odd hodd, map_zero, zero_smul, zero_mul, smul_zero, smul_zero]
  · rw [Finset.mem_Icc] at hn
    rw [hP, smul_mul_assoc, smul_smul, smul_smul, modifiedBernoulli_two_mul hn.1]
    congr 1
    have h1 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
    rw [← map_natCast (algebraMap ℚ k), ← map_ofNat (algebraMap ℚ k) 2, ← map_mul, ← map_mul]
    congr 1
    push_cast
    field_simp
    ring

/-- A series of open diagrams is the wheels element exactly when it starts with the empty diagram
and satisfies the recursion. -/
theorem eq_wheelsElement_iff (Ψ : GradedCompletion (pieces k)) :
    Ψ = wheelsElement k ↔ component (pieces k) 0 Ψ = 1 ∧ ∀ d : ℕ,
      (2 * d : k) • component (pieces k) d Ψ =
        ∑ n ∈ Finset.Icc 1 (d / 2), (algebraMap ℚ k (bernoulli (2 * n) / (2 * n).factorial)) •
          (wheel k (2 * n) * component (pieces k) (d - 2 * n) Ψ) := by
  constructor
  · rintro rfl
    exact ⟨component_zero k, two_mul_smul_component k⟩
  · rintro ⟨h0, h⟩
    refine GradedCompletion.ext fun d => ?_
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [h0, component_zero]
      · have h2 : (2 * d : k) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
        refine smul_right_injective _ h2 ?_
        change (2 * d : k) • _ = (2 * d : k) • _
        rw [h, two_mul_smul_component]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        rw [ih (d - 2 * n) (by omega)]

end Checks.WheelsElement
