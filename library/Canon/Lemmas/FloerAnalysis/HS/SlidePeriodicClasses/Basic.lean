/-
A vector that is up to sign at each place a unit vector is one up to sign.
-/
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# A vector that is up to sign at each place a unit vector is one up to sign

## Main results

* `FloerAnalysis.HS.forall_of_single`: a property of vectors of integers that holds for combinations
  and for the multiples of the unit vectors holds for all.
* `FloerAnalysis.HS.SlideModel.eq_single_of_or`: a vector that is up to sign at each place a unit
  vector is one up to sign.
-/

noncomputable section

open Set HeegaardFloer Function
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

/-- A property of vectors of integers that holds for combinations and for the multiples of the
unit vectors holds for all. -/
theorem forall_of_single {d : ℕ} {P : (Fin d → ℤ) → Prop} (h0 : P 0)
    (hadd : ∀ {n n'}, P n → P n' → ∀ u v : ℤ, P (u • n + v • n'))
    (hsingle : ∀ i c, P (Pi.single i c)) (n : Fin d → ℤ) : P n := by
  classical
  suffices ∀ s : Finset (Fin d), P (∑ i ∈ s, Pi.single i (n i)) by
    simpa [Finset.univ_sum_single] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simpa using hadd (hsingle a (n a)) ih 1 1

namespace SlideModel

variable {M : MultiDiagram 4}

/-- A vector that is up to sign at each place a unit vector is one up to sign. -/
theorem eq_single_of_or {n : Fin M.d → ℤ} {i : Fin M.d} {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hn : ∀ k, n k = (Pi.single i c : Fin M.d → ℤ) k ∨ n k = -(Pi.single i c : Fin M.d → ℤ) k) :
    ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ n = Pi.single i a := by
  refine ⟨n i, ?_, funext fun k => ?_⟩
  · have := hn i
    rw [Pi.single_eq_same] at this
    omega
  · by_cases hk : k = i
    · subst hk; simp
    · have := hn k
      simp only [Pi.single_eq_of_ne hk, neg_zero, or_self] at this
      rw [Pi.single_eq_of_ne hk, this]

end SlideModel

end FloerAnalysis.HS
