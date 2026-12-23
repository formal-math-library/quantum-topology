import Canon.Jacobi.WheelsOmega
import Canon.Jacobi.Wheeling.Sanity
import Canon.Lemmas.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tests for the wheels element as the exponential of the series of the even wheels

* The element is the wheels element `Jacobi.wheelsElement`, whose series under the exponential
  runs over all degrees: the modified Bernoulli numbers of index zero and of odd index vanish.
* Its logarithm is the series `∑ b_{2n} ω_{2n}`: the term of degree `d` of the logarithm is
  `b_d ω_d` for even `d ≥ 2` and zero otherwise.
* Its terms of degree `0`, `1`, `2` are `1`, `0`, `ω₂ / 48`; the term of degree `4` is
  `ω₂² / 4608 - ω₄ / 5760`, the first in which the exponential shows, and the term of degree `6`
  is `ω₆ / 362880 - ω₂ ω₄ / 276480 + ω₂³ / 663552`; there are no terms of odd degree, and the
  term of degree `d` is made of diagrams with `d` legs and `d` trivalent vertices.
* It is not the unit, and it is not its own logarithm: the term of degree `2` is not zero and the
  term of degree `0` is `1`.
* The wheeling map is the diagrammatic differential operator of this element: on a diagram it
  is the sum of the operators of the terms of degree at most the number of legs.
-/

namespace Jacobi

namespace WheelsOmegaSanity

open WheelingSanity

section

variable (k : Type*) [Field k] [CharZero k]

/-- Link. The element is the wheels element of `Jacobi.wheelsElement`: the terms `b_d ω_d` of
the series of all wheels vanish for `d = 0` and for odd `d`. -/
theorem wheelsOmega_eq_wheelsElement : wheelsOmega k = wheelsElement k := by
  unfold wheelsOmega wheelsElement
  congr 1
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  simp only [PowerSeries.coeff_mk]
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h | h
    · rw [modifiedBernoulli_of_odd (Nat.not_even_iff_odd.mp h), map_zero, zero_smul]
    · rw [Nat.eq_zero_of_not_pos h, modifiedBernoulli_zero, map_zero, zero_smul]

/-- Value. The term of degree `d` of the logarithm of the wheels element is `b_d ω_d` for even
`d ≥ 2` and zero otherwise: the logarithm is the series `∑_{n ≥ 1} b_{2n} ω_{2n}`. -/
theorem component_log_wheelsOmega (d : ℕ) :
    GradedCompletion.component _ d (GradedCompletion.log (wheelsOmega k)) =
      if Even d ∧ 0 < d then algebraMap ℚ k (modifiedBernoulli d) • wheel k d else 0 := by
  rw [wheelsOmega, GradedCompletion.log_exp (by
    rw [GradedCompletion.component_apply, PowerSeries.coeff_mk, if_neg (by simp)]),
    GradedCompletion.component_apply, PowerSeries.coeff_mk]

/-- Value. The wheels element starts with the empty diagram. -/
theorem component_zero_wheelsOmega :
    GradedCompletion.component _ 0 (wheelsOmega k) = 1 := by
  rw [wheelsOmega_eq_wheelsElement, component_zero_wheelsElement]

/-- Value. The wheels element has no term of degree `1`. -/
theorem component_one_wheelsOmega :
    GradedCompletion.component _ 1 (wheelsOmega k) = 0 := by
  rw [wheelsOmega_eq_wheelsElement, component_one_wheelsElement]

/-- Value. The term of degree `2` of the wheels element is `b₂ ω₂ = ω₂ / 48`. -/
theorem component_two_wheelsOmega :
    GradedCompletion.component _ 2 (wheelsOmega k) = (1 / 48 : k) • wheel k 2 := by
  rw [wheelsOmega_eq_wheelsElement, component_two_wheelsElement]

/-- Counterexample. The wheels element is not the unit: its term of degree `2` is not zero. -/
theorem component_two_wheelsOmega_ne_zero :
    GradedCompletion.component _ 2 (wheelsOmega k) ≠ 0 := by
  rw [wheelsOmega_eq_wheelsElement]
  exact component_two_wheelsElement_ne_zero k

/-- Counterexample. The wheels element is not the unit. -/
theorem wheelsOmega_ne_one : wheelsOmega k ≠ 1 := by
  intro h
  apply component_two_wheelsOmega_ne_zero k
  rw [h, GradedCompletion.component_one, if_neg (by norm_num)]

/-- Value. The term of degree `4` of the wheels element is
`b₂² ω₂² / 2 + b₄ ω₄ = ω₂² / 4608 - ω₄ / 5760`: the first term in which the exponential
shows. -/
theorem component_four_wheelsOmega :
    GradedCompletion.component _ 4 (wheelsOmega k) =
      (1 / 4608 : k) • (wheel k 2 * wheel k 2) - (1 / 5760 : k) • wheel k 4 := by
  rw [wheelsOmega_eq_wheelsElement, component_four_wheelsElement]

/-- Value. The term of degree `6` of the wheels element is
`b₆ ω₆ + b₂ b₄ ω₂ ω₄ + b₂³ ω₂³ / 6 = ω₆ / 362880 - ω₂ ω₄ / 276480 + ω₂³ / 663552`. -/
theorem component_six_wheelsOmega :
    GradedCompletion.component _ 6 (wheelsOmega k) =
      (1 / 362880 : k) • wheel k 6 - (1 / 276480 : k) • (wheel k 2 * wheel k 4) +
        (1 / 663552 : k) • (wheel k 2 * wheel k 2 * wheel k 2) := by
  rw [wheelsOmega_eq_wheelsElement, component_six_wheelsElement]

/-- Property. The wheels element has no terms of odd degree. -/
theorem component_wheelsOmega_of_odd {d : ℕ} (hd : Odd d) :
    GradedCompletion.component _ d (wheelsOmega k) = 0 := by
  rw [wheelsOmega_eq_wheelsElement, component_wheelsElement_of_odd k hd]

/-- Property. The term of degree `d` of the wheels element is a combination of diagrams with
`d` legs and `d` trivalent vertices. -/
theorem component_wheelsOmega_mem_balancedPart (d : ℕ) :
    GradedCompletion.component _ d (wheelsOmega k) ∈
      Submodule.span k {x | ∃ C : TangleDiagram Unit,
        Fintype.card C.V = d ∧ Fintype.card C.L = d ∧ x = TangleSpace.of k _ C} := by
  rw [wheelsOmega_eq_wheelsElement]
  exact component_wheelsElement_mem_balancedPart k d

/-- Property. The wheeling map is the diagrammatic differential operator of the wheels element:
on the class of a diagram it is the sum of the operators of the terms of the wheels element of
degree at most `N`, for any `N` that is at least the number of legs at the site. -/
theorem wheelingMap_of_eq_sum {S : Type} {κ : S → SiteKind} (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (D : TangleDiagram S) {N : ℕ}
    (hN : D.numLegs s ≤ N) :
    wheelingMap k s hs (TangleSpace.of k κ D) =
      ∑ d ∈ Finset.range (N + 1),
        diffOp k s hs (GradedCompletion.component _ d (wheelsOmega k)) (TangleSpace.of k κ D) := by
  rw [wheelsOmega_eq_wheelsElement]
  exact wheelingMap_of k s hs D hN

end

end WheelsOmegaSanity

end Jacobi
