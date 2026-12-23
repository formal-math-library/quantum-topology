/-
Two-bridge links as denominator closures of rational tangles.
-/
import Canon.Knot.TwoBridgeLink
import Canon.Lemmas.Diagram.RationalFraction
import Canon.Lemmas.Diagram.RationalShift
import Canon.Lemmas.FurtherTheory.ReflectedClosure

/-!
# Two-bridge links are the denominator closures of the rational tangles

Purcell's book calls a link a 2-bridge link if it is the denominator closure of a rational tangle.
The library's `Knot.IsTwoBridgeLink p q` draws `b(p, q)` as a numerator closure.  The links with
some parameters are exactly the 2-bridge links of the book, and the parameters can be read off the
tangle: a tangle of fraction `x / y` closes up to `b(y, -x)`.

## Main results

* `Checks.TwoBridgeClosure.exists_isTwoBridgeLink_iff`: the definition of the book.
* `Checks.TwoBridgeClosure.isTwoBridgeLink_iff_denominator`: the parameters of the closure.
-/

open scoped Manifold
open Metric Diagram Knot

namespace Checks.TwoBridgeClosure

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The link `b(p, q)` is the denominator closure of the rational tangles of fraction `-q / p`. -/
theorem isTwoBridgeLink_iff_denominator {p : ℕ} {q : ℤ} :
    IsTwoBridgeLink p q K ↔ IsCoprime (p : ℤ) q ∧ ∃ b : List ℤ, HasValue b (-q) p ∧
      ∃ o, (denominator (rationalTangle b)).IsDiagramOfSphere o K := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, o, hK⟩
    obtain ⟨o', -, L, hL, hP⟩ := FurtherTheory.exists_denominator_reverse
      (T' := rationalTangle (0 :: a.map Neg.neg)) (isReflection_rationalAux true a) hK
    obtain ⟨o₁, ho₁⟩ := PD.Orientation.exists_reverse o'
    refine ⟨0 :: a.map Neg.neg, ?_, o₁, L.reverse, ?_, hP.reverse ho₁⟩
    · obtain ⟨ε, -, hε⟩ := fraction_map_neg a
      unfold HasValue at ha ⊢
      simp only [fraction, hε, zero_mul, zero_add]
      linear_combination ε * ha
    · rw [Link.toSphere_reverse]
      simpa using hL.reverse
  · rintro ⟨b, hb, o, hK⟩
    obtain ⟨o', -, hJ⟩ :=
      FurtherTheory.exists_numerator_reverse (FurtherTheory.isReflection_map_neg b) o
    obtain ⟨L, hL, hP⟩ := hJ K hK
    obtain ⟨o₁, ho₁⟩ := PD.Orientation.exists_reverse o'
    refine ⟨(0 :: b).map Neg.neg, ?_, o₁, L.reverse, ?_, hP.reverse ho₁⟩
    · obtain ⟨ε, -, hε⟩ := fraction_map_neg (0 :: b)
      unfold HasValue at hb ⊢
      rw [hε]
      simp only [fraction, zero_mul, zero_add]
      linear_combination ε * hb
    · rw [Link.toSphere_reverse]
      simpa using hL.reverse

/-- **The 2-bridge links of the book.**  A link is `b(p, q)` for some `p` and `q` exactly if it
is the denominator closure of a rational tangle. -/
theorem exists_isTwoBridgeLink_iff :
    (∃ (p : ℕ) (q : ℤ), IsTwoBridgeLink p q K) ↔
      ∃ (b : List ℤ) (o : _), (denominator (rationalTangle b)).IsDiagramOfSphere o K := by
  refine ⟨fun ⟨p, q, h⟩ => ?_, fun ⟨b, h⟩ => ?_⟩
  · obtain ⟨-, b, -, hb⟩ := isTwoBridgeLink_iff_denominator.1 h
    exact ⟨b, hb⟩
  · obtain ⟨ε, hε, hy⟩ : ∃ ε : ℤ, IsUnit ε ∧ ((fraction b).2.natAbs : ℤ) = ε * (fraction b).2 := by
      rcases Int.natAbs_eq (fraction b).2 with h | h
      · exact ⟨1, isUnit_one, by omega⟩
      · exact ⟨-1, isUnit_one.neg, by omega⟩
    refine ⟨(fraction b).2.natAbs, -(ε * (fraction b).1), isTwoBridgeLink_iff_denominator.2
      ⟨?_, b, ?_, h⟩⟩
    · rw [hy]
      exact ((isCoprime_mul_unit_left hε _ _).2 (isCoprime_fraction b).symm).neg_right
    · rw [HasValue, hy]
      ring

end Checks.TwoBridgeClosure
