/-
The bound on the colours of a slice pretzel knot.
-/
import Canon.Bridge.Proofs.Knot.PretzelCoverFilling
import Canon.Bridge.Proofs.Knot.PretzelUnitCharacters
import Canon.Bridge.Proofs.Knot.PretzelZeroCharacters
import Canon.Lemmas.Knot.SliceRibbon.PretzelCoverColours

/-!
# The colours of a slice pretzel knot are bounded

For slice `P(a, b, -c)` with `c (a + b) = a b + m²` the double branched cover of the mirror image
is the glued space.  A character of prime power order killing the subgroup of a slice disc has
bounded fillings, so its caps obey the bound of its kind; these bounds bound the colours.

## Main results

* `Knot.IsPretzel.hasBoundedColours`.
-/

open Metric Function AlgebraicTopology CassonGordon
open scoped Manifold

noncomputable section

namespace Knot

open PretzelCover

/-- The order of a cyclic quotient of a group of odd order is odd. -/
theorem PretzelCover.odd_of_surjective {H : Type*} [AddGroup H] [Finite H] (hH : Odd (Nat.card H))
    {n : ℕ} (ψ : H →+ ZMod n) (hψ : Surjective ψ) : Odd n :=
  hH.of_dvd_nat (Nat.card_zmod n ▸ AddSubgroup.card_dvd_of_surjective ψ hψ)

/-- **The colours are bounded.**  See the module docstring. -/
theorem IsPretzel.hasBoundedColours {a b c m : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hao : Odd a) (hbo : Odd b) (hco : Odd c) (hm : c * (a + b) = a * b + m ^ 2)
    (h : IsPretzel [a, b, -c] K) (hK : IsSlice K) :
    PretzelColour.HasBoundedColours a b c m := by
  have hmo : Odd m := by
    by_contra hne
    have h2 : Even (a * b) := by
      have e : a * b = c * (a + b) - m ^ 2 := by linear_combination -hm
      rw [e]
      exact ((hao.add_odd hbo).mul_left c).sub
        ((Int.not_odd_iff_even.1 hne).pow_of_ne_zero two_ne_zero)
    exact Int.not_even_iff_odd.2 (hao.mul hbo) h2
  have hm0 : m ≠ 0 := fun e => by simp [e] at hmo
  obtain ⟨σ, hσ, hσ1, L, hL, hfill⟩ := h.exists_coverFillings hao hbo hco
    (fun e => hm0 (pow_eq_zero_iff two_ne_zero |>.1 (show m ^ 2 = 0 by linear_combination e - hm)))
    hK
  have := pathConnectedSpace_space hσ hσ1 (p := ![b, a, -c])
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (space σ ![b, a, -c]))
  have hD : ![b, a, -c] 0 * ![b, a, -c] 1 + ![b, a, -c] 1 * ![b, a, -c] 2 +
      ![b, a, -c] 2 * ![b, a, -c] 0 = -m ^ 2 := by
    show b * a + a * -c + -c * b = -m ^ 2
    linear_combination -hm
  obtain ⟨hfin, hcard, -⟩ := exists_homology_generators hσ hσ1 x₀ (p := ![b, a, -c])
    (hD ▸ neg_ne_zero.2 (pow_ne_zero 2 hm0))
  rw [hD, Int.natAbs_neg, Int.natAbs_pow] at hcard
  have hodd : Odd (Nat.card (firstHomology σ ![b, a, -c])) :=
    hcard ▸ (Int.natAbs_odd.2 hmo).pow
  refine PretzelColour.hasBoundedColours_of_cover hσ hσ1 ha hb hc hm hmo x₀ L hL ?_ ?_
  · intro d ψ hd hψ hkill e k₁ k₂ k₃ n₁ n₂ n₃ hf he hk h₁ h₂ h₃ s₁ s₂ s₃ e₁ e₂ e₃
    obtain ⟨P, k, hP, hk0, rfl⟩ := (isPrimePow_nat_iff d).1 hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    obtain ⟨β, hne, ι, -, hι, hF⟩ := hfill P k hP ψ hψ hkill
    exact abs_unitCapTerms_le hσ hσ1 hm hm0 hP
      ((Nat.odd_pow_iff k.succ_ne_zero).1 (odd_of_surjective hodd ψ hψ)) hι hF x₀ hf he hk h₁ h₂ h₃
      s₁ s₂ s₃ e₁ e₂ e₃
  · intro d ψ hd hψ hkill A B η hf hc₀ hc₁ hc₂ hη
    obtain ⟨P, rfl⟩ : ∃ P : ℕ, d = P ^ (0 + 1) := ⟨d, (pow_one d).symm⟩
    have hP : P.Prime := by simpa using hd
    obtain ⟨β, hne, ι, -, hι, hF⟩ := hfill P 0 hP ψ hψ hkill
    simp only [zero_add, pow_one] at hη ⊢
    exact abs_zeroCapTerms_le hσ hσ1 ha hb hc hm hm0 hP
      ((Nat.odd_pow_iff (Nat.succ_ne_zero 0)).1 (odd_of_surjective hodd ψ hψ)) hι hF x₀ hf hc₀
      hc₁ hc₂ hη

end Knot
