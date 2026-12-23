/-
The Morton–Franks–Williams inequality: proofs.
-/
import Canon.Homfly.MortonFranksWilliams.Statements
import Canon.Lemmas.Homfly.VDegree.Degrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proofs for the Morton–Franks–Williams inequality

The polynomial of a closed braid is read off from the Ocneanu trace of its image in the Hecke
algebra, as a polynomial of degree below the number of strands in the trace parameter.
-/

open scoped Manifold

namespace Homfly

/-- The polynomial of a link is non-zero and the lowest `v`-degree of a closed braid is at least
`w - n + 1`.

Route: the value on a closed braid is its normalised Ocneanu trace
(`LinkPoly.IsHomflyPT.apply_closureDiagram_pow`), a polynomial of degree below `n` in the trace
parameter (`HeckeAlgebraB.Induced.exists_tracePolynomial`), which gives
`Homfly.exists_swapVar_polynomial_eq`.  Departure: the trace replaces the induction on diagrams;
non-vanishing is the specialisation at `v = 2`, `z = 1 / 2 - 2` (`Homfly.polynomial_ne_zero`). -/
theorem mfw_lowestVDegree_proved :
    (∀ (k : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
        polynomial L ≠ 0) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (β : Braid.BraidGroup n) (k : ℕ)
        (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ)
        (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
        Braid.IsClosure β L₀ → L₀.toSphere.Equivalent L →
          ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) - (n : ℤ) + 1 : ℤ) :
              WithTop ℤ) ≤ lowestVDegree (polynomial L) :=
  ⟨fun _ L => polynomial_ne_zero L, fun _ _ _ _ _ _ h hL => le_lowestVDegree h hL⟩

/-- The polynomial of a link is non-zero and the highest `v`-degree of a closed braid is at most
`w + n - 1`.

Route: the source quotes the estimate from Morton and from Franks and Williams. The value on a
closed braid is its normalised Ocneanu trace (`LinkPoly.IsHomflyPT.apply_closureDiagram_pow`), a
polynomial of degree below `n` in the trace parameter
(`HeckeAlgebraB.Induced.exists_tracePolynomial`), which gives `Homfly.exists_swapVar_polynomial_eq`;
the expansion by powers of `v` has degree at most `2 (n - 1)` (`Homfly.natDegree_vExpansion_le`).
Departure: the trace replaces the induction on diagrams; non-vanishing is the specialisation at
`v = 2`, `z = 1 / 2 - 2` (`Homfly.polynomial_ne_zero`). -/
theorem mfw_highestVDegree_proved :
    (∀ (k : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
        polynomial L ≠ 0) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (β : Braid.BraidGroup n) (k : ℕ)
        (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ)
        (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
        Braid.IsClosure β L₀ → L₀.toSphere.Equivalent L →
          highestVDegree (polynomial L) ≤
            ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) + (n : ℤ) - 1 : ℤ) :
              WithBot ℤ) :=
  ⟨fun _ L => polynomial_ne_zero L, fun _ _ _ _ _ _ h hL => highestVDegree_le h hL⟩

/-- The Morton–Franks–Williams inequality for the braid index.

Route: Alexander's theorem gives a braid on `braidIndex L₀` strands
(`Homfly.exists_isClosure_braidIndex`), to which the estimates of the lowest and the highest power
apply (`Homfly.le_lowestVDegree` and `Homfly.highestVDegree_le`, together
`Homfly.sub_le_two_mul_of_isClosure`).  Departure: these come from the Ocneanu trace
(`Homfly.exists_swapVar_polynomial_eq`), and the state sums over ascending and descending resolution
trees, from which the source reads them off, are not used. -/
theorem mfw_braidIndex_proved (k : ℕ)
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ)
    (hL : L₀.toSphere.Equivalent L) :
    polynomial L ≠ 0 ∧
      ∀ e E : ℤ, lowestVDegree (polynomial L) = e → highestVDegree (polynomial L) = E →
        ((E - e : ℤ) : ℚ) / 2 + 1 ≤ (Knot.braidIndex L₀ : ℚ) ∧
          E - e ≤ 2 * ((Knot.braidIndex L₀ : ℤ) - 1) := by
  refine ⟨polynomial_ne_zero L, fun e E he hE => ?_⟩
  obtain ⟨β, hβ⟩ := exists_isClosure_braidIndex L₀
  have h := sub_le_two_mul_of_isClosure hβ hL he hE
  refine ⟨?_, h⟩
  have hq : ((E - e : ℤ) : ℚ) ≤ 2 * ((Knot.braidIndex L₀ : ℚ) - 1) := by exact_mod_cast h
  linarith

/-- Sharpness for positive braids with a full twist.

Route: centrality is `Braid.torusBraid_mul_mem_center`.  The two extreme coefficients are the
traces with parameters `z` and `0`: positivity of positive words in the coset basis
(`HeckeAlgebraB.Induced.trGen_pos`) and the reduction of `Δ² γ` by squares
(`HeckeAlgebraB.Induced.one_le_trGen_zero_halfTwist_sq_mul`) show that neither vanishes, so both
degrees are the extreme ones (`Homfly.lowest_and_highest_of_fullTwist`).  The braid index is `n` by
the inequality of Morton, Franks and Williams (`Homfly.sub_le_two_mul_of_isClosure`) for a braid on
the least number of strands, which exists by Alexander's theorem
(`Homfly.exists_isClosure_braidIndex`).
Departure: these traces replace the induction of Franks and Williams on positive words. -/
theorem mfw_sharp_fullTwist_proved :
    (∀ (n : ℕ) (α : Braid.BraidGroup n),
        Braid.torusBraid n (n : ℤ) * α = α * Braid.torusBraid n (n : ℤ)) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (γ : Braid.BraidGroup n), γ ∈ Braid.positiveSubmonoid n →
        ∀ (k : ℕ) (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ)
          (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
          Braid.IsClosure (Braid.torusBraid n (n : ℤ) * γ) L₀ → L₀.toSphere.Equivalent L →
            polynomial L ≠ 0 ∧
              ∃ e E : ℤ, lowestVDegree (polynomial L) = e ∧ highestVDegree (polynomial L) = E ∧
                E - e = 2 * ((n : ℤ) - 1) ∧ Knot.braidIndex L₀ = n ∧
                ((E - e : ℤ) : ℚ) / 2 + 1 = (Knot.braidIndex L₀ : ℚ) := by
  refine ⟨fun n α => ?_, fun n _ γ hγ k L₀ L hc hL => ⟨polynomial_ne_zero L, ?_⟩⟩
  · have h := Subgroup.mem_center_iff.1 (Braid.torusBraid_mul_mem_center n 1) α
    rw [mul_one] at h
    exact h.symm
  obtain ⟨he, hE⟩ := lowest_and_highest_of_fullTwist hγ hc hL
  have hspan : ∀ w : ℤ, (w + (n : ℤ) - 1) - (w - n + 1) = 2 * ((n : ℤ) - 1) := fun w => by ring
  have hb : Knot.braidIndex L₀ = n := by
    refine le_antisymm (Nat.sInf_le ⟨_, hc⟩) ?_
    obtain ⟨β, hβ⟩ := exists_isClosure_braidIndex L₀
    have h := sub_le_two_mul_of_isClosure hβ hL he hE
    rw [hspan] at h
    omega
  refine ⟨_, _, he, hE, hspan _, hb, ?_⟩
  rw [hspan, hb]
  push_cast
  ring

end Homfly
