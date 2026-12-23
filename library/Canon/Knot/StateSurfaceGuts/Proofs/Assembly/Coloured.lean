/-
The penultimate coefficient of every coloured Jones polynomial of an adequate code.
-/
import Canon.Lemmas.ColoredJones.Tail.BracketTail
import Canon.Lemmas.ColoredJones.Tail.ReducedTail
import Canon.Lemmas.ColoredJones.Tail.VertexSharp
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.SkeinStructure.StateSurface.BracketTop

/-!
# The penultimate coefficient does not depend on the colour

The reduced coloured Jones polynomial of colour `N` of an `A`-adequate code is, up to its highest
monomial in `A`, the vertex series divided by that of a circle.  The coefficient of `q = A ^ (-4)`
in the decorated bracket divided by its top term is that of the tail, so it can be computed with
one strand, where it exceeds the value `1` of the circle by `± β'`.

## Main result

* `SkeinStructure.Guts.exists_isLowestNormalisation_abs_coeff`: `|β'_N| = |β'|`.
-/

namespace SkeinStructure.Guts

/-- **`|β'|` is the same for all colours `N ≥ 2`.** -/
theorem exists_isLowestNormalisation_abs_coeff {P : Diagram.PD} (o : P.Orientation)
    (hc : P.IsConnected) (hA : P.IsAAdequate) {k : ℤ}
    (hk : IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k) {N : ℕ} (hN : 2 ≤ N) :
    ∃ J : Polynomial ℤ, LinkPoly.IsLowestNormalisation (LinkPoly.coloredJonesRatio P o N) J ∧
      |J.coeff 1| = |(LinkPoly.jones P o).coeff (k + 2)| := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  obtain ⟨τ, hτ⟩ := P.exists_isTurning
  obtain ⟨t, ht⟩ := Diagram.PD.exists_tail_vertexTail
    (Diagram.PD.IsStateTurning.of_isTurning P hτ) hA
  obtain ⟨J, hJ0, hJ⟩ :=
    Diagram.PD.exists_geom_mul_eq_vertexTail o hτ hA hc.crossing_or_loop (m + 1)
  have htop := Diagram.PD.topNormalised_decoratedBracket hτ hA
  set G : Polynomial ℤ := (∑ i ∈ Finset.range (m + 2), Polynomial.X ^ i) * J with hG
  have hGv : (G : PowerSeries ℤ) = Diagram.PD.vertexTail τ (m + 1) := by
    rw [← hJ, hG, Polynomial.coe_mul, ← Polynomial.coeToPowerSeries.ringHom_apply
      (φ := ∑ i ∈ Finset.range (m + 2), Polynomial.X ^ i), map_sum]
    simp only [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hG0 : G.coeff 0 = 1 := by
    rw [hG, Polynomial.mul_coeff_zero, hJ0, mul_one, Polynomial.finsetSum_coeff,
      Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by simp]
    simp
  refine ⟨J, LinkPoly.isLowestNormalisation_coloredJonesRatio hJ0
    (LinkPoly.isLowestNormalisation_of_topNormalised
      (by rw [LinkPoly.topNormalised_coloredJones, htop, hGv]) hG0), ?_⟩
  have hone : LinkPoly.decoratedBracket P 1 = LinkPoly.kauffmanBracket P := by
    unfold LinkPoly.decoratedBracket
    rw [Nat.cast_one, Polynomial.Chebyshev.S_one]
    exact (LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_X _ P).trans
      (LinkPoly.kauffmanBracket_eq_of_iso P.cable_one_iso)
  have h1 : PowerSeries.coeff 1 (Diagram.PD.vertexTail τ 1) = J.coeff 1 + 1 := by
    rw [ht 1 1 le_rfl, ← ht (m + 1) 1 (by omega), ← hGv, Polynomial.coeff_coe, hG,
      Polynomial.mul_coeff_one]
    simp [Polynomial.finsetSum_coeff, hJ0]
  rw [← StateGraph.abs_coeff_topNormalised_kauffmanBracket o hc hA hk, ← hone, htop,
    PowerSeries.coeff_expand, if_pos (dvd_refl 4), show 4 / 4 = 1 from rfl, h1,
    add_sub_cancel_right]

end SkeinStructure.Guts
