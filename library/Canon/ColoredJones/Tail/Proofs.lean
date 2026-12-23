/-
The tail of the coloured Jones polynomials of an `A`-adequate link: proof.
-/
import Canon.ColoredJones.Tail.Proofs.Armond
import Canon.ColoredJones.Tail.Statements
import Canon.Lemmas.ColoredJones.Tail.BracketTail
import Canon.Lemmas.ColoredJones.Tail.LeadingCoefficient
import Canon.Lemmas.ColoredJones.Tail.VertexSharp

/-!
# The tail of an `A`-adequate link

The decorated bracket of a code is the coloured vertex sum of any of its turnings.  For an
`A`-adequate code the vertex sum is a unit times a series in `q` that starts with `1`, and its
first `N + 1` coefficients do not depend on the colour.

## Main results

* `ColoredJones.exists_tail_of_isAAdequate_proved`
-/

open scoped Manifold
open Filter

namespace ColoredJones

/-- Proof of `ColoredJones.exists_tail_of_isAAdequate`.

Route: that the bracket of the decorated parallel depends only on the link up to a sign and a power
of `A` is `LinkPoly.topNormalised_decoratedBracket_eq`. Departures from the published proof: its
Theorem 5, after Armond and Dasbach, with Lemmas 3, 4 and 6 to 8, and its Lemma 10 are not used.
Instead of expanding twist regions by the fusion formula into a trivalent graph, bounding degrees of
idempotents and pulling strands out of them, the decorated bracket is written as a state sum over
the vertices of the diagram, `Diagram.PD.multiBracketAt_chebyshevS_eq_vertexSum`, by splitting bands
of parallel strands, `Diagram.PD.exists_splitsInto_replicate`; in it the ground state alone has the
extreme degree, `Diagram.PD.eight_mul_abs_le_vertexDrop`, and adding a ground layer to a state keeps
its degree or leaves it beyond the first `N + 1` coefficients,
`Diagram.PD.vertexDrop_succ_eq_or_le`, which gives the sharp bound,
`Diagram.PD.exists_tail_vertexTail`; that the leading coefficient is positive for every link,
`LinkPoly.coeff_zero_topNormalised_decoratedBracket_pos`, comes from the value at `A = -1`. -/
theorem exists_tail_of_isAAdequate_proved {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    (∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
      D.IsDiagramOf o L → D'.IsDiagramOf o' L → ∀ N : ℕ, 1 ≤ N →
        LinkPoly.topNormalised (LinkPoly.decoratedBracket D N) =
          LinkPoly.topNormalised (LinkPoly.decoratedBracket D' N)) ∧
      (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ N : ℕ, 1 ≤ N →
        0 < PowerSeries.coeff 0 (LinkPoly.topNormalised (LinkPoly.decoratedBracket D N))) ∧
      (L.IsAAdequate → ∃ t : PowerSeries ℤ, ∀ (D : Diagram.PD) (o : D.Orientation),
        D.IsDiagramOf o L →
          (∀ N : ℕ, 1 ≤ N → ∀ j < 4 * (N + 1),
            PowerSeries.coeff j (LinkPoly.topNormalised (LinkPoly.decoratedBracket D N)) =
              PowerSeries.coeff j t) ∧
          ∀ n : ℕ, ∀ᶠ N in atTop, ∀ j < n,
            PowerSeries.coeff j (LinkPoly.topNormalised (LinkPoly.decoratedBracket D N)) =
              PowerSeries.coeff j t) := by
  refine ⟨fun D D' o o' h h' N _ => LinkPoly.topNormalised_decoratedBracket_eq h h' N,
    fun D o _ N _ => LinkPoly.coeff_zero_topNormalised_decoratedBracket_pos D N, ?_⟩
  rintro ⟨P, o, hP, hA⟩
  obtain ⟨τ, hτ⟩ := P.exists_isTurning
  obtain ⟨t, ht⟩ := Diagram.PD.exists_tail_vertexTail
    (Diagram.PD.IsStateTurning.of_isTurning P hτ) hA
  have hsharp : ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ N, ∀ j < 4 * (N + 1),
      PowerSeries.coeff j (LinkPoly.topNormalised (LinkPoly.decoratedBracket D N)) =
        PowerSeries.coeff j (PowerSeries.expand 4 (by norm_num) t) := fun D o hD N j hj => by
    rw [LinkPoly.topNormalised_decoratedBracket_eq hD hP,
      Diagram.PD.topNormalised_decoratedBracket hτ hA, PowerSeries.coeff_expand,
      PowerSeries.coeff_expand]
    split_ifs
    · exact ht N _ (by omega)
    · rfl
  refine ⟨_, fun D o hD => ⟨fun N _ => hsharp D o hD N, fun n => ?_⟩⟩
  filter_upwards [eventually_ge_atTop n] with N hN j hj
  exact hsharp D o hD N j (by omega)

end ColoredJones
