import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EndSum

/-!
# Embedded curves exist for compatible pairs only

The embedded moduli space is defined in the source for a class and a sequence of sets of chords that
are compatible.  For all others there are no curves.
-/

open Set HeegaardFloer

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **Compatible pairs.**  If the embedded moduli space of a class and a sequence of sets of chords
has a point, then the two are compatible: the generator and the chords are strongly boundary
monotone, and on each sector at the puncture the multiplicity of the class is the number of chords
that pass it. -/
theorem isCompatible_of_nonempty_moduliSpace {J : H.StructureFamily} {x y : H.Generator}
    {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : (H.moduliSpace J x y n ρs).Nonempty) :
    IsStronglyBoundaryMonotone Z (H.occupied x) ρs ∧ ∀ j : Fin (4 * k + 1),
      n (H.sectorPoint j) =
        ∑ i : Fin ρs.length, ({c ∈ ρs[(i : ℕ)] | (c.1 : ℕ) < j ∧ (j : ℕ) ≤ c.2}.card : ℤ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨hc.2.1, fun j => ?_⟩
  obtain ⟨⟨V, hV, hJ⟩, S, _, u, v, -, hn, he, -⟩ := exists_isEmbeddedCurve hc
  have := he.source.1
  have := he.source.2
  refine (Strips.Adjunction.domain_sectorPoint (Strips.isSimpleCurve_of_isCurve he) hV
    (fun s hs => (hJ.2 s hs).2) hn j).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> rfl

end BorderedFloer.AnalyticBorderedDiagram
