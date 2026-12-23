import Canon.CobordismLow.DimensionOne.Proofs.Cells.Attach
import Canon.CobordismLow.DimensionOne.Proofs.Open.Contraction
import Canon.CobordismLow.DimensionOne.Proofs.Open.Models
import Canon.CobordismLow.DimensionOne.Proofs.Open.OpenKan
import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereArcs
import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereShrinking

/-!
# The open bordisms are the lists

The map from the open bordisms to the nerves of the groupoids of families of lists is a weak
equivalence at each index: a sphere whose lists bound shrinks to a sphere of arcs through the
crossings carried from the first vertex, and such a sphere contracts by straightening.

## Main results

* `CobordismLow.DimensionOne.isWeakEquivalence_toListBord_app`: the weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism

namespace CobordismLow.DimensionOne

/-- The lists of crossings give a weak equivalence from the open bordisms. -/
theorem isWeakEquivalence_toListBord_app (d : Index) :
    HigherCat.IsWeakEquivalence (toListBord.app d) := by
  refine isWeakEquivalence_toNerve_of_contractions (C := Lists.listsCat.obj d) _
    (exists_vertex_crossingFamily_iso d) fun l hl σ τ _ ↦ ?_
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨σw, σs, D, D', S₁, H, h₀, h₁⟩ := exists_isSphereShrinking σ
  refine ⟨σs, S₁, h₀, h₁, fun τ' w ↦ ?_⟩
  obtain ⟨A, hA, hL, hlike, hσ, hknot⟩ := H.exists_arcs w
  exact exists_contraction hl w hA hL hlike hσ hknot

end CobordismLow.DimensionOne
