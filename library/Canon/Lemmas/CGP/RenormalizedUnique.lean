/-
The renormalised invariant of ribbon graphs of the cube takes one value.
-/
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.RibbonDiagram.DeformationMoves

/-!
# The renormalised invariant is a function of the ribbon graph

Two expressions that present one closed ribbon graph up to deformation are related by the moves,
so they have the same values of `F'`, whatever edge of projective colour is cut and whatever
modified trace is used.  Hence `CGP.IsRenormalizedValue` is functional.

* `CGP.isotopicB_of_isPresentedBy`: presentations of one graph are related by the moves.
* `CGP.IsRenormalizedValue.unique`: a graph has at most one value.
* `CGP.IsRenormalizedValue.eq_of_isDeformableTo`: deformable graphs have equal values.
* `CGP.IsColouredValue.unique`: so has a graph with ribbons coloured by formal combinations.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace CGP

open QuantumGroup UnrolledSl2 WeightModuleB

variable {r : ℕ} [NeZero r]

/-- Expressions that present deformable graphs are related by the moves. -/
theorem isotopicB_of_isPresentedBy {Λ Λ' : ClosedDiagram r} (h : Λ.IsDeformableTo Λ')
    {E E' : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) (hE' : Λ'.IsPresentedBy E') : RibbonDiagramB.IsotopicB E E' := by
  obtain ⟨D, hD, hDΛ⟩ := hE
  obtain ⟨D', hD', hDΛ'⟩ := hE'
  exact RibbonDiagramB.isotopicB_of_isDeformableTo (isRibbon_of_ribbonSum _ ribbonSum_twist) hD
    hD' (hDΛ.trans (h.trans hDΛ'.symm))

/-- **`F'` is an isotopy invariant**: deformable graphs have equal values. -/
theorem IsRenormalizedValue.eq_of_isDeformableTo {Λ Λ' : ClosedDiagram r}
    (hΛ : Λ.IsDeformableTo Λ') {x x' : ℂ}
    (h : IsRenormalizedValue r Λ x) (h' : IsRenormalizedValue r Λ' x') : x = x' := by
  obtain ⟨-, t, ht, E, hE, hval⟩ := h
  obtain ⟨-, t', ht', E', hE', hval'⟩ := h'
  exact eq_of_isRenormalizedValue_of_isotopic ht ht' (isotopicB_of_isPresentedBy hΛ hE hE')
    hval hval'

/-- **`F'` is a function of the graph**: it depends neither on the presentation, nor on the edge
that is cut, nor on the choice of the modified trace. -/
theorem IsRenormalizedValue.unique {Λ : ClosedDiagram r} {x x' : ℂ}
    (h : IsRenormalizedValue r Λ x) (h' : IsRenormalizedValue r Λ x') : x = x' :=
  h.eq_of_isDeformableTo (Relation.EqvGen.refl _) h'

/-- A ribbon graph with ribbons coloured by formal linear combinations has at most one value of
the linear extension of `F'`. -/
theorem IsColouredValue.unique {n : ℕ} {Λ : ClosedDiagram r}
    {κ : Fin n → Fin Λ.graph.ribbons} {c : Fin n → WeightModuleB r →₀ ℂ} {x x' : ℂ}
    (h : IsColouredValue r Λ κ c x) (h' : IsColouredValue r Λ κ c x') : x = x' := by
  obtain ⟨-, v, hv, rfl⟩ := h
  obtain ⟨-, v', hv', rfl⟩ := h'
  refine Finset.sum_congr rfl fun V hV => ?_
  obtain ⟨Γ, hΓ, hval⟩ := hv V hV
  obtain ⟨Γ', hΓ', hval'⟩ := hv' V hV
  have hfig : Γ.figure = Γ'.figure :=
    Prod.ext (hΓ.2.trans hΓ'.2.symm) (hΓ.1.trans hΓ'.1.symm)
  rw [hval.eq_of_isDeformableTo (RibbonGraphB.Diagram.isDeformableTo_of_figure_eq hfig) hval']

end CGP

end
