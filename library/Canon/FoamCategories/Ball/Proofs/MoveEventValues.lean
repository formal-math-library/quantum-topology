/-
Events over round discs have their local maps as stable values.
-/
import Canon.FoamCategories.Ball.Proofs.RestingColumn
import Canon.FoamCategories.Ball.Proofs.MovieUnique
import Canon.Lemmas.FloerLinks.EventValues.Proofs.Traced
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns
import Canon.Other.Proofs.Lemmas.Knot.Picture.CleanRadius

/-!
# Values of moves over round discs

A traced cobordism whose slices rest outside a round disc has, in every stretch of which it is the
part, a column over each larger disc with clean rim.  Where that column has only one local
morphism of degree zero this is its stable value: nothing is asked of what happens over the disc,
so the one degenerate time of a move may be as bad as can be.

## Main results

* `FloerLinks.EventValues.isStableValue_of_restingTrace`.
-/

noncomputable section

open CategoryTheory Set FoamCat
open scoped Manifold

namespace FloerLinks.EventValues

variable {C : Type*} [Category C] {obj : Canon.DrawnDiagram → C} {loc : ColumnRule.CutMaps obj}
  {locS : ColumnRule.SectionMaps obj} {rel : ColumnRule.RelabelMaps obj} {X Y : DrawnLink}
  {E : Knot.LinkCobordism X.link Y.link}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}

open Canon Canon.LinkCobordism in
/-- The first and the last link of a cobordism are the slices of a stretch of which it is the
part. -/
theorem isSliceAt_ends {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ}
    (hab : a < b) (hT : E.toSlab.IsPart T a b) :
    T.IsSliceAt a (MovieUnique.placed X).link ∧ T.IsSliceAt b (MovieUnique.placed Y).link := by
  refine ⟨?_, ?_⟩
  · simpa [MovieUnique.placed] using (hT.isSliceAt_iff hab ⟨le_rfl, zero_le_one⟩).1
      E.toSlab.slice_zero
  · simpa [MovieUnique.placed] using (hT.isSliceAt_iff hab ⟨zero_le_one, le_rfl⟩).1
      E.toSlab.slice_one

open Canon Canon.LinkCobordism in
/-- **A traced cobordism resting outside a disc has the only local morphism of a column about it
as stable value.** -/
theorem isStableValue_of_restingTrace (h : ColumnRule.IsLawfulData obj loc rel)
    (he : ColumnRule.HasEventMaps obj loc) (hc : ColumnRule.IsLocalClosed obj loc locS rel)
    (htr : IsTracedBy X Y E Φ) {c : ℝ × ℝ} {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hlt : r₀ < r₁)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc c r₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hT : E.toSlab.IsPart T a b)
    {φ : obj (MovieUnique.placed X) ⟶ obj (MovieUnique.placed Y)}
    (hloc : ∀ r ∈ Ioo r₀ r₁, T.IsColumn c r a b →
      ∀ K : T.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing,
        (ColumnRule.theory obj loc rel).IsColumnMap K 0 φ) :
    (ColumnRule.theory obj loc rel).IsStableValue T a (MovieUnique.placed X) b
      (MovieUnique.placed Y) φ := by
  obtain ⟨hX, hY⟩ := isSliceAt_ends hab hT
  have hgen : (MovieUnique.placed X).link.IsGeneric := (MovieUnique.placed X).drawing.generic
  obtain ⟨r, hr, hrim⟩ := hgen.exists_cleanRadius c hr₀ hlt
  have hsq : r₀ ^ 2 < r ^ 2 := by nlinarith [hr.1]
  have hrestT : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ Canon.roundDisc c r₀ →
      ((x, t) ∈ T.carrier ↔ x ∈ (MovieUnique.placed X).link.image) := by
    intro t ht x hx
    have hs : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hab.le),
        (div_le_one (sub_pos.2 hab)).2 (sub_le_sub ht.2 le_rfl)⟩
    have hm := hT.mem_iff hab.ne (x := x) hs
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel] at hm
    refine hm.symm.trans ⟨fun hz => ?_, fun hz => ⟨(hrest _ hs x hx).2 ?_, hs.1, hs.2⟩⟩
    · exact (Knot.Link.image_toPeriodOne X.link).superset ((hrest _ hs x hx).1 hz.1)
    · exact (Knot.Link.image_toPeriodOne X.link).subset hz
  have hcol : T.IsColumn c r a b := isColumn_of_resting (hr₀.trans_lt hr.1) hab hsub
    (isClosed_le (by fun_prop) continuous_const : IsClosed (Canon.roundDisc c r₀))
    (fun x hx => lt_of_le_of_lt (show (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ r₀ ^ 2 from hx) hsq)
    hrestT hgen (hX.isGenericOver_of_drawing (MovieUnique.placed X).drawing)
    (hY.isGenericOver_of_drawing (MovieUnique.placed Y).drawing) hrim
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY (MovieUnique.placed X).drawing
    (MovieUnique.placed Y).drawing
  refine ColumnRule.isStableValue_of_resting h he hc hcol hX hY (fun t ht x hx => ?_)
    (fun p hp hpt _ => not_isCriticalPoint_of_isPart htr hab hT hp hpt) K (hloc r hr hcol K)
  exact hrestT t ht x fun hin => hx (lt_of_le_of_lt
    (show (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 ≤ r₀ ^ 2 from hin) hsq)

end FloerLinks.EventValues

end
