/-
Drawn ribbon graphs and embedded ribbon graphs in decorated cobordisms.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading
import Canon.Bridge.Proofs.CGP.State.ReadingUnique
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Reads

/-!
# Drawn ribbon graphs are all ribbon graphs

The graph of a `CGP.DecoratedCobordism` is given by a drawing in the cube and an embedding of a
neighbourhood of the drawing.  A `Canon.DecoratedCobordism` has no drawing: its graph is a
`Canon.EmbeddedRibbonGraph`, which consists of framed circles, framed arcs and embedded squares in
the manifold itself, and its free ends are the marked points of the two surfaces, with their
colours, signs and vectors.  Both describe the same decorated cobordisms.

## Main results

* `CGP.drawn_graphs_are_all_graphs`: the two directions.
-/

open scoped Manifold ContDiff

noncomputable section

namespace CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- **Drawn ribbon graphs are all ribbon graphs.**  Let `S` and `S'` be decorated surfaces.

* Every drawn decorated cobordism `M` from `S` to `S'` gives one with an embedded ribbon graph, in
  the same bordism: the arcs and circles run along the ribbons of `M`, with their colours,
  directions and framings, and the coupons are those of `M`.
* Every decorated cobordism `W` with an embedded ribbon graph arises in this way, up to a
  diffeomorphism that respects the parametrisation of the boundary.
* Diffeomorphic decorated cobordisms give diffeomorphic ones.

See more: bcgp-non-semisimple-tqft p.10
See more: bcgp-non-semisimple-tqft p.11 -/
theorem drawn_graphs_are_all_graphs (S S' : DecoratedSurface r) :
    (∀ M : DecoratedCobordism S S', M.IsReading M.toOther M.toBordismB.toOtherDiffeomorph) ∧
      (∀ W : Canon.DecoratedCobordism S.toOther S'.toOther,
        ∃ M : DecoratedCobordism S S', W.IsDiffeomorphic M.toOther) ∧
      ∀ M M' : DecoratedCobordism S S', M.IsDiffeomorphic M' →
        M.toOther.IsDiffeomorphic M'.toOther := by
  refine ⟨fun M => M.isReading_toOther, fun W => ?_, fun M M' h => h.toOther⟩
  obtain ⟨W', M, J, hW, hJ⟩ := exists_isReading W
  exact ⟨M, hW.trans (hJ.isDiffeomorphic M.isReading_toOther)⟩

end CGP

end
