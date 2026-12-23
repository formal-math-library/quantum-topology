/-
Tracked chains between the labelled codes of plane diagrams that differ by Reidemeister moves.
-/
import Canon.Lemmas.Diagram.NumberedMoves
import Canon.Lemmas.Diagram.PlaneCode
import Canon.Lemmas.Diagram.PresentsTriangle

/-!
# Reidemeister moves of numbered plane diagrams on labelled codes

An oriented Reidemeister move between two plane diagrams keeps the numbering of their curves,
and so does an isotopy of the plane that carries every curve onto the curve with the same number
(`Diagram.PlaneDiagram.NumberedIsotopic`).  On labelled codes of the two diagrams
(`Diagram.PlaneDiagram.IsCodeOf`), with the same labels on the curves, it is a relabelling or a
move that carries the labels of the darts along (`Diagram.PD.IsoTracking`,
`Diagram.PD.IsTrackedMove`).

## Main results

* `Diagram.PlaneDiagram.IsCodeOf.isoTracking`: labelled codes of two diagrams that differ by an
  isotopy of the plane which keeps the numbering of the curves differ by a relabelling that
  carries directions and labels.
* `Diagram.PlaneDiagram.IsCodeOf.isTrackedMove`: an oriented move of plane diagrams, applied
  forwards, is a tracked move of the same form between their labelled codes.
* `Diagram.PlaneDiagram.IsCodeOf.trackedChain`: labelled codes of two plane diagrams that are
  joined by isotopies of the plane which keep the numbering of the curves and oriented
  Reidemeister moves (`Diagram.PlaneDiagram.NumberedEquivalentWithin`) are joined by a tracked
  chain.
-/

namespace Diagram

namespace PlaneDiagram

variable {ι : Type*} {n : ℕ} {D D' : PlaneDiagram n} {ℓ : Fin n → ι} {X Y : PD.LabelledCode ι}

/-- Labelled codes of two plane diagrams, with the same labels on the curves, of which the second
is the image of the first under an isotopy of the plane that carries every curve onto the curve
with the same number, differ by a relabelling of the crossings and of their darts that carries
directions and labels. -/
theorem IsCodeOf.isoTracking (hX : D.IsCodeOf ℓ X) (hY : D'.IsCodeOf ℓ Y)
    (hi : D.NumberedIsotopic D') : PD.IsoTracking X Y := by
  obtain ⟨comp, par, hm, hl, -⟩ := hX
  obtain ⟨comp', par', hm', hl', -⟩ := hY
  obtain ⟨par₁, hm₁⟩ := hm.of_numberedIsotopic hi
  obtain ⟨hloops, e, r, h1, h2, h3, h4⟩ := hm₁.exists_relabelling_sameParam hm'
  refine ⟨hloops, e, r, h1, h2, fun c i => ?_⟩
  show (Y.orient.out (e c, i + r c), Y.dartLabel (e c, i + r c)) =
    (X.orient.out (c, i), X.dartLabel (c, i))
  rw [h3 c i, hl', hl, (h4 c i).1]

/-- **Oriented moves of plane diagrams are tracked moves of their labelled codes.**  If the plane
diagram `D'` is obtained from the plane diagram `D` by a Reidemeister move of an oriented form,
applied forwards, then a labelled code of `D'` is obtained from a labelled code of `D`, with the
same labels on the curves, by a move of the same form whose witness carries the labels of the
darts. -/
theorem IsCodeOf.isTrackedMove (hX : D.IsCodeOf ℓ X) (hY : D'.IsCodeOf ℓ Y)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (hmv : D.IsForwardMove τ D') :
    PD.IsTrackedMove τ X Y := by
  obtain ⟨comp, par, hm, hl, -⟩ := hX
  obtain ⟨comp', par', hm', hl', -⟩ := hY
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨c, r, i, a, b, s, t, hk, hccw, hfirst⟩ := hmv
    obtain ⟨d, h1, h2, h3, f, ρ, hE, hdir, hsame⟩ :=
      hk.exists_curl_of_isMarking hm hm' hccw hfirst
    refine ⟨d, h1, h2, h3, f, ρ, hE, fun x l => ?_⟩
    show (Y.orient.out (f x, l + ρ x), Y.dartLabel (f x, l + ρ x)) =
      (X.orient.out (x, l), X.dartLabel (x, l))
    rw [hdir x l, hl', hl, (hsame x l).1]
  · obtain ⟨c, r, i, j, a, b, a', b', p, q, hk, hpar, hfirst⟩ := hmv
    obtain ⟨A, B, h1, h2, h3, h4, h5, h6, h7, f, ρ, hE, hdir, hsame⟩ :=
      hk.exists_bigon_of_isMarking hm hm' hpar hfirst
    refine ⟨A, B, h1, h2, h3, h4, h5, h6, h7, f, ρ, hE, fun x l => ?_⟩
    show (Y.orient.out (f x, l + ρ x), Y.dartLabel (f x, l + ρ x)) =
      (X.orient.out (x, l), X.dartLabel (x, l))
    rw [hdir x l, hl', hl, (hsame x l).1]
  · obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hk, htm, htb, hmb⟩ :=
      hmv
    obtain ⟨A, B, C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hloops, e, ρ, g1, g2, g3,
      g4⟩ := hk.exists_triangle_of_isMarking hm hm' htm htb hmb
    refine ⟨A, B, C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hloops, e, ρ, g1, g2,
      fun q l => ?_⟩
    show (Y.orient.out (e q, l + ρ q), Y.dartLabel (e q, l + ρ q)) =
      (X.orient.out (q, l), X.dartLabel (q, l))
    rw [g3 q l, hl', hl, g4 q l]

/-- Labelled codes of two plane diagrams, with the same labels on the curves, that differ by an
isotopy of the plane which keeps the numbering of the curves or by one oriented Reidemeister
move, in either direction, differ by a tracked step. -/
theorem IsCodeOf.isTrackedStep (hX : D.IsCodeOf ℓ X) (hY : D'.IsCodeOf ℓ Y)
    (h : D.NumberedIsotopic D' ∨ ∃ τ, D.IsOrientedMove τ D') : PD.IsTrackedStep X Y := by
  refine ⟨hX.isPlanar, hY.isPlanar, hX.range_label.trans hY.range_label.symm, ?_⟩
  rcases h with hi | ⟨τ, hmv | hmv⟩
  · exact Or.inl (hX.isoTracking hY hi)
  · exact Or.inr ⟨τ, Or.inl (hX.isTrackedMove hY hmv)⟩
  · exact Or.inr ⟨τ, Or.inr (hY.isTrackedMove hX hmv)⟩

/-- **Reidemeister equivalent plane diagrams have labelled codes joined by a tracked chain.**
Labelled codes of two plane diagrams which differ by isotopies of the plane that keep the
numbering of the curves and oriented Reidemeister moves, with the same labels on the curves, are
joined by a chain of relabellings and oriented Reidemeister moves that carry the labels of the
components.  In particular two labelled codes of one plane diagram are. -/
theorem IsCodeOf.trackedChain (hℓ : Function.Injective ℓ)
    (h : D.NumberedEquivalentWithin Set.univ D') (hX : D.IsCodeOf ℓ X) (hY : D'.IsCodeOf ℓ Y) :
    PD.TrackedChain X Y := by
  have key : ∀ E E' : PlaneDiagram n, E.NumberedEquivalentWithin Set.univ E' →
      ∀ X Y : PD.LabelledCode ι, E.IsCodeOf ℓ X → E'.IsCodeOf ℓ Y → PD.TrackedChain X Y := by
    intro E E' hE
    induction hE with
    | rel x y hxy =>
      exact fun X Y hX hY =>
        (hX.isTrackedStep hY (hxy.imp_right fun ⟨τ, _, hτ⟩ => ⟨τ, hτ⟩)).trackedChain
    | refl x =>
      exact fun X Y hX hY =>
        (hX.isTrackedStep hY (Or.inl (NumberedIsotopic.refl x))).trackedChain
    | symm x y _ ih => exact fun X Y hX hY => (ih Y X hY hX).symm
    | trans x y z _ _ ih₁ ih₂ =>
      intro X Y hX hY
      obtain ⟨M, hM⟩ := exists_isCodeOf y hℓ
      exact (ih₁ X M hX hM).trans (ih₂ M Y hM hY)
  exact key D D' h X Y hX hY

end PlaneDiagram

end Diagram
