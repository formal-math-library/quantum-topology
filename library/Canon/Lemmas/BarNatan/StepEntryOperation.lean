/-
The entries of a string interaction inside a diagram are those of the operation of the rest of the
diagram.
-/
import Canon.Lemmas.BarNatan.Ends.Movie
import Canon.Lemmas.BarNatan.MovieNoJunk
import Canon.Lemmas.BarNatan.OperationActEntry

/-!
# The chain map of a string interaction inside a diagram

An elementary string interaction happens in a small disk, and the rest of the link or tangle diagram
is a planar arc diagram `D` whose other holes are filled with tangle diagrams.  The chain map of the
interaction in the whole diagram is `D(Ψ, I, …, I)`, where `Ψ` is its chain map in the small disk.

## Main results

* `BarNatan.MovieStep.bracketMap_entry_act`
* `BarNatan.TangleStep.bracketMap_entry_act`
-/

open CategoryTheory

namespace BarNatan

/-- **The chain map of an interaction in a link diagram is `D(Ψ, I, …, I)`**: the operation of the
rest `D` of the diagram on the chain map `Ψ` of the interaction in its small disk and on identities
of the other pieces. -/
theorem MovieStep.bracketMap_entry_act {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (so : ∀ {s : List Bool} (X : OrientedTangleDiagram s), LinearOrder X.State)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J') :
    bracketMap _ _ (so _) (so _) (MovieStep.act D σ T J ν hJ J' ν' hJ').entry
        (MovieStep.isChainMap_entry _) =
      (D.compositeBracketIso so T L J ν hJ).inv ≫
        complexOperationMap
            (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1)
            (actSlotMap so T L' (bracketMap L L' (so L) (so L') σ.entry σ.isChainMap_entry)) ≫
          (D.compositeBracketIso so T L' J' ν' hJ').hom :=
  D.bracketMap_actEntry_eq_complexOperationMap so T J ν hJ L' J' ν' hJ' σ.entry σ.isChainMap_entry

/-- **The chain map of an interaction in a tangle diagram is `D(Ψ, I, …, I)`**: the operation of the
rest `D` of the diagram on the chain map `Ψ` of the interaction in its small disk and on identities
of the other pieces. -/
theorem TangleStep.bracketMap_entry_act {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    {s : List Bool} (so : ∀ {s : List Bool} (X : OrientedTangleDiagram s), LinearOrder X.State)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J') :
    bracketMap _ _ (so _) (so _) (TangleStep.act D σ T J ν hJ J' ν' hJ').entry
        (TangleStep.isChainMap_entry _) =
      (D.compositeBracketIso so T L J ν hJ).inv ≫
        complexOperationMap
            (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1)
            (actSlotMap so T L' (bracketMap L L' (so L) (so L') σ.entry σ.isChainMap_entry)) ≫
          (D.compositeBracketIso so T L' J' ν' hJ').hom :=
  D.bracketMap_tangleActEntry_eq_complexOperationMap so T J ν hJ L' J' ν' hJ' σ.entry
    σ.isChainMap_entry

end BarNatan
