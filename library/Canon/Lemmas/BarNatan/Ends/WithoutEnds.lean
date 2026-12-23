/-
Movies of link diagrams as movies of tangle diagrams without ends: the entries are the same.
-/
import Canon.Lemmas.BarNatan.Ends.Movie

/-!
# The entries of a movie of tangle diagrams without ends

The entries of the chain map of a movie of link diagrams are those of the same movie, regarded as a
movie of tangle diagrams without ends.

## Main results

* `BarNatan.OrientedPlanarArcCode.tangleActEntry_eq_actEntry`: the morphism that a planar arc
  diagram without marked points on its outer circle induces from a morphism in its hole `0`.
* `BarNatan.Movie.entry_toTangle`: the entries of a movie of link diagrams.
-/

open CategoryTheory

namespace BarNatan

namespace OrientedPlanarArcCode

/-- For a composite diagram without ends, the two ways to say that two closed curves are the same
agree. -/
theorem sameClosedCurve_eq_sameCurve {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss []) (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ}
    (J : D.PieceRegion T → Fin m) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J) (a : (D.composite T J ν hJ).State) :
    D.SameClosedCurve T J ν hJ a = D.SameCurve T J ν hJ a := by
  funext x y
  rcases x with n | u | γ
  · rcases y with l | ⟨i, l | v | δ⟩ | δ <;> rfl
  · exact u.2.elim0
  · rcases y with l | ⟨i, l | v | δ⟩ | δ <;> rfl

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- **The morphism induced by a planar arc diagram, without ends.**  For a planar arc diagram
without marked points on its outer circle, the entries `tangleActEntry` and `actEntry` agree. -/
theorem tangleActEntry_eq_actEntry :
    D.tangleActEntry f T J ν hJ J' ν' hJ' = D.actEntry f T J ν hJ J' ν' hJ' := by
  funext a a'
  unfold tangleActEntry actEntry
  rw [D.sameClosedCurve_eq_sameCurve (withActive L T) J ν hJ a,
    D.sameClosedCurve_eq_sameCurve (withActive L' T) J' ν' hJ' a']
  exact congrArg₂ (fun u v => _ • (Cob3l.homMk u ≫ _ ≫ Cob3l.homMk v))
    (Cobordism.ofMatching_eq_ofRel _) (Cobordism.ofMatching_eq_ofRel _)

end OrientedPlanarArcCode

/-- The entries of a relabelling, without ends. -/
theorem tangleRelabelEntry_eq_relabelEntry {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) :
    tangleRelabelEntry e r π = relabelEntry e r π := by
  funext a a'
  have h : SameRelabelledCurve e r π a a' = RelabelCurve e r π a a' := by
    funext x y
    rcases x with n | u | γ
    · rcases y with n' | u' | γ' <;> rfl
    · exact u.2.elim0
    · rcases y with n' | u' | γ' <;> rfl
  unfold tangleRelabelEntry relabelEntry
  rw [h]
  exact if_congr Iff.rfl (congrArg (fun u => _ • Cob3l.homMk u) (Cobordism.ofMatching_eq_ofRel _))
    rfl

/-- The entries of a step of a movie of link diagrams are those of the step as a step of a movie of
tangle diagrams. -/
theorem MovieStep.entry_toTangle : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y),
    σ.toTangle.entry = σ.entry
  | _, _, .act D σ T J ν hJ J' ν' hJ' => D.tangleActEntry_eq_actEntry σ.entry T J ν hJ J' ν' hJ'
  | _, _, .relabel e r π _ => tangleRelabelEntry_eq_relabelEntry e r π

/-- **The entries of a movie of link diagrams** are those of the movie as a movie of tangle diagrams
without ends. -/
theorem Movie.entry_toTangle {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []} (m : Movie X Y), m.toTangle.entry = m.entry
  | _, @Quiver.Path.nil _ movieQuiver _ => rfl
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ =>
    (TangleMovie.entry_snoc (Movie.toTangle m) σ.toTangle).trans
      (congrArg₂ compEntry (Movie.entry_toTangle m) σ.entry_toTangle)

end BarNatan
