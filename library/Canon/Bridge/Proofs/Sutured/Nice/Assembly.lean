/-
A nice picture from the moves in a frame.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Algorithm
import Canon.Bridge.Proofs.Sutured.Nice.NiceOfStage

/-!
# A nice picture from the moves in a frame

The maps of the polygonal stages in a frame, seen from either family, form a class that the
algorithm of Juhász, Theorem 6.4, acts on as soon as fingers and handleslides off the completed
edges lead from stage to stage.  Then some stage has a nice picture, and its diagram is admissible.

## Main results

* `Sutured.Nice.Stage.exists_nicePicture`.
-/

noncomputable section

open Set Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap
open scoped Manifold ContDiff

namespace Sutured.Nice.Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

/-- The map is that of a polygonal stage, seen from one family. -/
def IsModelled (F : Frame M) (Q : DecomposingSurface γ → Prop) (L : LineMap) : Prop :=
  ∃ s : Stage F Q, s.IsPolygonal ∧ ∃ c, Nonempty ((s.lineMapOf c).Iso L)

/-- Across an axis the crossing is the same. -/
theorem fst_fA (s : Stage F Q) (x : s.fine.Dart) :
    (s.lineMap.toMap.fA x : s.fine.Dart).1 = x.1 := by
  show (bif s.fine.family x then _ else _ : s.fine.Dart).1 = _
  cases s.fine.family x
  exacts [s.fst_rot_symm x, rfl]

/-- Across the other axis the crossing is the same. -/
theorem fst_fB (s : Stage F Q) (x : s.fine.Dart) :
    (s.lineMap.toMap.fB x : s.fine.Dart).1 = x.1 := by
  show (bif s.fine.family x then _ else _ : s.fine.Dart).1 = _
  cases s.fine.family x
  exacts [rfl, s.fst_rot_symm x]

/-- An edge of a completed edge is one at both ends, on the map seen from either family. -/
theorem fixedB_sB (s : Stage F Q) (c : Bool) (x : (s.lineMapOf c).toMap.Dart) :
    (s.lineMapOf c).fixedB ((s.lineMapOf c).toMap.sB x) ↔ (s.lineMapOf c).fixedB x := by
  cases c
  · change s.IsAdded false (s.lineMap.toMap.sA x : s.fine.Dart).1 ↔ s.IsAdded false x.1
    suffices key : ∀ z : s.fine.Dart, s.fine.family z = false →
        (s.IsAdded false (s.lineMap.toMap.sA z : s.fine.Dart).1 ↔ s.IsAdded false z.1) by
      cases hc : s.fine.family x
      · exact key x hc
      · have h := key (s.lineMap.toMap.sA x) ((s.lineMap.toMap.parity_sA x).trans
          (congrArg not hc))
        exact h.symm.trans (iff_of_eq (congrArg (fun w : s.fine.Dart => s.IsAdded false w.1)
          (s.lineMap.toMap.sA_sA x)))
    intro z hz
    show s.IsAdded false (bif s.fine.family z then _ else _ : s.fine.Dart).1 ↔ _
    rw [hz]
    have h := s.isAdded_next z
    rw [hz] at h
    exact h
  · change s.IsAdded true (s.lineMap.toMap.sB x : s.fine.Dart).1 ↔ s.IsAdded true x.1
    suffices key : ∀ z : s.fine.Dart, s.fine.family z = true →
        (s.IsAdded true (s.lineMap.toMap.sB z : s.fine.Dart).1 ↔ s.IsAdded true z.1) by
      cases hc : s.fine.family x
      · have h := key (s.lineMap.toMap.sB x) ((s.lineMap.toMap.parity_sB x).trans
          (congrArg not hc))
        exact h.symm.trans (iff_of_eq (congrArg (fun w : s.fine.Dart => s.IsAdded true w.1)
          (s.lineMap.toMap.sB_sB x)))
      · exact key x hc
    intro z hz
    show s.IsAdded true (bif s.fine.family z then _ else _ : s.fine.Dart).1 ↔ _
    rw [hz]
    have h := s.isAdded_next z
    rw [hz] at h
    exact h

/-- The modelled maps are closed under the moves, if these lead from stage to stage. -/
theorem isMoveClosed_isModelled
    (finger : ∀ (s : Stage F Q) (c : Bool) {L L' : LineMap}, s.IsPolygonal →
      Nonempty ((s.lineMapOf c).Iso L) → BetaFinger L L' →
      ∃ s' : Stage F Q, s'.IsPolygonal ∧ Nonempty ((s'.lineMapOf c).Iso L'))
    (slide : ∀ (s : Stage F Q) (c : Bool) {L L' : LineMap}, s.IsPolygonal →
      Nonempty ((s.lineMapOf c).Iso L) → BetaSlide L L' →
      ∃ s' : Stage F Q, s'.IsPolygonal ∧ Nonempty ((s'.lineMapOf c).Iso L')) :
    IsMoveClosed (IsModelled F Q) where
  fA_fixedA := by
    rintro L ⟨s, -, c, ⟨g⟩⟩ x
    obtain ⟨z, rfl⟩ := g.toEquiv.surjective x
    rw [g.fA, g.fixedA, g.fixedA]
    cases c
    · exact iff_of_eq (congrArg (s.IsAdded true) (s.fst_fB z))
    · exact iff_of_eq (congrArg (s.IsAdded false) (s.fst_fA z))
  fB_fixedB := by
    rintro L ⟨s, -, c, ⟨g⟩⟩ x
    obtain ⟨z, rfl⟩ := g.toEquiv.surjective x
    rw [g.fB, g.fixedB, g.fixedB]
    cases c
    · exact iff_of_eq (congrArg (s.IsAdded false) (s.fst_fA z))
    · exact iff_of_eq (congrArg (s.IsAdded true) (s.fst_fB z))
  sB_fixedB := by
    rintro L ⟨s, -, c, ⟨g⟩⟩ x
    obtain ⟨z, rfl⟩ := g.toEquiv.surjective x
    rw [g.sB, g.fixedB, g.fixedB]
    exact s.fixedB_sB c z
  isCoveredAcross := by
    rintro L ⟨s, hs, c, ⟨g⟩⟩
    refine g.isCoveredAcross ?_
    cases c
    · exact fun x => (hs.isCoveredAcross x).imp fun _ h => LineMap.reachAcross_swap.2 h
    · exact hs.isCoveredAcross
  isCovered_swap := by
    rintro L ⟨s, hs, c, ⟨g⟩⟩
    refine g.swap.isCovered ?_
    cases c
    exacts [hs.isCovered, hs.isCovered_swap]
  marked_side := by
    rintro L ⟨s, -, c, ⟨g⟩⟩ x hx
    obtain ⟨z, rfl⟩ := g.toEquiv.surjective x
    exact g.marked_side (s.exists_marked_side c z ((g.fixedB z).1 hx))
  finger := fun h ⟨s, hs, c, hg⟩ =>
    let ⟨s', hs', hg'⟩ := finger s c hs hg h
    ⟨s', hs', c, hg'⟩
  slide := fun h ⟨s, hs, c, hg⟩ =>
    let ⟨s', hs', hg'⟩ := slide s c hs hg h
    ⟨s', hs', c, hg'⟩
  swap := by
    rintro L ⟨s, hs, c, ⟨g⟩⟩
    refine ⟨s, hs, !c, ?_⟩
    cases c
    exacts [⟨g.swap⟩, ⟨g.swap⟩]

/-- If the moves lead from stage to stage, some stage has an admissible diagram with a nice
picture. -/
theorem exists_nicePicture
    (finger : ∀ (s : Stage F Q) (c : Bool) {L L' : LineMap}, s.IsPolygonal →
      Nonempty ((s.lineMapOf c).Iso L) → BetaFinger L L' →
      ∃ s' : Stage F Q, s'.IsPolygonal ∧ Nonempty ((s'.lineMapOf c).Iso L'))
    (slide : ∀ (s : Stage F Q) (c : Bool) {L L' : LineMap}, s.IsPolygonal →
      Nonempty ((s.lineMapOf c).Iso L) → BetaSlide L L' →
      ∃ s' : Stage F Q, s'.IsPolygonal ∧ Nonempty ((s'.lineMapOf c).Iso L'))
    {s : Stage F Q} (hs : s.IsPolygonal) :
    ∃ s' : Stage F Q, s'.diagram.IsAdmissible ∧ Nonempty (s'.diagram.NicePicture s'.cut) := by
  obtain ⟨L', ⟨s', hs', c, ⟨g⟩⟩, hle⟩ :=
    (isMoveClosed_isModelled finger slide).exists_half_le_two
      (L := s.lineMap) ⟨s, hs, true, ⟨.refl _⟩⟩
  have hhalf : ∀ z : (s'.lineMapOf c).toMap.Dart, ¬ (s'.lineMapOf c).toMap.marked z →
      (s'.lineMapOf c).toMap.half z ≤ 2 := fun z hz =>
    g.half_eq z ▸ hle _ (mt (g.marked z).1 hz)
  obtain ⟨N⟩ : Nonempty (s'.diagram.NicePicture s'.cut) := hs'.nonempty_nicePicture <| by
    cases c
    · exact fun x hx => half_swapMap s'.lineMap.toMap x ▸ hhalf x hx
    · exact hhalf
  exact ⟨s', isAdmissible_of_nicePicture N, ⟨N⟩⟩

end Sutured.Nice.Stage
