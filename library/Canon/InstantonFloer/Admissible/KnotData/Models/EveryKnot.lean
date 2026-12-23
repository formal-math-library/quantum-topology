/-
Every knot of a closed oriented 3-manifold has an instanton knot homology.
-/
import Canon.Lemmas.Supplements.SeifertMap.Closed
import Canon.Lemmas.FurtherNotions.ClosureFrame.KnotData
import Canon.Sutured.KnotClosure.Models.PageClosure

/-!
# Data for every knot

Every knot of a closed connected oriented 3-manifold with a frame has a closure by an annulus whose
manifold has a frame too, and so it has data for its instanton homology.  If the knot bounds a
surface, then the closure caps it off.
-/

noncomputable section

open scoped Manifold ContDiff
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open InstantonFloer.Admissible InstantonFloer.Closed
open FurtherNotions.ClosureFrame FurtherProofs.InstantonKnot

namespace Supplements

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **Every knot has a framed closure**, with a standard curve, which caps off the given surface if
the knot bounds one. -/
theorem exists_knotClosure_orientedFrame [ConnectedSpace M] (e : OrientedFrame oM)
    {K : Knot.Link (𝓡 3) M 1} {F : Set M}
    (hF : Knot.IsSeifertSurface K F ∨ F = ∅ ∧ ∀ F, ¬ Knot.IsSeifertSurface K F) :
    ∃ (G : Sutured.KnotClosure K oM) (w : Set G.Y), G.seifertSurface = F ∧ ConnectedSpace G.Y ∧
      IsStandardCurve G.closure w ∧ Nonempty (OrientedFrame G.orientation) := by
  have : PathConnectedSpace M :=
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rcases hF with hF | ⟨rfl, hF⟩
  · obtain ⟨T, δ, θ, ho, hδ, hδ1, hθ, hn, hθF, hr, hT⟩ := SeifertMap.exists_seifertMap oM hF
    obtain ⟨oY, hY⟩ := exists_orientation T oM
    let G : Sutured.KnotClosure K oM :=
      { M := Shell T
        orientationM := shellOrientation T oM
        sutures := meridianSutures T oM ho
        inclusion := Shell.val
        Y := Closed T
        orientation := oY
        closure := annulusClosure ho hY
        seifertSurface := F
        cappedDual := cappedFun T θ (collapse δ)
        isKnotExterior := isKnotExterior_meridianSutures ho
        genus_pos := by rw [genus_annulusClosure]; exact one_pos
        hasNonseparatingCurve := hasNonseparatingCurve_annulusClosure ho hY
        isSeifertCapping := isSeifertCapping_cappedFun ho hY hF hδ hδ1 hθ hn hθF hr hT
        eq_empty := fun h => absurd hF (h F) }
    have hG : ConnectedSpace G.Y := connectedSpace_knotClosure_of_pathConnectedSpace G
    obtain ⟨A, hA, hAc⟩ := exists_coframe_closed_of_angle e.isFrame oM T
      (hasFDerivAt_im_collapse hδ) (fun z hz => collapse_eq_one_iff hδ hδ1 hz) hθ hn hr hT
    exact ⟨G, _, rfl, hG, isStandardCurve_annulusClosure ho hY,
      nonempty_orientedFrame_of_coframe (M := Closed T) oY hA hAc⟩
  · obtain ⟨T, ho, A, hA, hAc⟩ := exists_tube_coframe_closed (injective_frameCoframe e.isFrame)
      (continuous_frameCoframe e.isFrame) K oM
    have hG : ConnectedSpace (Closed T) :=
      connectedSpace_knotClosure_of_pathConnectedSpace (bareClosure ho hF)
    exact ⟨bareClosure ho hF, _, rfl, hG,
      isStandardCurve_annulusClosure ho (exists_orientation T oM).choose_spec,
      nonempty_orientedFrame_of_coframe (M := Closed T) _ hA hAc⟩

/-- **Every knot has an instanton knot homology**, graded by the given surface if the knot bounds
one. -/
theorem exists_knotData [ConnectedSpace M] (e : Nonempty (OrientedFrame oM))
    {K : Knot.Link (𝓡 3) M 1} {F : Set M}
    (hF : Knot.IsSeifertSurface K F ∨ F = ∅ ∧ ∀ F, ¬ Knot.IsSeifertSurface K F) :
    ∃ D : KnotData K oM, D.geometry.seifertSurface = F ∧
      IsStandardCurve D.geometry.closure D.curve ∧
      Nonempty (OrientedFrame D.geometry.orientation) := by
  obtain ⟨e⟩ := e
  obtain ⟨G, w, hGF, hG, hw, hf⟩ := exists_knotClosure_orientedFrame e hF
  obtain ⟨D, rfl, rfl⟩ := exists_knotData_of_connectedSpace G hf hw.isOddCurve hw.disjoint_inclM
  exact ⟨D, hGF, hw, hf⟩

end Supplements

end
