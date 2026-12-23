/-
Markings of a pair of pants which are joined by moves.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Moves
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.Tripod
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# Moves on a pair of pants

A chart which covers a pair of pants carries the standard tripod to the graph of a marking without
cuts.  Z-moves change its distinguished leg, a B-move gives its image under a half twist, and an
F-move leads to it from a marking with a cut around the last hole.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open FurtherNotions.LegoGraph (pantsHoles_spec)
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings.Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {φ : ℂ → S} {p q : ℂ} {M N : Marking X}

/-- The pieces of a maximal marking by stars are spheres with at most three holes. -/
theorem exists_isOfType_of_isMaximal (hM : IsMaximal M) {U : Set S}
    (hU : IsCutComponent I M.curves U) : ∃ n ≤ 3, IsOfType U 0 0 n := by
  rcases hM U hU with ⟨R, a, G, D, φ, hc, ⟨ha, hd, v, hv, -⟩, hφ, rfl, -⟩ | ⟨h, -⟩
  · exact ⟨a.card + 1, by omega, Marking.isOfType_image ((norm_nonneg v).trans_lt hv)
      (fun z hz => (ha z hz).2) hd hφ⟩
  · exact ⟨0, by omega, h⟩

/-- **Z-moves** change the distinguished leg of a tripod. -/
theorem isZMove_of_isTripod (hφ : IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ)
    (hp : p ∈ vertices 2 pantsHoles) (hq : q ∈ vertices 2 pantsHoles) (hpq : p ≠ q)
    (hM : IsTripod M φ p) (hN : IsTripod N φ q) : IsZMove M N := by
  refine ⟨hM.curves.trans hN.curves.symm, (points_eq_empty hM.curves).trans
    (points_eq_empty hN.curves).symm, hM.edges.trans hN.edges.symm, _,
    hM.distinguished ▸ mem_singleton _, φ '' segment ℝ (-Complex.I) q, fun h => hpq ?_, by
      rw [hM.distinguished, hN.distinguished]
      simp⟩
  rw [hM.distinguished] at h
  exact (injOn_image_leg pantsHoles_spec (by simp) (by norm_num) hφ hq hp h).symm

/-- The chart draws its tripod. -/
theorem isDrawnBelow_of_isTripod (hφ : IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ)
    (hM : IsTripod M φ outerPoint) : IsDrawnBelow M 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} φ := by
  have hφ' : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ := by
    rwa [points_eq_empty hM.curves, empty_union, hM.curves]
  have hall : ∀ G ⊆ M.edges, seamsIn G (φ '' openHoledDisc 2 pantsHoles) = G := fun G hG => by
    refine subset_antisymm (fun _ h => h.1) fun A hA => ⟨hA, ?_⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hM.edges.subset (hG hA)
    exact ⟨φ (-Complex.I), mem_image_of_mem φ (left_mem_segment ℝ _ _), mem_image_of_mem φ
      (vertex_mem pantsHoles_spec (by simp) (by norm_num))⟩
  simpa using isDrawnBelow_of_star (R := 2) (D := {segment ℝ (-Complex.I) outerPoint})
    ⟨pantsHoles_spec, pairwise_pantsHoles, -Complex.I, by simp, by norm_num, rfl, by
      simp [outerPoint]⟩ hφ' ((hall _ Subset.rfl).trans hM.edges)
    ((hall _ M.distinguished_subset).trans (hM.distinguished.trans image_singleton.symm))

/-- **B-moves** lead from the image of a tripod under a half twist to the tripod. -/
theorem isBMove_of_isTripod (hφ : IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ)
    (hint : φ '' openHoledDisc 2 pantsHoles = I.interior S)
    (hM : IsTripod M (φ ∘ halfTwist) outerPoint) (hN : IsTripod N φ outerPoint) : IsBMove M N := by
  have hall : ∀ (P : Marking X) (G : Set (Set S)), P.curves = ∅ → G ⊆ P.edges →
      G \ seamsIn G (φ '' openHoledDisc 2 pantsHoles) = ∅ := by
    refine fun P G hP hG => sdiff_eq_empty.2 fun A hA => ⟨hA, ?_⟩
    rw [hint, ← ModelWithCorners.compl_boundary]
    simpa [hP] using P.edge_meets A (hG hA)
  refine ⟨φ, ⟨⟨∅, empty_subset _, hφ.2.2.1⟩, ⟨∅, empty_subset _, hφ.2.2.1⟩, ?_, ?_, ?_, ?_⟩,
    isDrawnBelow_of_isTripod (BordismPresentation.ArbitrarySeams.isPieceChart_comp_halfTwist hφ) hM,
    isDrawnBelow_of_isTripod hφ hN⟩
  · rw [hM.curves, hN.curves]
  · rw [points_eq_empty hM.curves, points_eq_empty hN.curves]
  · rw [hall M _ hM.curves Subset.rfl, hall N _ hN.curves Subset.rfl]
  · rw [hall M _ hM.curves M.distinguished_subset, hall N _ hN.curves N.distinguished_subset]

/-- The circle around a hole of the standard pair of pants is a round cut. -/
theorem isRoundCut_pants {b : ℝ} (hb : b = -1 ∨ b = 1) : IsRoundCut 2 pantsHoles b (3 / 4) ∧
    (innerHoles pantsHoles b (3 / 4)).card ≤ 2 ∧ (outerHoles pantsHoles b (3 / 4)).card ≤ 2 := by
  have hre : pantsHoles.image Complex.re = {-1, 1} := by
    simp [pantsHoles, Finset.image_insert]
  have hd : ∀ w ∈ pantsHoles, dist w b = 0 ∨ dist w b = 2 := by
    rcases hb with rfl | rfl <;> simp [pantsHoles, dist_eq_norm] <;> norm_num
  refine ⟨⟨pantsHoles_spec, pairwise_pantsHoles, by norm_num, fun z hz => ?_⟩, ?_, ?_⟩
  · rw [mem_sphere] at hz
    refine ⟨?_, fun hz' => ?_⟩
    · have h1 : dist (b : ℂ) 0 = 1 := by rcases hb with rfl | rfl <;> simp
      have := dist_triangle z b 0
      rw [mem_ball]
      linarith
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz'
      have h1 := dist_triangle z w b
      have h2 := dist_triangle_left w (b : ℂ) z
      have := mem_closedBall.1 hzw
      rcases hd w hw with h | h <;> linarith
  · rcases hb with rfl | rfl <;> rw [innerHoles, hre] <;>
      norm_num [Finset.filter_insert, Finset.filter_singleton, abs_of_pos, abs_of_neg]
  · rcases hb with rfl | rfl <;> rw [outerHoles, hre] <;>
      norm_num [Finset.filter_insert, Finset.filter_singleton, abs_of_pos, abs_of_neg]

/-- **F-moves** lead to a tripod from a marking with a cut around the last hole. -/
theorem exists_isFMove (hφ : IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ)
    (hint : φ '' openHoledDisc 2 pantsHoles = I.interior S) :
    ∃ M M' : Marking X, (IsMaximal M ∧ IsMaximal M') ∧ M.curves = {φ '' sphere 1 (3 / 4)} ∧
      IsTripod M' φ outerPoint ∧ IsFMove M M' := by
  obtain ⟨M', hM', h⟩ := exists_isTripod hφ hint (p := outerPoint)
    (by simp [PantsModel.vertices_eq])
  obtain ⟨hb, h₁, h₂⟩ := isRoundCut_pants (b := 1) (Or.inr rfl)
  obtain ⟨M, hM, hc, -, -, hF⟩ := hb.exists_isFMove h₁ h₂ (by simp [pantsHoles]; norm_num) hM'
    (by simpa using isDrawnBelow_of_isTripod hφ h)
  exact ⟨M, M', ⟨hM, hM'⟩, by simpa [h.curves] using hc, h, hF⟩

end FurtherTheorems.MaximalMarkings.Witnesses
