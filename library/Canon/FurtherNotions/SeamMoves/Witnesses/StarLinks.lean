/-
The associativity moves between markings by stars are those of the complex of maximal markings.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StraightStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.FusionTarget
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.StarEdges
import Canon.Lemmas.FurtherNotions.SeamMoves
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.FusionMove
import Canon.FurtherNotions.SeamMoves.Witnesses.Image

/-!
# Associativity moves between markings by stars

The A-moves of `FurtherTheorems.MaximalMarkings` draw the stars anywhere below the holes.  They are the
associativity moves of `FurtherNotions` between markings by stars.

## Main results

* `FurtherNotions.SeamMoves.isAssociativityMove_iff_isAMove`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory FurtherTheorems.MaximalMarkings
open Surface hiding Marking MarkingClass
open BordismPresentation.Markings (mem_homeoGroup_of_isotopic mem_open_of_apply_mem)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' : Marking X} {R : ℝ} {a : Finset ℂ} {φ : ℂ → S}

/-- An edge which does not enter the upper half of a chart is drawn in the lower half. -/
theorem exists_image_eq_of_disjoint {C : Set (Set S)} {V : Set S} (hφ : IsPieceChart X C V R a φ)
    (hC : C ⊆ M.curves) {A : Set S} (hA : A ∈ seamsIn M.edges (φ '' openHoledDisc R a))
    (hd : Disjoint A (φ '' (openHoledDisc R a ∩ {z | 0 < z.im}))) :
    ∃ s ⊆ lowerHalf R a, A = φ '' s := by
  have := X.t2Space
  obtain ⟨B, p, -, hB, rfl, hp⟩ := exists_end_of_edge hφ hC hA
  have hc : IsCompact (lowerHalf R a) := (BordismPresentation.isCompact_holedDisc R a).inter_right
    (isClosed_le Complex.continuous_im continuous_const)
  have hBl : B ⊆ φ '' lowerHalf R a := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hB hx
    exact ⟨z, ⟨BordismPresentation.openHoledDisc_subset _ _ hz, not_lt.1 fun hi : 0 < z.im =>
      disjoint_left.1 hd (.inr hx) ⟨z, ⟨hz, hi⟩, rfl⟩⟩, rfl⟩
  have hsub : insert p B ⊆ φ '' lowerHalf R a := insert_subset (closure_minimal hBl
    (hc.image_of_continuousOn (hφ.1.mono inter_subset_left)).isClosed hp) hBl
  exact ⟨lowerHalf R a ∩ φ ⁻¹' insert p B, inter_subset_left, by
    rw [image_inter_preimage, inter_eq_right.2 hsub]⟩

/-- A cut at which all distinguished edges end is drawn as in an A-move. -/
theorem isDrawnBelow_of_isDrawnCut {N : Marking X} {b r : ℝ} (h : IsDrawnCut R a φ b r M N)
    (hd : ∀ A ∈ seamsIn M.distinguished (φ '' openHoledDisc R a), φ (b - r * Complex.I) ∈ A) :
    IsDrawnBelow M R a {sphere (b : ℂ) r} {s | b - r * Complex.I ∈ s} φ := by
  have hφ := h.isLowerChart.isPieceChart
  have hps : (b - r * Complex.I : ℂ) ∈ openHoledDisc R a :=
    h.isRoundCut.subset (by simp [abs_of_pos h.isRoundCut.pos])
  refine h.isRoundCut.isDrawnBelow h.isLowerChart.isRowDisc.half_lt (isCutSystem N) hφ h.curves
    (h.points ▸ subset_insert _ _) fun A hA => ?_
  obtain ⟨s, hs, hsc, rfl⟩ := h.edges A hA
  refine ⟨s, hs, hsc, rfl, fun hAd => ?_, fun hp => ?_⟩
  · obtain ⟨z, hz, e⟩ := hd _ ⟨hAd, hA.2⟩
    exact hφ.2.1 (mem_open_of_apply_mem hφ (hs hz).1 (e ▸ mem_image_of_mem φ hps)) hps e ▸ hz
  · -- in its pair of pants only one edge ends at the cut, so it is the distinguished one
    obtain ⟨V, hV, hAV⟩ := exists_piece_of_mem_edges M hA.1
    have hVU : V ⊆ φ '' openHoledDisc R a :=
      piece_subset_of_edge hφ (h.curves ▸ subset_insert _ _) hV hAV hA.2
    obtain ⟨B, B', hB, rfl⟩ : ∃ B B', IsSides b r B B' ∧ V = φ '' (openHoledDisc R a \ B') := by
      rcases h.eq_side_or (.inl ⟨rfl, rfl⟩) hV hVU with e | e
      exacts [⟨_, _, .inl ⟨rfl, rfl⟩, e⟩, ⟨_, _, .inr ⟨rfl, rfl⟩, e⟩]
    obtain ⟨D, hD⟩ := h.exists_distinguished hB
    have hD' := hD.superset rfl
    obtain ⟨R₁, a₁, σ, hσ, hσ₀, hψ⟩ := h.exists_isCutMap hB
    obtain ⟨A₀, hA₀, hr⟩ := hψ.exists_isRoot
    have hσU : φ ∘ σ '' openHoledDisc R₁ a₁ = φ '' (openHoledDisc R a \ B') := by
      rw [image_comp, hσ.bijOn_open.image_eq]
    have key := fun A' hA' hp => h.eq_of_mem (A' := A') hσ hσ₀ hψ hA₀ hr (hσU ▸ hA') hp
    rw [key _ hAV (mem_image_of_mem φ hp), ← key D ⟨M.distinguished_subset hD'.1, hD'.2⟩
      (hd D ⟨hD'.1, hD'.2.mono (inter_subset_inter_right _ hVU)⟩)]
    exact hD'.1

/-- A cut drawn as in an A-move is one in the sense of associativity moves. -/
theorem hasCutAt_of_isDrawnBelow {b : ℝ} (hb : b = -1 ∨ b = 1)
    (h : IsDrawnBelow M 4 {-2, 0, 2} {sphere (b : ℂ) 2} {s | b - 2 * Complex.I ∈ s} φ) :
    HasCutAt M φ b :=
  cut_of_isDrawnBelow hb h

/-- **The associativity moves between markings by stars** are the A-moves. -/
theorem isAssociativityMove_iff_isAMove : IsAssociativityMove M M' ↔ IsAMove M M' := by
  constructor
  · rintro ⟨φ, h, h', ho⟩
    obtain ⟨hc, hp, -⟩ := h.curves_points (.inl rfl)
    obtain ⟨hc', hp', hp''⟩ := h'.curves_points (.inr rfl)
    obtain ⟨-, -, hC, hP, hE⟩ := id ho
    rw [hc, hc'] at hC
    rw [hp, hp'] at hP
    obtain ⟨N, hM, hM'⟩ := exists_isDrawnCut h.2.1 h.1 h.2.2.1
      (by rw [hC, insert_sdiff_singleton, insert_eq_of_mem h'.2.1]) (by rwa [hP]) hE (by
        rintro A ⟨hA | hA, hne⟩
        exacts [exists_image_eq_of_disjoint h.1 sdiff_subset ⟨hA, hne⟩ (h.2.2.2.1 A hA),
          exists_image_eq_of_disjoint h'.1 sdiff_subset ⟨hA, hne⟩ (h'.2.2.2.1 A hA)])
    exact ⟨φ, ho, by simpa using isDrawnBelow_of_isDrawnCut hM (by simpa using h.2.2.2.2),
      by simpa using isDrawnBelow_of_isDrawnCut hM' (by simpa using h'.2.2.2.2)⟩
  · rintro ⟨φ, ho, h, h'⟩
    exact ⟨φ, by simpa using hasCutAt_of_isDrawnBelow (.inl rfl) (by simpa using h),
      by simpa using hasCutAt_of_isDrawnBelow (.inr rfl) (by simpa using h'), ho⟩

end FurtherNotions.SeamMoves
