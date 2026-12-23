/-
Markings whose seams lie in the lower half of a sphere with four holes.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Image
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.FurtherNotions.SeamMoves.Witnesses.CutCharts
import Canon.FurtherNotions.SeamMoves.Witnesses.StraightSeams

/-!
# Seams below determine the marking

Two pairs of pants of a marking by straight triangles form a sphere with four holes.  If some chart
shows their seams in the lower half, an isotopy carries the seams to given ones.  So the marking is
determined up to isotopy by the cuts, their marked points and the other seams.

## Main results

* `FurtherNotions.SeamMoves.exists_straight_pieces`: the seams made straight.
* `FurtherNotions.SeamMoves.equiv_of_lower`: two markings with seams in the lower half are isotopic.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.FusionWitness FurtherTheory
open BordismPresentation.Markings (chart_seam subset_region mem_region region)
open FurtherTheorems.MaximalMarkings (IsCutSystem)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N : FurtherTheory.Marking X IsStraightTriangle} {ψ φ : ℂ → S}

/-- A seam which meets an open set does so off the cuts. -/
theorem exists_mem_region {A U : Set S} (hA : A ∈ M.edges) (hU : IsOpen U)
    (h : (A ∩ U).Nonempty) : ∃ x ∈ A ∩ U, x ∈ region I M.curves := by
  obtain ⟨x, hxA, hx⟩ := M.edge_meets A hA
  obtain ⟨R, a, G, D, χ, hG, hχ, hxχ, hs, -⟩ :=
    (M.exists_chart x hx).resolve_right fun h =>
      notMem_empty A (h.2 ▸ ⟨hA, x, hxA, mem_connectedComponentIn hx⟩)
  obtain ⟨rfl, rfl, -, rfl⟩ := isStraightTriangle_iff.1 hG
  obtain ⟨s, hs, rfl⟩ := hs.subset ⟨hA, x, hxA, hxχ⟩
  obtain ⟨y, hyA, hyU⟩ := h
  obtain ⟨w, hwU, hwA, hwP⟩ := mem_closure_iff.1
    ((chart_seam hχ rfl isPantsSeams_standardSeams hs).2.1 hyA) U hU hyU
  exact ⟨w, ⟨hwA, hwU⟩, subset_region hχ.2.2.1 hwP⟩

variable [FiniteDimensional ℝ E]

/-- The seams in the lower half of one pair of pants made straight. -/
theorem exists_straight
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles ψ)
    (hl : ∀ A ∈ M.edges, Disjoint A (ψ '' (openHoledDisc 2 pantsHoles ∩ {z | 0 < z.im}))) :
    ∃ N : FurtherTheory.Marking X IsStraightTriangle, M ≈ N ∧ N.curves = M.curves ∧
      N.points = M.points ∧ N.edges = (fun s => ψ '' s) '' standardSeams ∪
        M.edges \ seamsIn M.edges (ψ '' openHoledDisc 2 pantsHoles) := by
  obtain ⟨h, hh, h0, h1⟩ := exists_isotopy_standardSeams hψ hl
  set P := ψ '' openHoledDisc 2 pantsHoles
  have hfix : ∀ {A : Set S}, Disjoint A P → (h : S ≃ₜ S) '' A = A := fun {A} hA => by
    conv_rhs => rw [← image_id A]
    exact image_congr fun x hx => h0 x (disjoint_left.1 hA hx)
  have hoff : ∀ {x}, x ∈ P → ∀ c ∈ M.curves, x ∉ c := fun hx =>
    (mem_region.1 (subset_region hψ.2.2.1 hx)).2
  obtain ⟨N, hN⟩ := FurtherTheory.Marking.exists_isImage h M
  refine ⟨N, ⟨⟨h, BordismPresentation.homeoGroup_le_fixing h.2⟩,
    Homeomorph.mem_isotopicToOne.2 hh, hN⟩, ?_, ?_, ?_⟩
  · rw [hN.1]
    exact (image_congr fun c hc => hfix (disjoint_left.2 fun x hx hxP => hoff hxP c hc hx)).trans
      (image_id' _)
  · rw [hN.2.1]
    refine hfix (disjoint_left.2 fun x hx hxP => ?_)
    obtain ⟨c, hc, hxc⟩ := M.points_subset hx
    exact hoff hxP c hc hxc
  · have e : M.edges = seamsIn M.edges P ∪ M.edges \ seamsIn M.edges P :=
      (union_sdiff_cancel fun A hA => hA.1).symm
    conv_lhs => rw [hN.2.2.1, e, image_union, h1]
    congr 1
    exact (image_congr fun A hA => hfix (disjoint_left.2 fun x hx hxP =>
      hA.2 ⟨hA.1, x, hx, hxP⟩)).trans (image_id' _)

/-- **The seams in the lower half of a sphere with four holes made straight.** -/
theorem exists_straight_pieces {χ χ' : ℂ ≃ₜ ℂ} {W W' c : Set ℂ} {p : ℂ} (hc : IsCut c p W W')
    (h : IsPiece χ W c p) (h' : IsPiece χ' W' c p)
    (hup : ∀ z : ℂ, 0 < z.im → 0 < (χ z).im ∧ 0 < (χ' z).im)
    (hφ : IsPieceChart X (M.curves \ {φ '' c}) (M.points ∪ X.markedPoints) 4 fourHoles φ)
    (hcut : φ '' c ∈ M.curves) (hpt : φ p ∈ M.points)
    (hl : ∀ A ∈ M.edges, Disjoint A (φ '' (openHoledDisc 4 fourHoles ∩ {z | 0 < z.im}))) :
    ∃ N : FurtherTheory.Marking X IsStraightTriangle, M ≈ N ∧ N.curves = M.curves ∧
      N.points = M.points ∧ N.edges =
        (fun s => φ '' s) '' ((fun s => χ '' s) '' standardSeams ∪
          (fun s => χ' '' s) '' standardSeams) ∪
        M.edges \ seamsIn M.edges (φ '' openHoledDisc 4 fourHoles) := by
  have := X.t2Space
  have hψ := isPieceChart_piece hc h hφ hcut (.inl hpt)
  have hψ' := isPieceChart_piece (isCut_symm hc) h' hφ hcut (.inl hpt)
  have hWO : openHoledDisc 4 fourHoles \ c = W ∪ W' := inner_eq ▸ hc.2.2.2.2.2.2.2
  have hlow : ∀ {χ : ℂ ≃ₜ ℂ} {W : Set ℂ}, W ⊆ openHoledDisc 4 fourHoles → IsPiece χ W c p →
      (∀ z : ℂ, 0 < z.im → 0 < (χ z).im) → ∀ A ∈ M.edges,
        Disjoint A ((φ ∘ χ) '' (openHoledDisc 2 pantsHoles ∩ {z | 0 < z.im})) := by
    intro χ W hW h hup A hA
    refine (hl A hA).mono_right ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨χ z, ⟨hW ((h.2.1 z).2 hz.1), hup z hz.2⟩, rfl⟩
  have hW : W ⊆ openHoledDisc 4 fourHoles :=
    (subset_union_left.trans hWO.superset).trans sdiff_subset
  have hW' : W' ⊆ openHoledDisc 4 fourHoles :=
    (subset_union_right.trans hWO.superset).trans sdiff_subset
  obtain ⟨M₁, h₁, hc₁, hp₁, he₁⟩ := exists_straight hψ (hlow hW h fun z hz => (hup z hz).1)
  set P := (φ ∘ χ) '' openHoledDisc 2 pantsHoles with hP
  set P' := (φ ∘ χ') '' openHoledDisc 2 pantsHoles with hP'
  set U := φ '' openHoledDisc 4 fourHoles with hU
  have eP : P = φ '' W := by rw [hP, image_comp, image_open h]
  have eP' : P' = φ '' W' := by rw [hP', image_comp, image_open h']
  -- the new seams in the first pair of pants do not meet the second one
  have hstd : ∀ s ∈ standardSeams, Disjoint ((φ ∘ χ) '' s) P' := fun s hs => by
    refine disjoint_left.2 fun x hx hxP' => ?_
    rcases (chart_seam hψ rfl isPantsSeams_standardSeams hs).1 hx with hxP | hxV
    · obtain ⟨w, hw, rfl⟩ := eP.subset hxP
      obtain ⟨w', hw', e⟩ := eP'.subset hxP'
      exact disjoint_left.1 hc.2.2.2.2.2.2.1 hw (hφ.2.1 (hW' hw') (hW hw) e ▸ hw')
    · have hr := mem_region.1 (subset_region hψ'.2.2.1 hxP')
      rcases hxV with hxp | hxp
      · obtain ⟨d, hd, hxd⟩ := M.points_subset hxp
        exact hr.2 d hd hxd
      · exact hr.1 (X.markedPoints_subset hxp)
  obtain ⟨M₂, h₂, hc₂, hp₂, he₂⟩ := exists_straight (M := M₁) (hc₁ ▸ hp₁ ▸ hψ') fun A hA => by
    rcases he₁.subset hA with ⟨s, hs, rfl⟩ | hA
    · exact (hstd s hs).mono_right (image_mono inter_subset_left)
    · exact hlow hW' h' (fun z hz => (hup z hz).2) A hA.1
  refine ⟨M₂, Setoid.trans h₁ h₂, hc₂.trans hc₁, hp₂.trans hp₁, ?_⟩
  have hUo : IsOpen U := by
    have hC : IsCutSystem I M.curves M.points := ⟨M.finite_curves, M.isSimpleClosedCurve,
      M.pairwise_disjoint, M.disjoint_boundary, M.points_subset, M.existsUnique_point⟩
    exact hC.isOpen_piece sdiff_subset hφ.2.2.1
  have key : ∀ A ∈ M.edges, (A ∩ U).Nonempty ↔ (A ∩ P).Nonempty ∨ (A ∩ P').Nonempty := by
    intro A hA
    rw [← union_nonempty, ← inter_union_distrib_left, eP, eP', ← image_union, ← hWO]
    refine ⟨fun h => ?_, fun h => h.mono (inter_subset_inter_right _ (image_mono sdiff_subset))⟩
    obtain ⟨_, ⟨hxA, z, hz, rfl⟩, hr⟩ := exists_mem_region hA hUo h
    exact ⟨φ z, hxA, z, ⟨hz, fun hzc => (mem_region.1 hr).2 _ hcut (mem_image_of_mem φ hzc)⟩, rfl⟩
  have e : ∀ χ : ℂ ≃ₜ ℂ, (fun s => φ '' s) '' ((fun s => χ '' s) '' standardSeams) =
      (fun s => (φ ∘ χ) '' s) '' standardSeams := fun χ => by
    rw [image_image]
    exact image_congr fun s _ => (image_comp _ _ _).symm
  rw [he₂, he₁, image_union, e, e]
  ext A
  have hk := key A
  have hs : A ∈ (fun s => (φ ∘ χ) '' s) '' standardSeams → ¬ (A ∩ P').Nonempty := by
    rintro ⟨s, hs, rfl⟩
    exact not_nonempty_iff_eq_empty.2 (hstd s hs).inter_eq
  simp only [seamsIn, mem_union, mem_sdiff, mem_ofPred_eq]
  tauto

/-- **Seams in the lower half of a sphere with four holes determine the marking.** -/
theorem equiv_of_lower {b : ℂ} (hb : b = -1 ∨ b = 1)
    (hφ : IsPieceChart X (M.curves \ {φ '' sphere b 2}) (M.points ∪ X.markedPoints) 4
      {-2, 0, 2} φ)
    (hcut : φ '' sphere b 2 ∈ M.curves) (hpt : φ (b - 2 * Complex.I) ∈ M.points)
    (hc : M.curves = N.curves) (hp : M.points = N.points)
    (hM : ∀ A ∈ M.edges, Disjoint A (φ '' (openHoledDisc 4 {-2, 0, 2} ∩ {z | 0 < z.im})))
    (hN : ∀ A ∈ N.edges, Disjoint A (φ '' (openHoledDisc 4 {-2, 0, 2} ∩ {z | 0 < z.im})))
    (ho : M.edges \ seamsIn M.edges (φ '' openHoledDisc 4 {-2, 0, 2}) =
      N.edges \ seamsIn N.edges (φ '' openHoledDisc 4 {-2, 0, 2})) : M ≈ N := by
  obtain ⟨W, W', χ, χ', hW, h, h', hup⟩ := exists_pieces hb
  obtain ⟨M', hM', hc₁, hp₁, he₁⟩ := exists_straight_pieces hW h h' hup hφ hcut hpt hM
  obtain ⟨N', hN', hc₂, hp₂, he₂⟩ := exists_straight_pieces (M := N) hW h h' hup
    (hc ▸ hp ▸ hφ) (hc ▸ hcut) (hp ▸ hpt) hN
  suffices M' = N' from Setoid.trans hM' (this ▸ Setoid.symm hN')
  refine Marking.ext (by rw [hc₁, hc₂, hc]) (by rw [hp₁, hp₂, hp]) ?_ ?_
  · rw [he₁, he₂]
    exact congrArg _ ho
  · rw [M'.distinguished_eq_empty fun _ _ _ _ h => h.2.2.1,
      N'.distinguished_eq_empty fun _ _ _ _ h => h.2.2.1]

end FurtherNotions.SeamMoves
