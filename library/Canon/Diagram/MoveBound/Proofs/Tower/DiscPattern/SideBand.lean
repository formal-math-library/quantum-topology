/-
The two closed sides as the edge of the bands.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Producer
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideChoice
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.SideChoice

/-!
# The sides in the edge of the bands

What is left of the closed bands after the open ones are taken out is made of the new lakes, so it
is the disjoint union of the two closed sides of a coorientation.  A family of closed faces that
goes into it splits, as a face is connected: some of the faces make up what goes into one side.

## Main results

* `LowDimensionalTopology.Tower.closedSide_union_eq`: the two sides are the edge.
* `LowDimensionalTopology.Tower.exists_faces_of_side`: the faces over one side.

This file contains auxiliary lemmas only.
-/

open Set Canon NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Knottedness.PatternedComplex
open Manifold3 AbstractSimplicialComplex
open NormalSurfaces.Knottedness.Simplicial (far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern} {x : Fin n × Fin 10 → ℕ} (hx : CarriesPattern x P)
  (s : PatternedComplex.Point P.count → Bool) (b : Bool)

include hx in
/-- **The two closed sides are the edge of the bands.** -/
theorem closedSide_union_eq :
    closedSide (P := P) x s b ∪ closedSide (P := P) x s (!b) =
      cutComplement V x ∩ placedBand V x {r | |r| ≤ 1 / 4} := by
  obtain ⟨hl, hcount, harc⟩ := hx
  have H := isCornerDarts_cut hl hcount harc (P := P)
  have hf : ∀ d, facet (h.simplicialComplex.cut P) (cutPos x P) d = _ := H.facet_eq
  refine Subset.antisymm ?_ ?_
  · have key : ∀ c, closedSide (P := P) x s c ⊆
        cutComplement V x ∩ placedBand V x {r | |r| ≤ 1 / 4} := fun c => by
      refine iUnion₂_subset fun d hd y hy => ⟨?_, ?_⟩
      · rw [← placedSpace_cutPos hl hcount harc (P := P)]
        exact mem_iUnion.2 ⟨d, facet_subset_cellBody (Setoid.refl' _ _) hy⟩
      · obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
        simp only [mem_ofPred_eq, Equiv.symm_apply_apply] at hd
        rcases u with u | u | p <;> simp only [Pattern.OnSide] at hd
        obtain ⟨w, ⟨k, j, hj, hr⟩, he⟩ := facet_cutPos_beside hl hcount harc p hy
        exact mem_iUnion.2 ⟨_, w, ⟨k, j, hj, le_of_eq hr⟩, he⟩
    exact union_subset (key b) (key !b)
  rintro z ⟨hz, hband⟩
  rw [← IsLabelledNumbers.iUnion_cell] at hz
  obtain ⟨p, y, hy, rfl⟩ := mem_iUnion.1 hz
  change y ∈ cutBody (positionCuts p.2) at hy
  rw [← cutBody_fullCuts] at hy
  obtain ⟨t, w, hw, he⟩ := mem_iUnion.1 hband
  obtain ⟨-, -, h3, h4⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  obtain ⟨q, hq⟩ := exists_fullCuts_of_mem_flatBand
    (y := ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩) hy
    ((hl.mem_flatBand_iff h3 h4 (t := t) (u := p.1) (y := w)
      (y' := ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩) he).2 hw)
  -- a dart at a corner of that side
  obtain ⟨j, hj, -⟩ := (isSeparatedCuts_fullCuts hl.numbers p.2).exists_corner_isMaxOn
    (f := fun _ => 0) (fun _ _ _ => by simp) hy (S := {.inr q}) (by
      rintro i rfl
      exact hq)
  obtain ⟨u, hu, hue⟩ := H.exists_dart p j
  obtain ⟨j', hj', hsides, -⟩ := H.exists_triple u
  have hm : .inr q ∈ cutSides (fullCuts (cutCell x ((cutEquiv P).symm u)).2) j' := by
    refine by_contra fun hn => ((cutForm_cutPoint j' _).2 hn).ne' ?_
    rw [hj', hue, hu]
    exact (cutForm_cutPoint j _).1 (hj _ rfl)
  simp only [hsides, Finset.mem_insert, Finset.mem_singleton] at hm
  obtain ⟨v, hv, hvq⟩ : ∃ v, cutCell x ((cutEquiv P).symm v) = p ∧
      (.inr q : Fin 4 ⊕ (Fin 7 × Bool)) = cutDartSide x ((cutEquiv P).symm v) := by
    rcases hm with e | e | e
    · exact ⟨u, hu, e⟩
    · exact ⟨_, (H.cellOf_rot u).trans hu, e⟩
    · exact ⟨_, ((H.cellOf_rot _).trans (H.cellOf_rot u)).trans hu, e⟩
  have hzv : placeMap V p.1 y ∈ facet (h.simplicialComplex.cut P) (cutPos x P) v := by
    rw [hf, ← hvq, hv]
    exact ⟨y, ⟨hy, hq⟩, rfl⟩
  obtain ⟨c, rfl⟩ := (cutEquiv P).surjective v
  rw [Equiv.symm_apply_apply] at hvq
  rcases c with g | g | g <;> simp only [cutDartSide, reduceCtorEq] at hvq
  by_cases hb : (!s g) = b
  · exact .inl (mem_biUnion (by simpa [Pattern.OnSide] using hb) hzv)
  · refine .inr (mem_biUnion ?_ hzv)
    simp only [mem_ofPred_eq, Equiv.symm_apply_apply, Pattern.OnSide]
    revert hb
    cases s g <;> cases b <;> decide

include hx in
/-- **The faces over one side.** -/
theorem exists_faces_of_side (hlink : IsEdgeLinked V) (hs : P.IsCoorientation s) {m : ℕ}
    (F : Finset (Finset (Fin m))) {g : (Fin m → ℝ) → Fin N → ℝ}
    (hg : ContinuousOn g (⋃ f ∈ F, closedFace f))
    (hband : MapsTo g (⋃ f ∈ F, closedFace f)
      (cutComplement V x ∩ placedBand V x {r | |r| ≤ 1 / 4})) :
    ∃ F' ⊆ F, (⋃ f ∈ F', closedFace f) =
      (⋃ f ∈ F, closedFace f) ∩ g ⁻¹' closedSide (P := P) x s b := by
  classical
  have hdisj := disjoint_closedSide hx.1 hx.2.1 hx.2.2
    (fun p q ha hb hi => h.side_eq_of_labels hlink hs ha hb hi) hs
    (b := b) (c := !b) (by cases b <;> decide)
  have hcl : ∀ c, IsClosed (closedSide (P := P) x s c) := fun c =>
    (Set.toFinite _).isClosed_biUnion fun d _ => isCompact_facet.isClosed
  refine ⟨F.filter fun f => closedFace f ⊆ g ⁻¹' closedSide (P := P) x s b,
    Finset.filter_subset _ _, Subset.antisymm (iUnion₂_subset fun f hf => ?_) ?_⟩
  · obtain ⟨hfF, hfb⟩ := Finset.mem_filter.1 hf
    exact subset_inter (fun z hz => mem_biUnion hfF hz) hfb
  rintro z ⟨hz, hzb⟩
  obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 hz
  refine mem_biUnion (Finset.mem_filter.2 ⟨hf, fun a ha => ?_⟩) hzf
  have hsub : closedFace f ⊆ ⋃ f ∈ F, closedFace f := fun a ha => mem_biUnion hf ha
  have hconv : Convex ℝ (closedFace f) := fun a ha b hb p q hp hq hpq =>
    ⟨convex_stdSimplex ℝ _ ha.1 hb.1 hp hq hpq, fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
  by_contra hab
  have hcov : g '' closedFace f ⊆
      closedSide (P := P) x s b ∪ closedSide (P := P) x s (!b) := by
    rw [closedSide_union_eq hx s b]
    exact (hband.mono_left hsub).image_subset
  obtain ⟨w, -, h₁, h₂⟩ := isPreconnected_closed_iff.1
    (hconv.isPreconnected.image g (hg.mono hsub)) _ _ (hcl b) (hcl !b) hcov
    ⟨g z, mem_image_of_mem g hzf, hzb⟩
    ⟨g a, mem_image_of_mem g ha, (hcov (mem_image_of_mem g ha)).resolve_left hab⟩
  exact Set.disjoint_left.1 hdisj h₁ h₂

end LowDimensionalTopology.Tower
