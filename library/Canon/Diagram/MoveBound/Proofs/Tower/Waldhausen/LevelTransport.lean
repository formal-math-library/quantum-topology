/-
Moving the data of a level along homeomorphisms and to larger bounds.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Matched
import Canon.Lemmas.LowDimensionalTopology.Tower.CutLadder
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.IrreducibleSurgery
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CornerLabels
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex

/-!
# Transport of the data of a level

The height of a level does not change under homeomorphisms, and every datum of a level with a
bound keeps for every larger bound.  A subdivision is a homeomorphism of spaces, so a subdivided
target is again the target of a level.

## Main results

* `LowDimensionalTopology.Tower.HasLevelHeight.of_homeomorph`: the height is a topological invariant.
* `LowDimensionalTopology.Tower.IsSubdividedTarget.exists_homeomorph`: a subdivision as a homeomorphism.
* `LowDimensionalTopology.Tower.IsLevel.mono`: a level is a level for every larger bound.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3 Topology
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

section Height

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The number of stages is a topological invariant. -/
theorem HasStagesLE.of_homeomorph {j : ℕ} (h : HasStagesLE Y j) (e : Y ≃ₜ Z) :
    HasStagesLE Z j := by
  intro X g n hc
  have : Nonempty Z := ⟨(hc.isCutStage 0 n.zero_le).isConnected.nonempty.some⟩
  refine h _ _ n (hc.image e.symm.isEmbedding ?_)
  rw [e.symm.surjective.range_eq]
  exact fun f hf _ _ => ⟨f, hf, fun _ _ => mem_univ _, fun _ _ => rfl⟩

/-- **The height is a topological invariant.** -/
theorem HasLevelHeight.of_homeomorph {k : ℕ} (h : HasLevelHeight k Y) (e : Y ≃ₜ Z) :
    HasLevelHeight k Z := by
  obtain ⟨j, hj, h | ⟨h, hd⟩⟩ := h
  · exact ⟨j, hj.of_homeomorph e, Or.inl h⟩
  · refine ⟨j, hj.of_homeomorph e, Or.inr ⟨h, ?_⟩⟩
    have he : IsEmbedding ((univ : Set Y).domRestrict e) := e.isEmbedding.comp .subtypeVal
    have hr := discsRetreat_image he (subset_univ _) hd
    rwa [← edgeSet_image he, image_univ_of_surjective e.surjective] at hr

end Height

variable {s u : ℕ}

/-- A piece is a piece for every larger bound. -/
theorem IsPulledPiece.mono {dY : ℕ × List (List ℕ)} {X g d P f π}
    (h : IsPulledPiece s dY X g d P f π) (hsu : s ≤ u) : IsPulledPiece u dY X g d P f π :=
  { h with
    card_tetraList_le := h.card_tetraList_le.trans hsu
    card_label_le := h.card_label_le.trans hsu
    isPolyhedronWith := h.isPolyhedronWith.mono hsu
    pieces := h.pieces.mono hsu
    isWalkMap :=
      { h.isWalkMap with
        walk := fun a b hab => ⟨(h.isWalkMap.walk a b hab).1,
          (h.isWalkMap.walk a b hab).2.trans (by omega)⟩
        face := fun a b c habc => (h.isWalkMap.face a b c habc).mono hsu } }

/-- A matched piece is one for every larger bound. -/
theorem IsMatchedPiece.mono {dY : ℕ × List (List ℕ)} {X g d P f π}
    (h : IsMatchedPiece s dY X g d P f π) (hsu : s ≤ u) : IsMatchedPiece u dY X g d P f π :=
  ⟨h.toIsPulledPiece.mono hsu, h.vertex_frontier⟩

/-- A subdivision is one for every larger bound. -/
theorem IsSubdividedTarget.mono {dY d : ℕ × List (List ℕ)} {R}
    (h : IsSubdividedTarget s dY d R) (hsu : s ≤ u) : IsSubdividedTarget u dY d R :=
  { h with
    card_tetraList_le := h.card_tetraList_le.trans hsu
    card_label_le := h.card_label_le.trans hsu }

/-- The surface of a cut is one for every larger bound. -/
theorem IsTargetCut.mono {j : ℕ} {d : ℕ × List (List ℕ)} {V y}
    (h : IsTargetCut s j d V y) (hsu : s ≤ u) : IsTargetCut u j d V y :=
  { h with weight_le := fun t => (h.weight_le t).trans hsu }

/-- **A level is a level for every larger bound.** -/
theorem IsLevel.mono {k m : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
    {g g' : EuclideanSpace ℝ (Fin 3) → Fin m → ℝ} (h : IsLevel k s m X X' g g') (hsu : s ≤ u) :
    IsLevel k u m X X' g g' := by
  obtain ⟨dY, ε, g₀, g₀', hε, hY, hlen, hlab, hman, hirr, hemb, hk, hg, hg',
    ⟨d, P, f, π, hp⟩, ⟨d', P', f', π', hp'⟩⟩ := h
  exact ⟨dY, ε, g₀, g₀', hε, hY, hlen.trans hsu, hlab.trans hsu, hman, hirr, hemb, hk, hg, hg',
    ⟨d, P, f, π, hp.mono hsu⟩, ⟨d', P', f', π', hp'.mono hsu⟩⟩

/-- The boundary of the target lies in it, and a pulled map of the frontier goes there. -/
theorem IsPulledPiece.map_mem_space {dY : ℕ × List (List ℕ)} {X g d P f π}
    (h : IsPulledPiece s dY X g d P f π) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ frontier X) :
    g z ∈ tetrahedraSpace dY :=
  edgeSet_subset _ (h.bijOn.mapsTo hz)

/-- **A subdivision is a homeomorphism of the spaces.** -/
theorem IsSubdividedTarget.exists_homeomorph {dY d : ℕ × List (List ℕ)} {R}
    (h : IsSubdividedTarget s dY d R) : Nonempty (tetrahedraSpace d ≃ₜ tetrahedraSpace dY) := by
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  have hm : MapsTo R (tetrahedraSpace d) (tetrahedraSpace dY) :=
    fun x hx => h.image_eq ▸ mem_image_of_mem R hx
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (hm.restrict R _ _)
      ⟨(hm.restrict_inj).2 h.injOn, (hm.restrict_surjective_iff).2 h.image_eq.superset⟩)
    ((R.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)⟩

/-- **A homeomorphic space is the target of a level as well.** -/
theorem target_facts_of_homeomorph {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (hman : TopManifold.IsTopologicalManifold 3 Y)
    (hirr : Manifold3.IsIrreducible Y)
    (hemb : ∃ f : Y → EuclideanSpace ℝ (Fin 3), IsEmbedding f) :
    TopManifold.IsTopologicalManifold 3 Z ∧ Manifold3.IsIrreducible Z ∧
      ∃ f : Z → EuclideanSpace ℝ (Fin 3), IsEmbedding f := by
  have := hman.t2Space
  obtain ⟨f, hf⟩ := hemb
  exact ⟨hman.of_homeomorph e, hirr.transfer_homeomorph e, f ∘ e.symm,
    hf.comp e.symm.isEmbedding⟩

/-- The placed tetrahedra of a list fill its space. -/
theorem iUnion_placeMap_eq_space {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) :
    (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) = tetrahedraSpace d := by
  obtain ⟨V', hV', -, -, -, -, hplace⟩ := Haken.exists_cornerLabels hd
  have hVV : V = V' := funext fun t => funext fun b => Fin.ext ((hV t b).symm.trans (hV' t b))
  rw [hplace, ← hVV]
  ext z
  simp only [mem_iUnion, image_univ, Set.mem_range]
  exact ⟨fun ⟨t, y, hy, he⟩ => ⟨t, ⟨y, hy⟩, he⟩, fun ⟨t, y, hy⟩ => ⟨t, _, y.2, hy⟩⟩

/-- The tetrahedra of permuted corner labels fill the space of the list. -/
theorem iUnion_placeMap_eq_space_of_perm {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ t, ∃ π : Equiv.Perm (Fin 4), ∀ a,
      (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (π a)) :
    ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4) = tetrahedraSpace d := by
  obtain ⟨W, hW, -⟩ := Haken.exists_cornerLabels hd
  choose π hπ using hV
  rw [← iUnion_placeMap_eq_space hd hW]
  refine iUnion_congr fun t => ?_
  have hplace : ∀ w, placeMap V t w = placeMap W t (w ∘ (π t).symm) := fun w => by
    simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      comp_apply]
    refine Fintype.sum_equiv (π t) _ _ fun a => ?_
    rw [Equiv.symm_apply_apply, show V t a = W t (π t a) from Fin.ext ((hπ t a).trans (hW _ _))]
  have hmem : ∀ (σ : Equiv.Perm (Fin 4)) {w : Fin 4 → ℝ}, w ∈ stdSimplex ℝ (Fin 4) →
      w ∘ σ ∈ stdSimplex ℝ (Fin 4) := fun σ w hw =>
    ⟨fun i => hw.1 _, (Equiv.sum_comp σ w).trans hw.2⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hmem _ hw, (hplace w).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w ∘ π t, hmem _ hw, by simp [hplace, comp_assoc]⟩

/-- What the open bands leave lies in the space of the list. -/
theorem cutComplement_subset_space {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (x : Fin (tetraList d).length × Fin 10 → ℕ) : cutComplement V x ⊆ tetrahedraSpace d := by
  rw [← iUnion_placeMap_eq_space hd hV]
  exact iUnion_mono fun t => by
    rintro _ ⟨y, -, rfl⟩
    exact mem_image_of_mem _ y.2

end LowDimensionalTopology.Tower
