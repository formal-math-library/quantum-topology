/-
The trace of a surgery is orientable.
-/
import Canon.FurtherTheorems.TuraevShadow.Proofs.AttachOrientation
import Canon.FurtherTheorems.TuraevShadow.Proofs.TraceCollapse

/-!
# The orientation of the trace of a surgery

The ball with handles of index two is orientable, since the attaching regions are connected.

## Main results

* `FurtherTheorems.ShadowExistence.hasOrientation_trace`
-/

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends HandleCalculus PLBlob
  PLTopology

noncomputable section

namespace FurtherTheorems.ShadowExistence

/-- The attaching region of a handle of index two is connected. -/
theorem isPreconnected_attachingRegion : IsPreconnected (attachingRegion 4 2) := by
  have h1 : IsPreconnected (sphere (0 : Fin 2 → ℝ) 1) :=
    isPreconnected_sphere (by rw [rank_fun']; norm_num) 0 1
  have h2 : IsPreconnected (Icc (-1 : Fin 2 → ℝ) 1) := (convex_Icc _ _).isPreconnected
  have hs : ∀ q : Fin 2 → ℝ, q ∈ sphere (0 : Fin 2 → ℝ) 1 ↔
      q ∈ Icc (-1 : Fin 2 → ℝ) 1 ∧ ∃ i, |q i| = 1 := fun q => by
    rw [mem_sphere_zero_iff_norm, ← mem_boundarySet_cube_iff_norm, mem_boundarySet_cube_iff]
  convert (h1.prod h2).image (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => ![q.1 0, q.1 1, q.2 0, q.2 1])
    (by fun_prop) using 1
  ext p
  simp only [attachingRegion, mem_image, mem_prod, hs, Prod.exists, mem_ofPred_eq, mem_Icc,
    Pi.le_def, Fin.forall_fin_succ, Fin.exists_fin_succ]
  constructor
  · intro h
    refine ⟨![p 0, p 1], ![p 2, p 3], ?_, ?_⟩
    · simp at h ⊢
      tauto
    · ext i
      fin_cases i <;> rfl
  · rintro ⟨q, r, h, rfl⟩
    simp at h ⊢
    tauto

variable {N m : ℕ} {Q : Set ((Fin N → ℝ) × (Fin 5 → ℝ))}

/-- **The ball with the handles is orientable.** -/
theorem hasOrientation_trace (hQp : IsCompactPolyhedron Q)
    (hQ : ∀ z, (0, z) ∈ Q → z ∈ prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion))
    (e : ↥(Q ∪ Prod.mk 0 '' prodSet (heights m) (attachingRegion 4 2)) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    HasOrientation (ballPart m Q ∪ handlePart N m) := by
  classical
  have hSp : IsCompactPolyhedron (spherePart m Q) := isCompactPolyhedron_spherePart hQp
  have hemb : Topology.IsEmbedding (levelMap N) :=
    Function.LeftInverse.isEmbedding (f := ContinuousLinearMap.snd ℝ ℝ _) snd_levelMap
      (by fun_prop) (by fun_prop)
  obtain ⟨f, hf, -⟩ := exists_coneChart hSp ((hemb.homeomorphImage _).symm.trans e)
    (isRadialBase_spherePart Q)
  obtain ⟨hBp, hB, hBb⟩ := isLocallyCube_coneOver hSp
    ((hemb.homeomorphImage _).symm.trans e) (isRadialBase_spherePart Q)
  have hinter : ∀ i : Fin m, ballPart m Q ∩ handleEmbedding N i '' Icc (-1) 1 =
      handleEmbedding N i '' attachingRegion 4 2 := fun i => by
    have h := ballPart_inter_handlePart (m := m) hQ
    rw [handlePart, image_prodSet_heights, image_prodSet_heights] at h
    ext x
    constructor
    · rintro ⟨hx, hxi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h.subset ⟨hx, mem_iUnion.2 ⟨i, hxi⟩⟩)
      obtain rfl : i = j := by
        by_contra hij
        exact (disjoint_handleEmbedding hij _ _).notMem_of_mem_left hxi hj
      exact hj
    · exact fun hx => ⟨(h.superset (mem_iUnion.2 ⟨i, hx⟩)).1, image_mono (fun _ h => h.1) hx⟩
  have hcoord := fun i : Fin m => handleCoord_handleEmbedding N i
  rw [handlePart, image_prodSet_heights]
  refine hasOrientation_attach (hasOrientation_of_bijOn hBp hf) (fun i => ?_) hB
    (fun i => isLocallyCube_image (hcoord i) fun _ _ => isLocallyCube_Icc _)
    (fun i j hij => disjoint_handleEmbedding hij _ _) (fun i => ?_) (fun i => ?_)
    fun i => subset_inter ?_ ?_
  · obtain ⟨K, hK, h⟩ := isCompactPolyhedron_Icc (-1 : Fin 4 → ℝ) 1
    exact hasOrientation_image (hcoord i) ⟨K, hK, h, ⟨euclideanOrientation K⟩⟩
  · rw [hinter]
    exact isLocallyCube_image (hcoord i) fun _ => isLocallyCube_attachingRegion
  · rw [hinter]
    exact isPreconnected_attachingRegion.image _ (handleEmbedding N i).continuous.continuousOn
  · rw [hinter]
    refine Subset.trans ?_ hBb.superset
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(0, Fin.cons ((i : ℕ) : ℝ) x), .inr ⟨Fin.cons ((i : ℕ) : ℝ) x, ⟨⟨i, rfl⟩, hx⟩, rfl⟩, rfl⟩
  · rw [hinter, boundarySet_image (hcoord i), boundarySet_cube]
    exact image_mono subset_union_left

end FurtherTheorems.ShadowExistence
