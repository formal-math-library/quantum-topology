/-
The rim of placed flat discs on the frontier of a triangulated piece of space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex
import Canon.Manifold3.SphereRecognition

/-!
# The rim of flat discs

In a piece of space triangulated by a linear map the frontier is a union of faces.  The part of
placed flat discs on it is cut from these faces by the planes of the discs, so it is a polyhedron
with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.isPolyhedronWith_frontier_inter_placedDiscs`: **the rim is a polyhedron.**

This file contains auxiliary lemmas only.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The face of the standard simplex on some corners is the hull of four of them. -/
theorem exists_face_corners {S : Finset (Fin 4)} (hS : S.Nonempty) :
    ∃ Q : Fin 4 → Fin 4 → ℝ,
      convexHull ℝ (range Q) = {y | y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ b ∉ S, y b = 0} := by
  obtain ⟨a, ha⟩ := hS
  refine ⟨fun b => if b ∈ S then Pi.single b 1 else Pi.single a 1,
    subset_antisymm (convexHull_min ?_ ?_) ?_⟩
  · rintro _ ⟨b, rfl⟩
    simp only
    split_ifs with hb
    · exact ⟨single_mem_stdSimplex ℝ b,
        fun c hc => Pi.single_eq_of_ne (fun h => hc (by rwa [h])) 1⟩
    · exact ⟨single_mem_stdSimplex ℝ a,
        fun c hc => Pi.single_eq_of_ne (fun h => hc (by rwa [h])) 1⟩
  · intro p hp q hq r s hr hs hrs
    exact ⟨convex_stdSimplex ℝ _ hp.1 hq.1 hr hs hrs, fun b hb => by simp [hp.2 b hb, hq.2 b hb]⟩
  · rintro y ⟨hy, hout⟩
    have hsum : ∑ b ∈ S, y b • (Pi.single b 1 : Fin 4 → ℝ) = y := by
      conv_rhs => rw [pi_eq_sum_univ' y]
      exact Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by simp [hout b hb]
    have hone : ∑ b ∈ S, y b = 1 := by
      rw [← hy.2]
      exact Finset.sum_subset (Finset.subset_univ S) fun b _ hb => hout b hb
    rw [← hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun b _ => hy.1 b) hone
      fun b hb => subset_convexHull ℝ _ ⟨b, if_pos hb⟩

/-- **The rim of the flat discs.**  The part of the placed discs on the frontier of a triangulated
piece is a polyhedron of boundedly many pieces. -/
theorem isPolyhedronWith_frontier_inter_placedDiscs {d : ℕ × List (List ℕ)}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ} {w : ℕ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Space3} {X : Set Space3} (hw : ∀ i, x i ≤ w)
    (hspace : tetrahedraSpace d = ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4))
    (hfront : ∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d,
      (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X) :
    IsPolyhedronWith ((tetraList d).length * (112 * (w * (6 + 128 * 200 ^ 12 + 2) ^ 12)))
      (frontier X ∩ P '' placedBand V x {0}) := by
  classical
  let good : Fin (tetraList d).length → Finset (Finset (Fin 4)) := fun t =>
    Finset.univ.filter fun S =>
    S.Nonempty ∧ ∀ y ∈ stdSimplex ℝ (Fin 4), (∀ b ∉ S, y b = 0) →
      P (placeMap V t y) ∈ frontier X
  let piece : Fin (tetraList d).length → Fin 7 → ℕ → Finset (Fin 4) → Set Space3 :=
    fun t k j S =>
    (fun y => P (placeMap V t y)) '' ({y | y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ b ∉ S, y b = 0} ∩
      {y | discLevel x t k y - (j + 1) = 0})
  have hcell : ∀ (t : Fin (tetraList d).length) (k : Fin 7) (j : ℕ), ∀ S ∈ good t,
      IsPolyhedronWith ((6 + 128 * 200 ^ 12 + 2) ^ 12) (piece t k j S) := fun t k j S hS => by
    obtain ⟨Q, hQ⟩ := exists_face_corners (Finset.mem_filter.1 hS).2.1
    let f : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ :=
      (∑ b, (LinearMap.proj b).smulRight (discWeight x t k b)).toAffineMap -
        AffineMap.const ℝ _ ((j : ℝ) + 1)
    have hset : {y : Fin 4 → ℝ | discLevel x t k y - (j + 1) = 0} = {y | f y = 0} := by
      ext y
      simp [f, discLevel_eq_sum]
    simp only [piece, hset, ← hQ]
    refine (HasPiecesOn.isPolyhedronWith_image_slice Q f
      (hasPiecesOn_affine (P.comp (placeMap V t)).toAffineMap _)
      (P.comp (placeMap V t)).continuous_of_finiteDimensional.continuousOn).mono (le_of_eq ?_)
    norm_num
  have hset : frontier X ∩ P '' placedBand V x {0} =
      ⋃ t ∈ (Finset.univ : Finset (Fin (tetraList d).length)),
      ⋃ k ∈ (Finset.univ : Finset (Fin 7)),
        ⋃ j ∈ Finset.range (x (t, k.castLE (by norm_num))), ⋃ S ∈ good t, piece t k j S := by
    ext a
    simp only [mem_iUnion, Finset.mem_univ, Finset.mem_range, exists_true_left, mem_inter_iff,
      piece, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨ha, v, hv, rfl⟩
      obtain ⟨t, y, ⟨k, j, hj, hy⟩, rfl⟩ := mem_iUnion.1 hv
      obtain ⟨b, hb⟩ : ∃ b, (y : Fin 4 → ℝ) b ≠ 0 := by
        by_contra h
        push Not at h
        exact zero_ne_one' ℝ ((Finset.sum_eq_zero fun b _ => h b).symm.trans y.2.2)
      refine ⟨t, k, j, hj, Finset.univ.filter fun b => (y : Fin 4 → ℝ) b ≠ 0,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩,
          fun z hz hout => ?_⟩,
        y, ⟨⟨y.2, fun c hc => not_not.1 fun h =>
          hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩, hy⟩, rfl⟩
      have hmem : ∀ z ∈ stdSimplex ℝ (Fin 4), placeMap V t z ∈ tetrahedraSpace d :=
        fun z hz => hspace ▸ mem_iUnion.2 ⟨t, z, hz, rfl⟩
      refine hfront _ (hmem _ y.2) _ (hmem z hz) (fun i hi => ?_) ha
      simp only [placeMap, LinearMap.coe_sum, LinearMap.coe_smulRight, Finset.sum_apply,
        LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (y.2.1 c)
        ((Pi.single_nonneg.2 (zero_le_one' ℝ) : (0 : Fin (d.1 + 1) → ℝ) ≤ Pi.single (V t c) 1)
          i)).1 hi
      refine Finset.sum_eq_zero fun c hc => ?_
      rcases mul_eq_zero.1 (h0 c hc) with h | h
      · rw [hout c fun h' => (Finset.mem_filter.1 h').2 h, zero_mul]
      · rw [h, mul_zero]
    · rintro ⟨t, k, j, hj, S, hS, y, ⟨⟨hy, hout⟩, hy0⟩, rfl⟩
      exact ⟨(Finset.mem_filter.1 hS).2.2 y hy hout, _,
        mem_iUnion.2 ⟨t, ⟨y, hy⟩, ⟨k, j, hj, hy0⟩, rfl⟩, rfl⟩
  rw [hset]
  refine (IsPolyhedronWith.biUnion_finset _ fun t _ => IsPolyhedronWith.biUnion_finset _
    fun k _ => (IsPolyhedronWith.biUnion_finset _ fun j _ =>
      (IsPolyhedronWith.biUnion_finset _ (hcell t k j)).mono
        (Nat.mul_le_mul_right _ (show (good t).card ≤ 16 from
          (Finset.card_le_univ _).trans (by simp)))).mono
      (Nat.mul_le_mul_right _ ((Finset.card_range _).trans_le (hw _)))).mono (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_fin]
  ring

end LowDimensionalTopology.Tower
