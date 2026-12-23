/-
The local moves of smooth diagrams are the local moves of their images.
-/
import Canon.Bridge.Proofs.MarkedSkein.ResolutionShape
import Canon.Bridge.Proofs.MarkedSkein.UnionTransverse
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore

/-!
# The relations of the classical skein algebra on images

A resolution, the removal of a loop that bounds a disc and a monogon at a marked point of smooth
diagrams give the same moves of the images as topological curve diagrams.

## Main results

* `Canon.MarkedSurface.CurveDiagram.IsResolution.image_isResolution`;
* `Canon.MarkedSurface.CurveDiagram.IsLoopRemoval.exists_image_isLoopRemoval`;
* `Canon.MarkedSurface.CurveDiagram.HasMonogon.image_hasMonogon`.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A planar window is an open embedding. -/
lemma IsPlanarWindow.isOpenEmbedding {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : IsPlanarWindow S φ) : IsOpenEmbedding φ :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap hφ.1.continuous hφ.2.1 hφ.isOpenMap

/-- The closed disc is the union of its circle and its open disc. -/
lemma image_univ_eq_circle_union {X : Type*} (f : closedBall (0 : ℂ) 1 → X) :
    range f = f '' {z | ‖(z : ℂ)‖ = 1} ∪ f '' {z | ‖(z : ℂ)‖ < 1} := by
  rw [← image_union, ← image_univ]
  congr 1
  refine (eq_univ_of_forall fun z => ?_).symm
  exact (mem_closedBall_zero_iff.1 z.2).lt_or_eq.symm

namespace CurveDiagram

variable {D D' DA DB : CurveDiagram S}

/-- A resolution of diagrams is a resolution of their points. -/
theorem IsResolution.image_isResolution {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (h : IsResolution φ D DA DB) : _root_.MarkedSurface.IsResolution (S.marked : Set S.carrier)
      D.image (φ 0) DB.image DA.image := by
  obtain ⟨hφ, hD, hA, hB, hA', hB'⟩ := h
  obtain ⟨G, hG0, hGc, hG1, hG2, hsq⟩ := exists_resolutionShape_homeomorph
  set P := hφ.isOpenEmbedding.toOpenPartialHomeomorph φ
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ modelSquare := fun i => by simp
  set e := (P.restrOpen modelSquare isOpen_modelSquare).symm.transHomeomorph G
  have hPs : P.source = univ := hφ.isOpenEmbedding.toOpenPartialHomeomorph_source φ
  have hsrc : e.source = φ '' modelSquare := by
    show (P.restrOpen modelSquare isOpen_modelSquare).target = _
    rw [← (P.restrOpen modelSquare isOpen_modelSquare).image_source_eq_target]
    show P '' (P.source ∩ modelSquare) = _
    rw [hPs, univ_inter]
    rfl
  have happ : ∀ z, P.symm (φ z) = z := fun z =>
    P.left_inv (show z ∈ P.source by rw [hPs]; trivial)
  have he : ∀ z, e (φ z) = G z := fun z => congrArg G (happ z)
  have htar : G '' modelSquare ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    rw [← he z]
    exact e.map_source (hsrc ▸ mem_image_of_mem φ hz)
  have key : ∀ {K : Set S.carrier} {shape : Set (EuclideanSpace ℝ (Fin 2))} {A : Set ℂ},
      K ∩ φ '' modelSquare = φ '' (shape ∩ modelSquare) → (∀ p, G p ∈ A ↔ p ∈ shape) →
      e '' (K ∩ e.source) = A ∩ e.target := by
    intro K shape A hK hA
    rw [_root_.MarkedSurface.image_inter_source_eq_iff]
    intro y hy
    rw [hsrc] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [he, hA]
    constructor
    · intro hyK
      obtain ⟨z', hz', e'⟩ := hK.subset ⟨hyK, mem_image_of_mem φ hz⟩
      exact hφ.2.1 e' ▸ hz'.1
    · intro hzs
      exact (hK.superset (mem_image_of_mem φ ⟨hzs, hz⟩)).1
  refine ⟨e, hsrc ▸ mem_image_of_mem φ h0, by rw [he, hG0], hsq.trans htar, ?_,
    key hD hGc, key hB hG1, key hA hG2, by rw [hsrc]; exact hB', by rw [hsrc]; exact hA'⟩
  rintro x ⟨hx, hxM⟩
  rw [hsrc] at hx
  obtain ⟨z, -, rfl⟩ := hx
  exact absurd hxM (hφ.2.2 z).2.1

/-- Removing a loop that bounds a disc is such a removal of the points. -/
theorem IsLoopRemoval.exists_image_isLoopRemoval {k : ℕ} (h : IsLoopRemoval k D D') :
    ∃ P : Set S.carrier, P.ncard = k ∧ P.Finite ∧
      _root_.MarkedSurface.IsLoopRemoval (S.marked : Set S.carrier) D.image D'.image P := by
  obtain ⟨f, hf, hsub, hC, hdisj, hcard, hD'⟩ := h
  have hM : range f ∩ (S.marked : Set S.carrier) =
      f '' {z | ‖(z : ℂ)‖ < 1} ∩ (S.marked : Set S.carrier) := by
    rw [image_univ_eq_circle_union f, union_inter_distrib_right]
    refine union_eq_right.2 fun x hx => absurd hx.2 (hC x hx.1).2
  refine ⟨range f ∩ (S.marked : Set S.carrier), by rw [hM, hcard],
    S.marked.finite_toSet.inter_of_right _, range f, _, ⟨f, hf, rfl, rfl⟩, ?_, ?_, rfl, ?_⟩
  · rw [hD', sdiff_union_of_subset hsub]
  · refine eq_empty_of_forall_notMem fun x ⟨hx, hxD⟩ => ?_
    rw [hD'] at hxD
    rw [image_univ_eq_circle_union f] at hx
    exact hx.elim hxD.2 fun hx => disjoint_left.1 hdisj hx hxD.1
  · exact eq_empty_of_forall_notMem fun x hx => (hC x hx.2).2 hx.1.2

/-- A monogon of a diagram is a monogon of its points. -/
theorem HasMonogon.image_hasMonogon (h : D.HasMonogon) :
    _root_.MarkedSurface.HasMonogon (S.marked : Set S.carrier) D.image := by
  obtain ⟨i, hi, h01, hoth, f, hf, hCi, hdisj⟩ := h
  have h0 : D.curve i 0 ∈ S.marked := by
    have := (D.isTransverse.2.2.2.1 i hi false).1
    rwa [endParam, cond_false] at this
  have hp : D.curve i 0 ∈ D.component i :=
    mem_image_of_mem _ (by rw [hi]; exact left_mem_Icc.2 zero_le_one)
  have hmark : ∀ x ∈ D.component i, x ∈ S.marked → x = D.curve i 0 := by
    rintro _ ⟨t, ht, rfl⟩ hxM
    obtain ⟨-, b, rfl⟩ := (D.isTransverse.mem_marked_iff ht).1 hxM
    cases b
    · rfl
    · exact h01.symm
  refine ⟨range f, D.component i, ⋃ j ∈ ({i}ᶜ : Set (Fin D.numCurves)), D.component j,
    D.curve i 0, ⟨f, hf, rfl, hCi⟩, ?_, ?_, ?_, ?_, hp⟩
  · refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => ?_
    have : D.component j = D.curve j '' Icc 0 1 := by
      refine Subset.antisymm ?_ (image_mono (D.Icc_subset_paramDomain j))
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨k, hk, hmem⟩ := D.exists_shift_mem_Icc ht
      exact ⟨_, hmem, D.curve_add_of_isShift hk t⟩
    rw [this]
    exact (isCompact_Icc.image_of_continuousOn
      ((D.isTransverse.continuousOn j).mono (D.Icc_subset_paramDomain j))).isClosed
  · refine Subset.antisymm (iUnion_subset fun j => ?_)
      (union_subset (iUnion₂_subset fun j _ => subset_iUnion D.component j)
        (subset_iUnion D.component i))
    rcases eq_or_ne j i with rfl | hj
    · exact subset_union_right
    · exact (subset_biUnion_of_mem (u := D.component) (show j ∈ ({i}ᶜ : Set _) from hj)).trans
        subset_union_left
  · rintro x ⟨hx, hxK⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxK
    rw [image_univ_eq_circle_union f] at hx
    rcases hx with hx | hx
    · rw [hCi] at hx
      by_cases hxM : x ∈ S.marked
      · exact hmark x hx hxM
      · exact absurd ⟨hx, hxM⟩ (disjoint_left.1 (hoth j hj) hxj)
    · exact absurd (.inl (mem_iUnion.2 ⟨j, hxj⟩)) (disjoint_left.1 hdisj hx)
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, h0⟩)
    · rintro x ⟨hx, hxM⟩
      rw [image_univ_eq_circle_union f] at hx
      rcases hx with hx | hx
      · exact hmark x (hCi ▸ hx) hxM
      · exact absurd (.inr hxM) (disjoint_left.1 hdisj hx)
    · rw [← hCi] at hp
      exact image_subset_range _ _ hp

end CurveDiagram

end Canon.MarkedSurface
