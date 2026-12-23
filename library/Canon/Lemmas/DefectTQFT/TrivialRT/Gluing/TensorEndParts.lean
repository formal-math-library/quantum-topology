/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT
import Canon.Lemmas.DefectTQFT.Bord.Disjoint
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Parts

/-!
# Colourings and markings of a disjoint union

Markings of two surfaces give one of their disjoint union, and its colourings are pairs of
colourings of the parts.

## Main results

* `DefectTQFT.isPartAlong_tensor_left`, `DefectTQFT.isPartAlong_tensor_right`: the parts.
* `DefectTQFT.exists_restrictsToParts`: colourings and markings of a disjoint union are pairs.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] (M M' : DefectObj (trivialRTData k))

/-- The first part of a disjoint union of surfaces. -/
theorem isPartAlong_tensor_left : IsPartAlong M.complex (M.tensor M').complex (2 * ·) := by
  have hinj : Set.InjOn (2 * ·) M.complex.vertices := injOn_two_mul _
  have hsub : Sub (M.complex.map (2 * ·)) (M.tensor M').complex := Sub.union_left _ _
  refine ⟨hinj, fun s hs => ?_, fun s hs => ?_, fun s hs v hv hvs => ?_⟩
  · rw [hsub.label_eq _ ((mem_faces_map hinj).2 ⟨s, hs, rfl⟩),
      label_map_image hinj (subset_vertexFinset hs)]
  · rw [hsub.orient_eq _ (orient_map_image hinj hs).1, (orient_map_image hinj hs).2]
  · rcases (faces_union _ _).subset hs with h | h
    · exact exists_of_mem_faces_map h
    · obtain ⟨t, -, rfl⟩ := exists_of_mem_faces_map h
      obtain ⟨w, -, hw⟩ := mem_image.1 hvs
      omega

/-- The second part of a disjoint union of surfaces. -/
theorem isPartAlong_tensor_right :
    IsPartAlong M'.complex (M.tensor M').complex (2 * · + 1) := by
  have hinj : Set.InjOn (2 * · + 1) M'.complex.vertices := injOn_two_mul_add_one _
  have hsub : Sub (M'.complex.map (2 * · + 1)) (M.tensor M').complex :=
    Sub.union_right_of_disjoint (disjoint_map_two _ _)
  refine ⟨hinj, fun s hs => ?_, fun s hs => ?_, fun s hs v hv hvs => ?_⟩
  · rw [hsub.label_eq _ ((mem_faces_map hinj).2 ⟨s, hs, rfl⟩),
      label_map_image hinj (subset_vertexFinset hs)]
  · rw [hsub.orient_eq _ (orient_map_image hinj hs).1, (orient_map_image hinj hs).2]
  · rcases (faces_union _ _).subset hs with h | h
    · obtain ⟨t, -, rfl⟩ := exists_of_mem_faces_map h
      obtain ⟨w, -, hw⟩ := mem_image.1 hvs
      omega
    · exact exists_of_mem_faces_map h

variable {M M'}

/-- Every simplex of a disjoint union lies over one of the two parts. -/
theorem exists_vertex_of_tensor {s : Finset ℕ} (hs : s ∈ (M.tensor M').complex.faces) :
    (∃ v ∈ M.complex.vertices, 2 * v ∈ s) ∨ ∃ v ∈ M'.complex.vertices, 2 * v + 1 ∈ s := by
  rcases (faces_union _ _).subset hs with h | h <;>
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map h <;>
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces ht
  · exact .inl ⟨v, mem_vertices_of_mem ht hv, mem_image_of_mem _ hv⟩
  · exact .inr ⟨v, mem_vertices_of_mem ht hv, mem_image_of_mem _ hv⟩

/-- The edges of a disjoint union are those of its parts. -/
theorem surfaceCell_tensor_bijective : Function.Bijective
    (Sum.elim (isPartAlong_tensor_left M M').surfaceCell
      (isPartAlong_tensor_right M M').surfaceCell) := by
  refine ⟨Function.Injective.sumElim (isPartAlong_tensor_left M M').surfaceCell_injective
    (isPartAlong_tensor_right M M').surfaceCell_injective fun a b he => ?_, fun t => ?_⟩
  · obtain ⟨v, hv⟩ := nonempty_of_mem_faces a.mem_faces
    have he' : a.cell.image (2 * ·) = b.cell.image (2 * · + 1) :=
      congrArg (fun t : SurfaceCell (M.tensor M').complex => t.cell) he
    have h' : 2 * v ∈ b.cell.image (2 * · + 1) := he' ▸ mem_image_of_mem (2 * ·) hv
    obtain ⟨w, -, hw⟩ := mem_image.1 h'
    omega
  · rcases exists_vertex_of_tensor t.mem_faces with ⟨v, hv, hvt⟩ | ⟨v, hv, hvt⟩
    · obtain ⟨t₀, rfl⟩ := (isPartAlong_tensor_left M M').exists_surfaceCell t hv hvt
      exact ⟨.inl t₀, rfl⟩
    · obtain ⟨t₀, rfl⟩ := (isPartAlong_tensor_right M M').exists_surfaceCell t hv hvt
      exact ⟨.inr t₀, rfl⟩

/-- The points of a disjoint union are those of its parts. -/
theorem lineCell_tensor_bijective : Function.Bijective
    (Sum.elim (isPartAlong_tensor_left M M').lineCell
      (isPartAlong_tensor_right M M').lineCell) := by
  refine ⟨Function.Injective.sumElim (isPartAlong_tensor_left M M').lineCell_injective
    (isPartAlong_tensor_right M M').lineCell_injective fun a b he => ?_, fun p => ?_⟩
  · obtain ⟨v, hv⟩ := nonempty_of_mem_faces a.mem_faces
    have he' : a.cell.image (2 * ·) = b.cell.image (2 * · + 1) :=
      congrArg (fun p : LineCell (M.tensor M').complex => p.cell) he
    have h' : 2 * v ∈ b.cell.image (2 * · + 1) := he' ▸ mem_image_of_mem (2 * ·) hv
    obtain ⟨w, -, hw⟩ := mem_image.1 h'
    omega
  · rcases exists_vertex_of_tensor p.mem_faces with ⟨v, hv, hvp⟩ | ⟨v, hv, hvp⟩
    · obtain ⟨p₀, rfl⟩ := (isPartAlong_tensor_left M M').exists_lineCell p hv hvp
      exact ⟨.inl p₀, rfl⟩
    · obtain ⟨p₀, rfl⟩ := (isPartAlong_tensor_right M M').exists_lineCell p hv hvp
      exact ⟨.inr p₀, rfl⟩

/-- Colourings and markings of a disjoint union are pairs. -/
theorem exists_restrictsToParts (μ : ObjectMarking M.complex) (μ' : ObjectMarking M'.complex) :
    ∃ (ρ : ObjectMarking (M.tensor M').complex)
      (e : ObjectColouring M.complex × ObjectColouring M'.complex ≃
        ObjectColouring (M.tensor M').complex),
      ∀ a b c, RestrictsToParts M M' μ μ' ρ a b c ↔ e (a, b) = c := by
  have hA := isPartAlong_tensor_left M M'
  have hB := isPartAlong_tensor_right M M'
  let σ := Equiv.ofBijective _ (surfaceCell_tensor_bijective (M := M) (M' := M'))
  let τ := Equiv.ofBijective _ (lineCell_tensor_bijective (M := M) (M' := M'))
  let ρ : ObjectMarking (M.tensor M').complex :=
    Equiv.piCongrLeft (fun p => Marking p) τ
      (Sum.rec (fun p => hA.markingMap (μ p)) fun p => hB.markingMap (μ' p))
  have hρA : ∀ p, ρ (hA.lineCell p) = hA.markingMap (μ p) := fun p =>
    Equiv.piCongrLeft_apply_apply (fun p => Marking p) τ _ (.inl p)
  have hρB : ∀ p, ρ (hB.lineCell p) = hB.markingMap (μ' p) := fun p =>
    Equiv.piCongrLeft_apply_apply (fun p => Marking p) τ _ (.inr p)
  let eS : (∀ s : SurfaceCell M.complex, Fin s.label.rank) ×
      (∀ s : SurfaceCell M'.complex, Fin s.label.rank) ≃
      ∀ s : SurfaceCell (M.tensor M').complex, Fin s.label.rank :=
    (Equiv.sumPiEquivProdPi fun i => Fin (σ i).label.rank).symm.trans
      (Equiv.piCongrLeft (fun s : SurfaceCell (M.tensor M').complex => Fin s.label.rank) σ)
  let eL : (∀ p : LineCell M.complex, Fin p.label.rank) ×
      (∀ p : LineCell M'.complex, Fin p.label.rank) ≃
      ∀ p : LineCell (M.tensor M').complex, Fin p.label.rank :=
    (Equiv.sumPiEquivProdPi fun i => Fin (τ i).label.rank).symm.trans
      (Equiv.piCongrLeft (fun p : LineCell (M.tensor M').complex => Fin p.label.rank) τ)
  have hS : ∀ x i, eS x (σ i) = (Equiv.sumPiEquivProdPi fun i => Fin (σ i).label.rank).symm x i :=
    fun x i => Equiv.piCongrLeft_apply_apply
      (fun s : SurfaceCell (M.tensor M').complex => Fin s.label.rank) σ _ i
  have hL : ∀ x i, eL x (τ i) = (Equiv.sumPiEquivProdPi fun i => Fin (τ i).label.rank).symm x i :=
    fun x i => Equiv.piCongrLeft_apply_apply
      (fun p : LineCell (M.tensor M').complex => Fin p.label.rank) τ _ i
  refine ⟨ρ, (Equiv.prodProdProdComm _ _ _ _).trans (eS.prodCongr eL), fun a b c => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · refine Prod.ext (funext fun s => Fin.ext ?_) (funext fun p => Fin.ext ?_)
    · obtain ⟨i, rfl⟩ := σ.surjective s
      change (eS (a.1, b.1) (σ i) : ℕ) = _
      rw [hS]
      rcases i with i | i
      · exact (h.1.1 i (σ (.inl i)) rfl).symm
      · exact (h.2.1 i (σ (.inr i)) rfl).symm
    · obtain ⟨i, rfl⟩ := τ.surjective p
      change (eL (a.2, b.2) (τ i) : ℕ) = _
      rw [hL]
      rcases i with i | i
      · exact (h.1.2 i (τ (.inl i)) rfl).1.symm
      · exact (h.2.2 i (τ (.inr i)) rfl).1.symm
  · subst h
    refine ⟨⟨fun s s' he => ?_, fun p p' he => ?_⟩, ⟨fun s s' he => ?_, fun p p' he => ?_⟩⟩
    · obtain rfl : s' = σ (.inl s) := SurfaceCell.ext_cell he
      exact congrArg Fin.val (hS (a.1, b.1) (.inl s))
    · obtain rfl : p' = hA.lineCell p := LineCell.ext_cell he
      refine ⟨congrArg Fin.val (hL (a.2, b.2) (.inl p)), fun t t' ht => ?_⟩
      rw [hρA p, hA.number_markingMap (μ p) t t' ht]
    · obtain rfl : s' = σ (.inr s) := SurfaceCell.ext_cell he
      exact congrArg Fin.val (hS (a.1, b.1) (.inr s))
    · obtain rfl : p' = hB.lineCell p := LineCell.ext_cell he
      refine ⟨congrArg Fin.val (hL (a.2, b.2) (.inr p)), fun t t' ht => ?_⟩
      rw [hρB p, hB.number_markingMap (μ' p) t t' ht]

end DefectTQFT

end
