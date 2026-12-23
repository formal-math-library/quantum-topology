/-
Finitely many tetrahedra as a geometric complex.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellMaps
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization

/-!
# Finite parts of a polyhedron

Finitely many simplices on any vertices form a finite geometric complex in the space of the
weights on their vertices.

## Main results

* `EquivariantSphere.exists_modelComplex`
* `EquivariantSphere.support_of_mem_vectorSpan`: the directions of a simplex.
-/

open Set Function Topology Canon
open Geometry (SimplicialComplex)

noncomputable section

namespace EquivariantSphere

variable {V : Type*}

/-- Finitely many simplices are a geometric complex on the unit vectors. -/
theorem exists_modelComplex {T₀ : Set (Finset V)} (hT₀ : T₀.Finite) :
    ∃ (N : ℕ) (e : Fin N ↪ V) (K : SimplicialComplex ℝ (Fin N → ℝ)), K.faces.Finite ∧
      (∀ t ∈ K.faces, ∃ s ∈ T₀, ∀ w ∈ convexHull ℝ (t : Set (Fin N → ℝ)),
        extend e w 0 ∈ cell s) ∧
      ∀ s ∈ T₀, ∀ p ∈ cell s, ∃ w ∈ K.space, extend e w 0 = p := by
  classical
  let U : Finset V := hT₀.toFinset.biUnion id
  let e : Fin U.card ↪ V := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : ∀ s ∈ T₀, ∀ v ∈ s, ∃ i, e i = v := fun s hs v hv =>
    ⟨U.equivFin ⟨v, Finset.mem_biUnion.2 ⟨s, hT₀.mem_toFinset.2 hs, hv⟩⟩, by simp [e]⟩
  let u : Finset V → Finset (Fin U.card) := fun s => Finset.univ.filter fun i => e i ∈ s
  let C : AbstractSimplicialComplex (Fin U.card) :=
    { faces := {t | t.Nonempty ∧ (t.card = 1 ∨ ∃ s ∈ T₀, t ⊆ u s)}
      isRelLowerSet_faces := fun t ht => ⟨ht.1, fun t' htt' ht' => ⟨ht',
        ht.2.imp (fun h => le_antisymm (h ▸ Finset.card_le_card htt') ht'.card_pos)
          fun ⟨s, hs, h⟩ => ⟨s, hs, htt'.trans h⟩⟩⟩
      singleton_mem := fun i => ⟨Finset.singleton_nonempty i, Or.inl (Finset.card_singleton i)⟩ }
  let D : Canon.Triangulation (geometricRealization C) := ⟨U.card, C, Homeomorph.refl _⟩
  refine ⟨U.card, e, D.geometricComplex, D.finite_faces_geometricComplex, ?_, fun s hs p hp => ?_⟩
  · rintro _ ⟨t, ⟨htne, ht⟩, rfl⟩
    obtain ⟨s, hs, hts⟩ : ∃ s ∈ T₀, t ⊆ u s := by
      rcases ht with ht | ht
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 ht
        obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.1 (U.equivFin.symm i).2
        exact ⟨s, hT₀.mem_toFinset.1 hs, Finset.singleton_subset_iff.2
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, his⟩)⟩
      · exact ht
    refine ⟨s, hs, fun w hw => ?_⟩
    rw [convexHull_map_unitVertex] at hw
    refine ⟨fun v hv => ?_, fun v => ?_, ?_⟩
    · by_cases h : ∃ i, e i = v
      · obtain ⟨i, rfl⟩ := h
        rw [e.injective.extend_apply]
        exact hw.2 i fun hi => hv (Finset.mem_filter.1 (hts hi)).2
      · rw [extend_apply' _ _ _ h, Pi.zero_apply]
    · by_cases h : ∃ i, e i = v
      · obtain ⟨i, rfl⟩ := h
        rw [e.injective.extend_apply]
        exact hw.1.1 i
      · rw [extend_apply' _ _ _ h, Pi.zero_apply]
    · have hs' : s = (u s).map e := by
        ext v
        simp only [u, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hv => by obtain ⟨i, rfl⟩ := he s hs v hv; exact ⟨i, hv, rfl⟩,
          fun ⟨i, hi, h⟩ => h ▸ hi⟩
      rw [hs', Finset.sum_map]
      simp only [e.injective.extend_apply]
      rw [Finset.sum_subset (Finset.subset_univ (u s)) fun i _ hi => hw.2 i fun h => hi (hts h)]
      exact hw.1.2
  · have hpe : extend e (p ∘ e) 0 = p := by
      funext v
      by_cases h : ∃ i, e i = v
      · obtain ⟨i, rfl⟩ := h
        rw [e.injective.extend_apply]
        rfl
      · rw [extend_apply' _ _ _ h, Pi.zero_apply]
        exact (hp.1 v fun hv => h (he s hs v hv)).symm
    refine ⟨p ∘ e, ?_, hpe⟩
    have hs' : s = (u s).map e := by
      ext v
      simp only [u, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv => by obtain ⟨i, rfl⟩ := he s hs v hv; exact ⟨i, hv, rfl⟩,
        fun ⟨i, hi, h⟩ => h ▸ hi⟩
    have hsum : ∑ i ∈ u s, p (e i) = 1 := by
      rw [← Finset.sum_map (u s) e p, ← hs']
      exact hp.2.2
    have hne : (u s).Nonempty := Finset.nonempty_of_sum_ne_zero (hsum ▸ one_ne_zero)
    rw [D.space_geometricComplex]
    refine mem_iUnion₂.2 ⟨u s, ⟨hne, Or.inr ⟨s, hs, subset_rfl⟩⟩, ⟨fun i => hp.2.1 _, ?_⟩,
      fun i hi => hp.1 _ fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (u s)) fun i _ hi =>
      show (p ∘ e) i = 0 from hp.1 _ fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]
    exact hsum

/-- A direction of a set of points of a simplex has weights summing to zero, none off it. -/
theorem support_of_mem_vectorSpan {s : Finset V} {S : Set (V → ℝ)} (hS : S ⊆ cell s)
    {w : V → ℝ} (hw : w ∈ vectorSpan ℝ S) : (∀ v ∉ s, w v = 0) ∧ ∑ v ∈ s, w v = 0 := by
  rw [vectorSpan_def] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    exact ⟨fun v hv => by simp [(hS ha).1 v hv, (hS hb).1 v hv],
      by simp [(hS ha).2.2, (hS hb).2.2]⟩
  | zero => exact ⟨fun _ _ => rfl, by simp⟩
  | smul c w _ h => exact ⟨fun v hv => by simp [h.1 v hv], by simp [← Finset.mul_sum, h.2]⟩
  | add x y _ _ h h' =>
    exact ⟨fun v hv => by simp [h.1 v hv, h'.1 v hv], by simp [Finset.sum_add_distrib, h.2, h'.2]⟩

end EquivariantSphere
