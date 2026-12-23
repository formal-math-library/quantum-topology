/-
Piecewise linear homeomorphisms that fix the boundary.
-/
import Canon.DefectTQFT.Proofs.PL.HalfSpace

/-!
# Piecewise linear homeomorphisms over a boundary

Two complexes joined by a piecewise linear homeomorphism that keeps the names of the supports of
the points over `P` have the same faces in `P`.

* `DefectTQFT.boundaryPart_eq_of_plHomeomorph`: the same faces in `P`.
* `DefectTQFT.HasBoundaryFan`: half-space fans at the vertices in `P`.
-/

open Finset Pachner
open Canon.Stellar (baseFaces)

namespace DefectTQFT

variable {α β V E : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq V]
  {P : Finset V} {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β}

omit [Fintype β] [DecidableEq β] [DecidableEq V] in
/-- A face is the support of a point of the realisation. -/
theorem exists_support_eq {s : Finset α} (hs : s ∈ L.faces) :
    ∃ x ∈ Canon.geometricRealization L, univ.filter (x · ≠ 0) = s := by
  classical
  have hne : s.Nonempty := (L.isRelLowerSet_faces hs).1
  refine ⟨fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0, Set.mem_iUnion₂.2 ⟨s, hs,
    ⟨fun i => by dsimp only; split_ifs <;> positivity, by simp [hne.ne_empty]⟩,
    fun i hi => if_neg hi⟩, ?_⟩
  ext i
  by_cases h : i ∈ s <;> simp [h, hne.ne_empty]

omit [DecidableEq β] in
/-- The support of a point of the realisation is a face. -/
theorem support_mem_faces {x : β → ℝ} (hx : x ∈ Canon.geometricRealization K) :
    univ.filter (x · ≠ 0) ∈ K.faces := by
  obtain ⟨t, ht, hxt, hsupp⟩ := Set.mem_iUnion₂.1 hx
  refine (K.isRelLowerSet_faces ht).2 (fun i hi => by_contra fun h =>
    (mem_filter.1 hi).2 (hsupp i h)) ?_
  refine nonempty_iff_ne_empty.2 fun h => ?_
  have h0 : x = 0 := funext fun i => by_contra fun hi => by
    have := h ▸ mem_filter.2 ⟨mem_univ i, hi⟩
    simp at this
  have := hxt.2
  simp [h0] at this

/-- A homeomorphism that keeps the names of the supports over `P` keeps the faces in `P`. -/
theorem boundaryPart_eq_of_plHomeomorph (φ : α ↪ V) (ψ : β ↪ V) (g : Canon.PLHomeomorph L K)
    (hagree : ∀ x ∈ Canon.geometricRealization L,
      (univ.filter (x · ≠ 0)).image φ ⊆ P ∨ (univ.filter (g.toFun x · ≠ 0)).image ψ ⊆ P →
        (univ.filter (x · ≠ 0)).image φ = (univ.filter (g.toFun x · ≠ 0)).image ψ) :
    boundaryPart P (rename φ (baseFaces L)) = boundaryPart P (rename ψ (baseFaces K)) := by
  ext t
  rw [mem_boundaryPart, mem_boundaryPart]
  refine and_congr_left fun htP => ⟨?_, ?_⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact ⟨∅, Or.inl rfl, by simp⟩
    obtain ⟨x, hx, hxs⟩ := exists_support_eq hs
    exact ⟨_, Or.inr (support_mem_faces (g.mapsTo hx)),
      ((hagree x hx (Or.inl (hxs.symm ▸ htP))).symm.trans (hxs.symm ▸ rfl))⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact ⟨∅, Or.inl rfl, by simp⟩
    obtain ⟨y, hy, hys⟩ := exists_support_eq hs
    have hgy : univ.filter (g.toFun (g.invFun y) · ≠ 0) = s := by
      rw [g.rightInvOn hy]
      exact hys
    refine ⟨_, Or.inr (support_mem_faces (g.mapsTo_inv hy)), ?_⟩
    have h := hagree _ (g.mapsTo_inv hy) (Or.inr (hgy.symm ▸ htP))
    rwa [hgy] at h

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Infinite V]

/-- The vertex `v` has a half-space fan whose faces on the hyperplane are those inside `P`. -/
def HasBoundaryFan (E : Type*) [AddCommGroup E] [Module ℝ E] (P : Finset V)
    (L : AbstractSimplicialComplex α) (φ : α ↪ V) (v : α) : Prop :=
  ∃ (a : α → E) (l : E →ₗ[ℝ] ℝ), l ≠ 0 ∧
    Set.BijOn (fun z : α → ℝ => ∑ i, z i • a i) (linkCone L v) {w | 0 ≤ l w} ∧
    ∀ z ∈ linkCone L v, l (∑ i, z i • a i) = 0 ↔ ∀ i, z i ≠ 0 → φ i ∈ P

end DefectTQFT
