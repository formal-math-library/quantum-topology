/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Triangulate

/-!
# Linear subdivisions of a triangulation

A triangulation is a linear subdivision of another one when the barycentric coordinates in the
second are the linear functions of those in the first that are given by the coordinates of the
vertices.

## Main definitions

* `TriangulationB.IsLinearSubdivision`: linear subdivisions.
* `TriangulationB.IsDividedInto`: the linear subdivision has the simplices of a chain.

## Main results

* `TriangulationB.exists_isDividedInto`: an embedded complex that covers the realisation is a linear
  subdivision.
* `TriangulationB.IsLinearSubdivision.exists_mem_faces`: each simplex lies in a simplex.
-/

open AbstractSimplicialComplex DefectTQFT.Linear
open DefectTQFT (coordinates)

noncomputable section

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T S : TriangulationB X}
  {p : Fin S.numVertices → Fin T.numVertices → ℝ} {A : Chain (Fin T.numVertices → ℝ)}

/-- The triangulation `S` is a linear subdivision of `T`, and its vertices have the barycentric
coordinates `p`. -/
def IsLinearSubdivision (T S : TriangulationB X) (p : Fin S.numVertices → Fin T.numVertices → ℝ) :
    Prop :=
  ∀ y, coordinates T y = ∑ i, coordinates S y i • p i

open Classical in
/-- The simplices of the linear subdivision `S` of `T` are those of the chain `A`. -/
structure IsDividedInto (T S : TriangulationB X) (p : Fin S.numVertices → Fin T.numVertices → ℝ)
    (A : Chain (Fin T.numVertices → ℝ)) : Prop where
  isLinearSubdivision : T.IsLinearSubdivision S p
  mem_faces_iff : ∀ s, s ∈ S.faces ↔ s.Nonempty ∧ ∃ F ∈ A.support, s.image p ⊆ F

/-- An embedded complex that covers the realisation of a triangulation is a linear subdivision. -/
theorem exists_isDividedInto (hi : Set.InjOn point (weights A))
    (hA : point '' weights A = T.complex.stdRealization) : ∃ S p, T.IsDividedInto S p A := by
  classical
  obtain ⟨S, p, -, hS, hp⟩ :=
    exists_triangulation hi ((Homeomorph.setCongr hA).trans T.toHomeomorph)
  refine ⟨S, p, fun y => ?_, hS⟩
  have h := hp (S.toHomeomorph.symm y)
  rwa [Homeomorph.apply_symm_apply] at h

namespace IsLinearSubdivision

variable (h : T.IsLinearSubdivision S p)

include h

theorem coordinates_toHomeomorph (y : S.complex.stdRealization) :
    coordinates T (S.toHomeomorph y) = ∑ i, y.1 i • p i :=
  (h _).trans (by rw [coordinates, Homeomorph.symm_apply_apply])

/-- The coordinates of a vertex. -/
theorem coordinates_vertex {i : Fin S.numVertices} {y : S.complex.stdRealization}
    (hy : y.1 = Pi.single i 1) : coordinates T (S.toHomeomorph y) = p i := by
  rw [h.coordinates_toHomeomorph, hy]
  simp [Pi.single_apply, ite_smul]

/-- Different vertices have different coordinates. -/
theorem injective : Function.Injective p := fun i j hij => by
  have hmem (i) : (Pi.single i 1 : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization :=
    Set.mem_biUnion (S.singleton_mem i) (single_mem_closedFace (Finset.mem_singleton_self i))
  have e := (h.coordinates_vertex (y := ⟨_, hmem i⟩) rfl).trans
    (hij.trans (h.coordinates_vertex (y := ⟨_, hmem j⟩) rfl).symm)
  have e := congrArg Subtype.val (S.toHomeomorph.injective
    (T.toHomeomorph.symm.injective (Subtype.ext e)))
  by_contra hne
  simpa [hne] using congrFun e i

/-- Each simplex of a linear subdivision lies in a simplex. -/
theorem exists_mem_faces {s : Finset (Fin S.numVertices)} (hs : s ∈ S.faces) :
    ∃ c ∈ T.faces, ∀ i ∈ s, p i ∈ closedFace c := by
  have hs₀ : 0 < (s.card : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 (S.nonempty_of_mem s hs)))
  have hpos : ∀ i ∈ s, p i ∈ stdSimplex ℝ _ := fun i hi => by
    rw [← h.coordinates_vertex (y := ⟨_, Set.mem_biUnion hs (single_mem_closedFace hi)⟩) rfl]
    obtain ⟨c, -, hc⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm (S.toHomeomorph _)).2
    exact hc.1
  -- the face with the barycentre
  have hb : (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∈ S.complex.stdRealization :=
    Set.mem_biUnion hs ⟨⟨fun i => by dsimp only; split_ifs <;> positivity, by
      simp [mul_inv_cancel₀ (inv_pos.1 hs₀).ne']⟩, fun i hi => if_neg hi⟩
  obtain ⟨c, hcT, hc⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm (S.toHomeomorph ⟨_, hb⟩)).2
  refine ⟨c, hcT, fun i hi => ⟨hpos i hi, fun v hv => ?_⟩⟩
  have h₁ := (congrFun (h.coordinates_toHomeomorph ⟨_, hb⟩) v).symm.trans (hc.2 v hv)
  simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum] at h₁
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_eq_zero, or_iff_right hs₀.ne'] at h₁
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j hj => (hpos j hj).1 v).1 h₁ i hi

end IsLinearSubdivision

end TriangulationB

end
