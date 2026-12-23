/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.OneCell
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimTriangulation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation

/-!
# The frozen sum of a system of one tetrahedron

The tetrahedron carried by a homeomorphism is a triangulation.  With all labels and states frozen,
the sum of the system of one tetrahedron is its weight times those of its edges and vertices.

## Main definitions

* `FieldTheoryResults.RimSystem.simplexTriangulation`: the triangulation.

## Main results

* `FieldTheoryResults.RimSystem.systemSumWith_oneCell`: the sum.
-/

open Function Set StateSum PreAbstractSimplicialComplex
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

variable {W : Type} [TopologicalSpace W]

/-- The closed faces of the tetrahedron fill it. -/
theorem iUnion_closedFace_eq_stdSimplex :
    (⋃ s ∈ {s : Finset (Fin 4) | s.Nonempty}, AbstractSimplicialComplex.closedFace s) =
      stdSimplex ℝ (Fin 4) :=
  Subset.antisymm (iUnion₂_subset fun _ _ _ h => h.1) fun _ h =>
    mem_iUnion₂.2 ⟨Finset.univ, Finset.univ_nonempty, h, fun i hi => absurd (Finset.mem_univ i) hi⟩

/-- The tetrahedron as a triangulation of a space homeomorphic to it. -/
def simplexTriangulation (e : stdSimplex ℝ (Fin 4) ≃ₜ W) : TriangulationB W where
  numVertices := 4
  faces := {s | s.Nonempty}
  nonempty_of_mem _ h := h
  down_closed _ _ _ _ h := h
  singleton_mem v := Finset.singleton_nonempty v
  toHomeomorph := (Homeomorph.setCongr iUnion_closedFace_eq_stdSimplex).trans e

/-- The one tetrahedron of this triangulation. -/
def topSimplex (e : stdSimplex ℝ (Fin 4) ≃ₜ W) : (simplexTriangulation e).Simplex 3 :=
  ⟨Finset.univ (α := Fin 4), Finset.univ_nonempty, Finset.card_fin 4⟩

/-- Its vertices are numbered in their order. -/
theorem vertex_topSimplex (e : stdSimplex ℝ (Fin 4) ≃ₜ W) (i : Fin 4) :
    (topSimplex e).vertex i = i :=
  (congrFun (Finset.orderEmbOfFin_unique (topSimplex e).2.2 (f := id)
    (fun v => Finset.mem_univ v) strictMono_id) i).symm

variable {B : Set W} (e : stdSimplex ℝ (Fin 4) ≃ₜ W)
  (hB : ∀ y : stdSimplex ℝ (Fin 4), e y ∈ B ↔ ∃ j, y j = 0) (pos : Bool)
  {G : Type w'} [Group G] (ρ : PathDegree W G) {k : Type*} [Field k] {J I₀ : Type*}
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k)
  (c : k) [Nonempty J] [Nonempty I₀]
  [Fintype (simplexTriangulation e).complex.toPreAbstractSimplicialComplex.OrdEdge]

/-- **The sum of one tetrahedron with all labels and states frozen.** -/
theorem systemSumWith_oneCell (Φ : (W → J) → (W → I₀) → k)
    (l₀ : (simplexTriangulation e).complex.toPreAbstractSimplicialComplex.OrdEdge → J)
    (s₀ : (simplexTriangulation e).complex.toPreAbstractSimplicialComplex.OrdTriangle → I₀)
    (hl : ∀ a, l₀ a ∈ col (ρ.onEdges (simplexTriangulation e) a.1.1 a.1.2))
    (hs : ∀ f, s₀ f ∈ st (l₀ f.edge0) (l₀ f.edge1) (l₀ f.edge2))
    (hΦ : ∀ l s, Φ (extend (edgePoint (simplexTriangulation e)) l fun _ => Classical.arbitrary J)
      (extend (trianglePoint (simplexTriangulation e)) s fun _ => Classical.arbitrary I₀) =
        if l = l₀ ∧ s = s₀ then 1 else 0) :
    systemSumWith ρ (oneCell e hB pos) gp gn col st d c Φ = c⁻¹ ^ 4 * ((∏ a, d (l₀ a)) *
      cellWeight (oneCell e hB pos) gp gn (0 : Fin 1)
        (extend (edgePoint (simplexTriangulation e)) l₀ fun _ => Classical.arbitrary J)
        (extend (trianglePoint (simplexTriangulation e)) s₀ fun _ => Classical.arbitrary I₀)) := by
  have : Finite (simplexTriangulation e).complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Subtype.finite
  have : Finite (simplexTriangulation e).complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    Subtype.finite
  have : Fintype (simplexTriangulation e).complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Fintype.ofFinite _
  have : Fintype (simplexTriangulation e).complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    Fintype.ofFinite _
  have huniq : ∀ s : (simplexTriangulation e).Simplex 3, topSimplex e = s := fun s => Subtype.ext
    (Finset.eq_univ_of_card s.1 (s.2.2.trans (Fintype.card_fin 4).symm)).symm
  let σ : Fin (oneCell e hB pos).card ≃ (simplexTriangulation e).Simplex 3 :=
    { toFun := fun _ => topSimplex e
      invFun := fun _ => (0 : Fin 1)
      left_inv := fun t => Subsingleton.elim (α := Fin 1) _ t
      right_inv := huniq }
  have hσ : ∀ t, (σ t).toSingular = (oneCell e hB pos).cell t := fun t =>
    ContinuousMap.ext fun y => congrArg e (stdSimplex.ext (funext fun v => by
      have h := (topSimplex e).map_apply_vertex y v
      rwa [vertex_topSimplex] at h))
  have hcover : ∀ s ∈ (simplexTriangulation e).faces, ∃ t, s ⊆ (σ t).1 := fun s _ =>
    ⟨(0 : Fin 1), fun v _ => Finset.mem_univ (α := Fin 4) v⟩
  refine (systemSumWith_eq_sum_triangulation hσ hcover gp gn ρ col st d c
    (isGlued_oneCell e hB pos) Φ).trans (congrArg (fun z => c⁻¹ ^ 4 * z) ?_)
  rw [Finset.sum_eq_single l₀ (fun l _ hne => mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun s _ => by rw [hΦ, if_neg fun h => hne h.1, zero_mul]))
      fun h => absurd (Fintype.mem_piFinset.2 hl) h,
    Finset.sum_eq_single s₀ (fun s _ hne => by rw [hΦ, if_neg fun h => hne h.2, zero_mul])
      fun h => absurd (Fintype.mem_piFinset.2 hs) h,
    hΦ, if_pos ⟨rfl, rfl⟩, one_mul]
  refine congrArg (fun z => (∏ a, d (l₀ a)) * z) ?_
  have h := prod_cellWeight_eq hσ gp gn
    (extend (edgePoint (simplexTriangulation e)) l₀ fun _ => Classical.arbitrary J)
    (extend (trianglePoint (simplexTriangulation e)) s₀ fun _ => Classical.arbitrary I₀)
  rw [Function.extend_comp (injective_edgePoint _),
    Function.extend_comp (injective_trianglePoint _)] at h
  exact h.symm.trans (Fin.prod_univ_one _)

end FieldTheoryResults.RimSystem

end
