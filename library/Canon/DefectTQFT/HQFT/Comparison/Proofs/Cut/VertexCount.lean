/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PresentationClasses
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookVertices

/-!
# The number of vertices of the cut book of a presentation

The corners of the triangles of all stages of a layering are the same.  In a turned book they are
the vertices of the row, on the boundary of the page, and in the cut book of a layout two of them
are one exactly when the middles of their sides are.  So the cut book of a presentation has six
vertices on the rim and two for every arc and component.

## Main definitions

* `FieldTheoryResults.CutBook.endPoint`: the vertices of the row, listed as the sides of the boundary.

## Main results

* `FieldTheoryResults.CutBook.mem_vertexPoints_cutSystem_iff`: the vertices of a cut book.
* `SurgeryPresentation.card_vertexPoints_cutSystem`: their number for a presentation.
-/

open Set Function

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

section Layering

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (T : Layering Y U μ)

/-- A vertex of the tetrahedron of a flip is a corner of one of its lower faces. -/
theorem exists_lowerFace_vertex (k : Fin T.flips) (j : Fin 4) :
    ∃ b l, (lowerFace (T.order k) b).succAbove l = j := by
  by_cases h : j = lowerFace (T.order k) false
  · exact ⟨true, Fin.exists_succAbove_eq (h.trans_ne ((T.order k).injective.ne (by decide)))⟩
  · exact ⟨false, Fin.exists_succAbove_eq h⟩

/-- A vertex of the tetrahedron of a flip is a corner of one of its upper faces. -/
theorem exists_upperFace_vertex (k : Fin T.flips) (j : Fin 4) :
    ∃ b l, (upperFace (T.order k) b).succAbove l = j := by
  by_cases h : j = upperFace (T.order k) false
  · exact ⟨true, Fin.exists_succAbove_eq (h.trans_ne ((T.order k).injective.ne (by decide)))⟩
  · exact ⟨false, Fin.exists_succAbove_eq h⟩

/-- A flip keeps the corners. -/
theorem corner_succ_iff (k : Fin T.flips) {P : Y} :
    (∃ i l, T.tri k i (stdSimplex.vertex l) = P) ↔
      ∃ i l, T.tri (k + 1) i (stdSimplex.vertex l) = P := by
  constructor <;> rintro ⟨i, l, rfl⟩ <;> by_cases hk : T.Keeps k i
  · exact ⟨i, l, by rw [(T.tri_succ k i hk).1]⟩
  · obtain ⟨β, rfl⟩ := not_forall_not.1 hk
    obtain ⟨b, m, e⟩ :=
      exists_upperFace_vertex T k ((lowerFace (T.order k) β).succAbove l)
    exact ⟨_, m, by rw [T.tri_upper, T.tri_lower, stdSimplex.map_vertex, stdSimplex.map_vertex, e]⟩
  · exact ⟨i, l, by rw [(T.tri_succ k i hk).1]⟩
  · obtain ⟨β, rfl⟩ := not_forall_not.1 hk
    obtain ⟨b, m, e⟩ :=
      exists_lowerFace_vertex T k ((upperFace (T.order k) β).succAbove l)
    exact ⟨_, m, by rw [T.tri_upper, T.tri_lower, stdSimplex.map_vertex, stdSimplex.map_vertex, e]⟩

/-- **The corners of all stages are the same.** -/
theorem corner_iff {k : ℕ} (hk : k ≤ T.flips) {P : Y} :
    (∃ i l, T.tri 0 i (stdSimplex.vertex l) = P) ↔
      ∃ i l, T.tri k i (stdSimplex.vertex l) = P := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (corner_succ_iff T ⟨k, hk⟩)

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  {S : Set (Fin T.size)} {f : C(Y × Icc (0 : ℝ) 1, M)} {g : C(Y × Icc (0 : ℝ) 1, N)}
  (hf : IsBookMap U μ f) (hg : T.IsCutMap S f g)

/-- **The vertices of a cut book** with corners on the binding are the corners of the first
stage at the start. -/
theorem mem_vertexPoints_cutSystem_iff (hout : ∀ i l, T.tri 0 i (stdSimplex.vertex l) ∉ U)
    {p : N} :
    p ∈ (Layering.cutSystem hf hg).vertexPoints ↔
      ∃ i l, g (T.tri 0 i (stdSimplex.vertex l), 0) = p := by
  rw [TetraSystem.mem_vertexPoints]
  constructor
  · rintro ⟨t, j, rfl⟩
    obtain ⟨b, l, rfl⟩ := exists_lowerFace_vertex T t j
    obtain ⟨i', l', e⟩ := (corner_iff T t.isLt.le).2 ⟨T.pair t b, l, rfl⟩
    refine ⟨i', l', ?_⟩
    rw [e, ← stdSimplex.map_vertex]
    exact (congrArg (fun P => g (P, 0)) (T.tri_lower t b _)).trans
      (hg.collapse _ (T.tri_lower t b _ ▸ e ▸ hout i' l') _ _)
  · rintro ⟨i, l, rfl⟩
    refine ⟨(sideFace T 0 i).1, (sideFace T 0 i).2.succAbove l, ?_⟩
    rw [← stdSimplex.map_vertex]
    exact (hg.cellMap_atSide hf (Nat.zero_le _) (Or.inl (atStage_sideFace T 0 i)) _).trans
      (hg.collapse _ (hout i l) _ _)

end Layering

variable {n : ℕ}

/-- The vertices of the row, listed as the sides of the boundary. -/
def endVertex : Fin 6 ⊕ (Fin n × Bool) → Model.Vertex n :=
  Sum.elim (fun j => (Model.rimPair n j).1) fun z => bif z.2 then .rightEnd z.1 else .leftEnd z.1

theorem endVertex_bijective : Bijective (endVertex (n := n)) := by
  refine ⟨?_, fun v => ?_⟩
  · rintro (j | ⟨k, b⟩) (j' | ⟨k', b'⟩) e
    · fin_cases j <;> fin_cases j' <;> simp [endVertex, Model.rimPair, Model.rimEdges] at e ⊢
    · fin_cases j <;> cases b' <;> simp [endVertex, Model.rimPair, Model.rimEdges] at e
    · fin_cases j' <;> cases b <;> simp [endVertex, Model.rimPair, Model.rimEdges] at e
    · cases b <;> cases b' <;> simp [endVertex] at e ⊢ <;> exact e
  · cases v with
    | top => exact ⟨.inl 0, rfl⟩
    | leftUp => exact ⟨.inl 1, rfl⟩
    | leftDown => exact ⟨.inl 2, rfl⟩
    | bottom => exact ⟨.inl 3, rfl⟩
    | rightDown => exact ⟨.inl 4, rfl⟩
    | rightUp => exact ⟨.inl 5, rfl⟩
    | leftEnd k => exact ⟨.inr (k, false), rfl⟩
    | rightEnd k => exact ⟨.inr (k, true), rfl⟩

/-- The vertices of the row on the page. -/
def endPoint (z : Fin 6 ⊕ (Fin n × Bool)) : page n :=
  ⟨rowPoint (endVertex z), rowPoint_mem_page _⟩

theorem endPoint_injective : Injective (endPoint (n := n)) := fun _ _ e =>
  endVertex_bijective.1 (rowPoint_injective (congrArg Subtype.val e))

theorem coe_endPoint_inr (k : Fin n) (b : Bool) :
    (endPoint (.inr (k, b)) : ℂ) = k.val + endOffset b :=
  rowPoint_end k b

theorem endPoint_notMem (z : Fin 6 ⊕ (Fin n × Bool)) : endPoint z ∉ innerPage n := by
  rcases z with j | ⟨k, b⟩ <;> intro hin
  · exact (show ‖_‖ < _ from hin.1).ne (norm_rowPoint_rimPair j)
  · have h : (1 / 20 : ℝ) < ‖(endPoint (.inr (k, b)) : ℂ) - k.val‖ := hin.2 k
    rw [coe_endPoint_inr, add_sub_cancel_left, norm_endOffset] at h
    exact lt_irrefl _ h

variable (w : List (Fin (n - 1) × Bool))

/-- Every vertex of the row is a corner of a triangle of the row. -/
theorem exists_corner_endPoint (z : Fin 6 ⊕ (Fin n × Bool)) :
    ∃ i l, (bookSchedule w).tri 0 i (stdSimplex.vertex l) = endPoint z := by
  obtain ⟨x, a, hx⟩ : ∃ (x : Index n) (a : Fin 3), row x a = endVertex z := by
    rcases z with j | ⟨k, b⟩
    · fin_cases j
      exacts [⟨.inr (.inr true), 2, rfl⟩, ⟨.inr (.inr false), 1, rfl⟩,
        ⟨.inr (.inr false), 2, rfl⟩, ⟨.inr (.inr false), 0, rfl⟩,
        ⟨.inr (.inr true), 0, rfl⟩, ⟨.inr (.inr true), 1, rfl⟩]
    · cases b
      exacts [⟨.inl (k, false), 2, rfl⟩, ⟨.inl (k, false), 1, rfl⟩]
  refine ⟨number n x, turnover (rowClockwise x) a, Subtype.ext ?_⟩
  rw [coe_tri_zero_vertex w x, turnover_turnover, hx]
  rfl

/-- **The corners of the turned book are the vertices of the row.** -/
theorem turned_corner_iff {P : page n} :
    (∃ i l, (turnedLayering w).tri 0 i (stdSimplex.vertex l) = P) ↔ ∃ z, endPoint z = P := by
  have hbook : ∀ i l, (turnedLayering w).tri (n + 1) i (stdSimplex.vertex l) =
      (bookSchedule w).tri 0 i (stdSimplex.vertex l) := fun i l =>
    congrArg (fun t : C(stdSimplex ℝ (Fin 3), page n) => t _)
      (turnedLayering_middle w (Nat.zero_le _) i).1
  refine (corner_iff _ (Nat.le_add_right (n + 1) _)).trans ⟨?_, ?_⟩
  · rintro ⟨i, l, rfl⟩
    obtain ⟨x, rfl⟩ := (number n).surjective i
    obtain ⟨z, hz⟩ := endVertex_bijective.2 (row x (turnover (rowClockwise x) l))
    exact ⟨z, Subtype.ext (((congrArg Subtype.val (hbook _ l)).trans
      ((coe_tri_zero_vertex w x l).trans (congrArg rowPoint hz.symm))).symm)⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨i, l, e⟩ := exists_corner_endPoint w z
    exact ⟨i, l, (hbook i l).trans e⟩

variable (L : CutExterior.Layout w)

/-- A side or vertex of the boundary after some turns. -/
def stepped (i : ℕ) : Fin 6 ⊕ (Fin n × Bool) → Fin 6 ⊕ (Fin n × Bool) :=
  Sum.map id fun p => ((Braid.strandPerm w)^[i] p.1, p.2)

/-- The boundary runs from one place to another into slots that are no inputs. -/
def Runs (x y : Fin 6 ⊕ (Fin n × Bool)) : Prop :=
  ∃ j, stepped w j x = y ∧ ∀ i < j, ¬ ∃ k b, stepped w (i + 1) x = .inr (k, b) ∧ k ∈ range L.slot

/-- Points on the boundary that follow the strands lie in one class by runs. -/
theorem cutBookMap_boundary_eq_iff {d : C(page n, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
    (hd₀ : ∀ p, d p = 0 ↔ p ∉ L.segments) (P : Fin 6 ⊕ (Fin n × Bool) → page n)
    (hP : ∀ x, P x ∉ innerPage n) (hinj : Injective P)
    (hrim : ∀ j, ‖(P (.inl j) : ℂ) + 9‖ = (n : ℝ) + 9) (o : Bool → ℂ) (ho : ∀ b, ‖o b‖ = 1 / 20)
    (hend : ∀ k b, (P (.inr (k, b)) : ℂ) = k.val + o b) {x y : Fin 6 ⊕ (Fin n × Bool)} :
    cutBookMap w L.rects d (bookSchedule w).isotopy (P x, 0) =
        cutBookMap w L.rects d (bookSchedule w).isotopy (P y, 0) ↔
      Runs w L x y ∨ Runs w L y x := by
  have hturn : ∀ x i, (pageMonodromy w)^[i] (P x) = P (stepped w i x) := by
    rintro (j | ⟨k, b⟩) i
    · exact iterate_fixed (pageMonodromy_rim w (hrim j)) i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih]
      refine Subtype.ext ?_
      show monodromy w (P (.inr ((Braid.strandPerm w)^[i] k, b)) : ℂ) =
        (P (.inr ((Braid.strandPerm w)^[i + 1] k, b)) : ℂ)
      rw [hend, hend, iterate_succ_apply']
      exact turn_length_near w _ ((ho b).le.trans (by norm_num))
  have hseg : ∀ z, P z ∈ L.segments ↔ ∃ k b, z = .inr (k, b) ∧ k ∈ range L.slot := by
    intro z
    constructor
    · intro h
      obtain ⟨c, hc⟩ := mem_iUnion.1 h
      obtain ⟨k', hk', e⟩ := exists_circle_of_mem_segmentOpen w hc (hP z)
      rcases z with j | ⟨k, b⟩
      · have h := norm_slot_add_ne k' e
        rw [add_sub_cancel] at h
        exact absurd (hrim j) h
      · rw [hend] at e
        obtain ⟨rfl, -⟩ := slot_add_inj (ho b) e (add_sub_cancel _ _).symm
        exact ⟨k, b, rfl, ⟨c, k - L.first c, by omega⟩, Fin.ext (by
          simp [CutExterior.Layout.slot]
          omega)⟩
    · rintro ⟨k, b, rfl, hk⟩
      refine L.rects_subset_segments (L.holesInCut_rects k hk _ ?_)
      rw [hend, add_sub_cancel_left, ho]
  have hruns : ∀ x y, Reach w L.segments (P x) (P y) ↔ Runs w L x y := fun x y => by
    simp only [Reach, Runs, hturn, hinj.eq_iff, hseg]
  rw [cutBookMap_eq_iff L hd hd₀, eqvGen_glueOff_iff w L.segments]
  simp only [(bookSchedule w).isFixedIsotopy_isotopy.apply_zero]
  constructor
  · rintro (e | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩)
    · exact Or.inl ⟨0, (show stepped w 0 x = x by rcases x with _ | _ <;> rfl).trans
        (hinj (Prod.ext_iff.1 e).1), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · rwa [hruns, hruns] at h
  · intro h
    refine Or.inr (Or.inr (Or.inr ⟨hP x, hP y, ?_⟩))
    rwa [hruns, hruns]

/-- **Two vertices are one exactly when the middles of their sides are.** -/
theorem cutBookMap_endPoint_eq_iff {d : C(page n, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
    (hd₀ : ∀ p, d p = 0 ↔ p ∉ L.segments) {x y : Fin 6 ⊕ (Fin n × Bool)} :
    cutBookMap w L.rects d (bookSchedule w).isotopy (endPoint x, 0) =
        cutBookMap w L.rects d (bookSchedule w).isotopy (endPoint y, 0) ↔
      bindPoint L d x = bindPoint L d y :=
  (cutBookMap_boundary_eq_iff w L hd hd₀ endPoint endPoint_notMem endPoint_injective
    norm_rowPoint_rimPair endOffset norm_endOffset coe_endPoint_inr).trans
    (cutBookMap_boundary_eq_iff w L hd hd₀ (boundMiddle w) (boundMiddle_notMem w)
      FieldTheoryResults.BookStages.boundMiddle_injective
      (fun j => by rw [coe_boundMiddle]; exact norm_rimMiddle j) Model.slitOffset
      Model.norm_slitOffset fun k b => by rw [coe_boundMiddle]; rfl).symm

end FieldTheoryResults.CutBook

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

open CategoryTheory TensorCat DefectTQFT HQFT
open DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.CutBook

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) {d : C(page Q.slots, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
  (hd₀ : ∀ p, d p = 0 ↔ p ∉ Q.layout.segments)
  [T2Space (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word ∅)]
  [T2Space (range ((cutQuot Q.word Q.layout.rects).comp
    ((timeLift Q.word d).comp (isotopyMap (bookSchedule Q.word).isotopy))))]

/-- **The vertices of the cut book**: six on the rim and two for every arc and component. -/
theorem card_vertexPoints_cutSystem :
    (Layering.cutSystem (isBookMap_turnedBook Q.word)
        (Q.layout.isCutMap hd hd₀)).vertexPoints.card =
      6 + 2 * Fintype.card P.graph.Arc + 2 * Q.components := by
  classical
  set e : Q.BoundClass → range ((cutQuot Q.word Q.layout.rects).comp
      ((timeLift Q.word d).comp (isotopyMap (bookSchedule Q.word).isotopy))) := fun z =>
    cutBookMap Q.word Q.layout.rects d (bookSchedule Q.word).isotopy
      (endPoint (Q.classRep z), 0)
  have hinj : Injective e := fun z z' h => by
    rw [← Q.boundClass_classRep z, ← Q.boundClass_classRep z']
    exact (Q.bindPoint_eq_iff_boundClass hd hd₀).1
      ((cutBookMap_endPoint_eq_iff _ _ hd hd₀).1 h)
  have hall : (Layering.cutSystem (isBookMap_turnedBook Q.word)
      (Q.layout.isCutMap hd hd₀)).vertexPoints = Finset.univ.image e := by
    ext p
    rw [mem_vertexPoints_cutSystem_iff _ _ _ fun i l hin => ?_, Finset.mem_image]
    · constructor
      · rintro ⟨i, l, rfl⟩
        obtain ⟨z, hz⟩ := (turned_corner_iff Q.word).1 ⟨i, l, rfl⟩
        refine ⟨Q.boundClass z, Finset.mem_univ _, ?_⟩
        rw [← hz]
        exact (cutBookMap_endPoint_eq_iff _ _ hd hd₀).2
          ((Q.bindPoint_eq_iff_boundClass hd hd₀).2 (Q.boundClass_classRep _))
      · rintro ⟨z, -, rfl⟩
        obtain ⟨i, l, h⟩ := (turned_corner_iff Q.word).2 ⟨Q.classRep z, rfl⟩
        exact ⟨i, l, by rw [h]⟩
    · obtain ⟨z, hz⟩ := (turned_corner_iff Q.word).1 ⟨i, l, rfl⟩
      exact endPoint_notMem z (hz ▸ hin)
  rw [hall, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp
  ring

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end
