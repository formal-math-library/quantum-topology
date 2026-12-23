/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.RowLabels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemSum
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.StageDegrees

/-!
# The vertices of the system of a presentation

A corner of a triangle of any stage is one of the vertices of the straight model, which stand
still on the boundary of the page.  So the vertices of the system of a presentation are those of
the first row: the six corners of the rim and two ends of slits for each component.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.vertexPoints_system`: the vertices.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.card_vertexPoints_system`: their number.
-/

open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages

/-- A corner of a triangle of a stage is at the place of its vertex in the first page. -/
theorem coe_stage_vertex {n N : ℕ} {w : List (Fin (n - 1) × Bool)} {s : ℝ}
    {tri : Fin N → Fin 3 → Model.Vertex n} (h : Model.Triangulates (Model.centres w s) tri)
    (i : Fin N) (l : Fin 3) :
    (Model.stage h i (stdSimplex.vertex l) : ℂ) = rowPoint (tri i l) := by
  have hinj := h.tri_injective i
  set q : stdSimplex ℝ (Fin 3) := stdSimplex.vertex l
  have h1 : Model.weight tri i q (tri i l) = 1 := by
    rw [Model.Triangulates.weight_corner hinj]
    simp [q]
  have h0 : ∀ v, v ≠ tri i l → Model.weight tri i q v = 0 := fun v hv => by
    by_contra hne
    obtain ⟨m, hm, hm'⟩ := Model.exists_corner hne
    refine hm' ?_
    have : m ≠ l := fun e => hv (by rw [← hm, e])
    simp [q, this]
  have rim : ∀ j : Fin 6, tri i l = (Model.rimPair n j).1 →
      (Model.stage h i q : ℂ) = rowPoint (tri i l) := fun j hj => by
    have hne := Model.ne_of_mem_rimEdges (Model.rimPair_mem n j)
    have hq : Model.OnEdge tri i q (Model.rimPair n j).1 (Model.rimPair n j).2 := by
      show _ + _ = _
      rw [← hj, h1, h0 _ (hj ▸ hne.symm), add_zero]
    obtain ⟨a, a'⟩ := h.lift_of_rim (Model.rimPair_mem n j) hq
    rw [Model.stage_apply, Model.stagePoint, (Model.norm_turnInv_add_nine w s _).2 a', a,
      hq.point_eq hne, ← hj, h1, h0 _ (hj ▸ hne.symm), one_smul, zero_smul, add_zero, hj]
    fin_cases j <;> rfl
  have slit : ∀ (k : Fin n) (b : Bool), tri i l = (bif b then .rightEnd k else .leftEnd k) →
      (Model.stage h i q : ℂ) = rowPoint (tri i l) := fun k b hj => by
    have hw : Model.weight tri i q (.rightEnd k) = (if b then 1 else 0) ∧
        Model.weight tri i q (.leftEnd k) = (if b then 0 else 1) := by
      cases b
      · replace hj : tri i l = .leftEnd k := hj
        exact ⟨by rw [h0 _ (by simp [hj])]; rfl, by rw [← hj, h1]; rfl⟩
      · replace hj : tri i l = .rightEnd k := hj
        exact ⟨by rw [← hj, h1]; rfl, by rw [h0 _ (by simp [hj])]; rfl⟩
    have hq : Model.OnEdge tri i q (.leftEnd k) (.rightEnd k) := by
      show _ + _ = _
      rw [hw.1, hw.2]
      cases b <;> norm_num
    obtain ⟨a, a'⟩ := h.lift_of_slit hq
    have e := turn_near w k s (o := Model.lift (Model.centres w s) tri i q - Model.centres w s k)
      (by rw [a']; norm_num)
    rw [add_sub_cancel, ← Model.turnInv_eq_iff] at e
    rw [Model.stage_apply, Model.stagePoint, e, a, add_sub_cancel_left, hj, rowPoint_end, hw.1,
      hw.2, endOffset, Complex.real_smul, mul_comm _ Model.slitDir]
    refine congrArg (fun z => (k.val : ℂ) + Model.slitDir * z) ?_
    have hch : ∀ y : ℝ, y ^ 2 = (20⁻¹) ^ 2 → Model.chord y = 0 := fun y hy => by
      rw [Model.chord, Real.sqrt_eq_zero', hy]
      norm_num
    apply Complex.ext <;> cases b <;> simp [Model.opened, Model.rise_zero, neg_div] <;>
      simp [hch _ rfl, hch (-20⁻¹) (neg_sq _)]
  cases hv : tri i l with
  | top => exact hv ▸ rim 0 hv
  | leftUp => exact hv ▸ rim 1 hv
  | leftDown => exact hv ▸ rim 2 hv
  | bottom => exact hv ▸ rim 3 hv
  | rightDown => exact hv ▸ rim 4 hv
  | rightUp => exact hv ▸ rim 5 hv
  | leftEnd k => exact hv ▸ slit k false hv
  | rightEnd k => exact hv ▸ slit k true hv

/-- **A corner of a triangle of a stage** is at the place of a vertex, on the boundary. -/
theorem exists_tri_vertex {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : ℕ}
    (hk : k ≤ (bookFlips w).length) (i : Fin (4 * (n + 1))) (l : Fin 3) :
    ∃ v : Model.Vertex n, ((bookSchedule w).tri k i (stdSimplex.vertex l) : ℂ) = rowPoint v ∧
      (bookSchedule w).tri k i (stdSimplex.vertex l) ∉ innerPage n := by
  let hr := bookSchedule w
  set σ := turnover (after (rowTable n) ((bookFlips w).take k) i).2
  set p := hr.tri k i (stdSimplex.vertex l)
  have hm : hr.motion k (1, p) = Model.stage (hr.isStage_start hk) i (stdSimplex.vertex (σ l)) := by
    rw [← stdSimplex.map_vertex]
    exact hr.motion_tri hk i _
  have hout : hr.motion k (1, p) ∉ innerPage n := by
    rw [hm, ← Model.isBound_iff_notMem]
    exact isBound_of_weight_eq_one (u := anticlockwise (after (rowTable n)
      ((bookFlips w).take k) i) (σ l)) (by
      rw [Model.Triangulates.weight_corner
        (Model.Triangulates.tri_injective (hr.isStage_start hk) i)]
      simp)
  have hp : p ∉ innerPage n := fun h =>
    hout (((hr.isFixedIsotopy_motion k).mem_innerPage_iff 1 _).2 h)
  refine ⟨anticlockwise (after (rowTable n) ((bookFlips w).take k) i) (σ l), ?_, hp⟩
  rw [← (hr.isFixedIsotopy_motion k).fixed 1 _ hp, hm]
  exact coe_stage_vertex (hr.isStage_start hk) i (σ l)

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t d o g) [T2Space M] {C : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {B : Set M} (hB : B = ∅)

open scoped Classical in
/-- **The vertices of the system of a presentation** are the classes of the corners of the row. -/
theorem vertexPoints_system :
    (P.system hh hB).vertexPoints =
      Finset.univ.image fun z : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) =>
        P.vertexPoint (classVertex z) := by
  set L := (bookLayering w).withHeights hh
  have hf := P.isBookMap_bookMap
  have corner : ∀ {k : ℕ} (hk : k ≤ L.flips) (i : Fin L.size) (l : Fin 3),
      ∃ z, L.stageMap hf k i (stdSimplex.vertex l) = P.vertexPoint (classVertex (w := w) z) := by
    intro k hk i l
    obtain ⟨v, hv, hout⟩ := exists_tri_vertex w hk i l
    have e : L.stageMap hf k i (stdSimplex.vertex l) = P.vertexPoint v :=
      ((hf.collapse _ hout _ _).trans (P.bookMap_zero _)).trans
        (congrArg (fun p => P.quot (p, _)) (Subtype.ext hv))
    rw [e]
    have hend : ∀ (k : Fin n) b,
        ∃ z, P.vertexPoint (bif b then .rightEnd k else .leftEnd k) =
          P.vertexPoint (classVertex (w := w) z) := fun k b => ⟨_, P.vertexPoint_end k b⟩
    cases v with
    | top => exact ⟨.inl 0, rfl⟩
    | leftUp => exact ⟨.inl 1, rfl⟩
    | leftDown => exact ⟨.inl 2, rfl⟩
    | bottom => exact ⟨.inl 3, rfl⟩
    | rightDown => exact ⟨.inl 4, rfl⟩
    | rightUp => exact ⟨.inl 5, rfl⟩
    | leftEnd k => exact hend k false
    | rightEnd k => exact hend k true
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_vertexPoints]
  constructor
  · rintro ⟨s, i, rfl⟩
    obtain ⟨j, m, hi⟩ : ∃ (j : Fin 4) (m : Fin 3), j.succAbove m = i := by
      revert i
      decide
    subst hi
    obtain ⟨z, hz⟩ := corner (L.stageOf_le (s, j)) (L.stageOf (s, j)).2 m
    refine ⟨z, hz.symm.trans ?_⟩
    rw [← L.cellMap_atFace hf (L.stageOf_le (s, j)) (L.atFace_stageOf (s, j)),
      stdSimplex.map_vertex]
    rfl
  · rintro ⟨z, rfl⟩
    obtain ⟨x, a, hx⟩ : ∃ (x : Index n) (a : Fin 3),
        row x (turnover (rowClockwise x) a) = classVertex (w := w) z := by
      suffices h : ∃ (x : Index n) (a : Fin 3), row x a = classVertex (w := w) z by
        obtain ⟨x, a, hxa⟩ := h
        exact ⟨x, turnover (rowClockwise x) a, by rw [turnover_turnover, hxa]⟩
      rcases z with j | ⟨c, b⟩
      · fin_cases j
        exacts [⟨.inr (.inr true), 2, rfl⟩, ⟨.inr (.inr false), 1, rfl⟩,
          ⟨.inr (.inr false), 2, rfl⟩, ⟨.inr (.inr false), 0, rfl⟩,
          ⟨.inr (.inr true), 0, rfl⟩, ⟨.inr (.inr true), 1, rfl⟩]
      · cases b
        exacts [⟨.inl (c.out, false), 2, rfl⟩, ⟨.inl (c.out, false), 1, rfl⟩]
    obtain ⟨b, hb, -⟩ := L.exists_lower 0 (number n x)
    refine ⟨b.1, b.2.succAbove a, ?_⟩
    rw [← hx, ← P.rowMap_vertex, ← stdSimplex.map_vertex]
    show L.cellMap hf b.1 _ = _
    rw [L.cellMap_atFace hf (Nat.zero_le _) hb]
    refine Eq.trans (congrArg (fun s => P.bookMap (L.tri 0 (number n x) _, s)) (Subtype.ext ?_))
      (P.bookMap_zero _)
    exact (L.stageHeight_coe (Nat.zero_le _) _).trans (L.height_zero _)

open scoped Classical in
/-- **The system of a presentation has `6 + 2 m` vertices** for `m` components. -/
theorem card_vertexPoints_system :
    (P.system hh hB).vertexPoints.card =
      6 + 2 * Fintype.card (ReshetikhinTuraev.Component w) := by
  rw [P.vertexPoints_system hh hB,
    Finset.card_image_of_injective _ P.vertexPoint_classVertex_injective, Finset.card_univ]
  simp [mul_comm]

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
