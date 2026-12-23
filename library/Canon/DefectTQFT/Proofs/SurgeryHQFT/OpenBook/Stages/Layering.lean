/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Binding
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Basic
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Quadrilateral
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Timed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The layering of a closed run

A run along the braid of a word whose last table is the first with the slits renamed is a layering
of the page: the isotopy of the run in time is taken off the stages, the quadrilateral of each flip
is that at the depth of the flip, and the height rises over a quadrilateral by a smooth function
that is positive exactly inside it.  Every point inside the page is inside some quadrilateral when
every triangle meets a flip and every inner edge is cut by one.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.IsCovering`: every triangle and inner edge is flipped.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Schedule.layering`: the layering.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Schedule.isotopy_tri`, `isotopy_quad`: the triangles and
  quadrilaterals along the isotopy.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Schedule.exists_mem_quad`: the quadrilaterals cover.
-/

open Function Set Topology
open scoped ContDiff

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model

variable {n N : ℕ}

/-- The flips cut every inner edge of the table and meet every triangle. -/
structure IsCovering (T : Fin N → Ordered (Vertex n)) (l : List (Flip (Vertex n) N)) : Prop where
  /-- Every triangle meets a flip. -/
  exists_pair : ∀ i, ∃ f ∈ l, ∃ b, f.pair b = i
  /-- Every edge is on the rim, is a slit or is the diagonal that a flip takes away. -/
  exists_cut : ∀ i (m : Fin 3),
    (∃ e ∈ rimEdges n, s(anticlockwise (T i) (m + 1), anticlockwise (T i) (m + 2)) = s(e.1, e.2)) ∨
      (∃ k, s(anticlockwise (T i) (m + 1), anticlockwise (T i) (m + 2)) =
        s(Vertex.leftEnd k, Vertex.rightEnd k)) ∨
      ∃ f ∈ l, s(anticlockwise (T i) (m + 1), anticlockwise (T i) (m + 2)) =
        s(f.vertex (f.order 1), f.vertex (f.order 3))

/-- A point that is one vertex is on the boundary. -/
theorem isBound_of_weight_eq_one {tri : Fin N → Fin 3 → Vertex n} {i : Fin N}
    {q : stdSimplex ℝ (Fin 3)} {u : Vertex n} (h : weight tri i q u = 1) : IsBound tri i q := by
  have hzero : ∀ v, v ≠ u → weight tri i q v = 0 := fun v hv => by
    have hs := (sum_weight (tri := tri) (fun _ => 0) i q
      (s := insert u (insert v (Finset.univ.image (tri i)))) fun m _ => by simp).1
    have hle : ∑ x ∈ ({u, v} : Finset (Vertex n)), weight tri i q x ≤
        ∑ x ∈ insert u (insert v (Finset.univ.image (tri i))), weight tri i q x :=
      Finset.sum_le_sum_of_subset_of_nonneg (by simp [Finset.insert_subset_iff])
        fun x _ _ => weight_nonneg i q x
    rw [hs, Finset.sum_pair hv.symm, h] at hle
    linarith [weight_nonneg (tri := tri) i q v]
  have one : ∀ a b, a ≠ b → (a = u ∨ b = u) → weight tri i q a + weight tri i q b = 1 :=
    fun a b hab => by
      rintro (rfl | rfl)
      · rw [h, hzero b hab.symm, add_zero]
      · rw [h, hzero a hab, zero_add]
  cases u with
  | leftEnd k => exact Or.inr ⟨k, one _ _ (by simp) (Or.inl rfl)⟩
  | rightEnd k => exact Or.inr ⟨k, one _ _ (by simp) (Or.inr rfl)⟩
  | _ =>
    refine Or.inl ?_
    simp [rimEdges, OnEdge, h, hzero]

/-- Barycentric coordinates along an edge of a tetrahedron, on a face through it. -/
theorem exists_edgePoint {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∃ q : stdSimplex ℝ (Fin 3),
      (stdSimplex.map c.succAbove q : stdSimplex ℝ (Fin 4)) a = x ∧
      (stdSimplex.map c.succAbove q : stdSimplex ℝ (Fin 4)) b = 1 - x := by
  let y : stdSimplex ℝ (Fin 4) :=
    ⟨fun m => (if m = a then x else 0) + if m = b then 1 - x else 0,
      fun m => add_nonneg (by split <;> linarith [hx.1]) (by split <;> linarith [hx.2]),
      by simp [Finset.sum_add_distrib]⟩
  obtain ⟨q, hq⟩ := stdSimplex.exists_map_succAbove_eq c y
    (show (if c = a then x else 0) + (if c = b then 1 - x else 0) = 0 by
      simp [hac.symm, hbc.symm])
  exact ⟨q,
    by rw [hq]; show (if a = a then x else 0) + (if a = b then 1 - x else 0) = x; simp [hab],
    by rw [hq]; show (if b = a then x else 0) + (if b = b then 1 - x else 0) = 1 - x
       simp [hab.symm]⟩

variable {w : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)}

namespace Schedule

variable (hr : Schedule w T l)

/-- A triangle of a stage in the increasing order of its corners, on the unmoved page. -/
def tri (k : ℕ) (i : Fin N) : C(stdSimplex ℝ (Fin 3), page n) where
  toFun q := ((hr.isFixedIsotopy_motion (min k l.length)).homeomorph 1).symm
    (stage (hr.isStage_start (min_le_right k l.length)) i
      (stdSimplex.map (turnover (after T (l.take (min k l.length)) i).2) q))
  continuous_toFun := ((hr.isFixedIsotopy_motion _).homeomorph 1).symm.continuous.comp
    ((stage _ i).continuous.comp (stdSimplex.continuous_map _))

theorem motion_tri {k : ℕ} (hk : k ≤ l.length) (i : Fin N) (q : stdSimplex ℝ (Fin 3)) :
    hr.motion k (1, hr.tri k i q) = stage (hr.isStage_start hk) i
      (stdSimplex.map (turnover (after T (l.take k) i).2) q) := by
  have key : ∀ m, m = k → ∀ hm : m ≤ l.length,
      hr.motion k (1, ((hr.isFixedIsotopy_motion m).homeomorph 1).symm
        (stage (hr.isStage_start hm) i
          (stdSimplex.map (turnover (after T (l.take m) i).2) q))) =
        stage (hr.isStage_start hk) i
          (stdSimplex.map (turnover (after T (l.take k) i).2) q) := by
    rintro m rfl hm
    rw [← (hr.isFixedIsotopy_motion m).homeomorph_apply, Homeomorph.apply_symm_apply]
  exact key _ (min_eq_left hk) (min_le_right k l.length)

theorem motion_succ_tri {k : ℕ} (hk : k ≤ l.length) (i : Fin N) (q : stdSimplex ℝ (Fin 3)) :
    hr.motion (k + 1) (1, hr.tri k i q) = stage (hr.isStage_end hk) i
      (stdSimplex.map (turnover (after T (l.take k) i).2) q) :=
  hr.motion_succ hk (hr.motion_tri hk i q)

theorem tri_mem {k : ℕ} (hk : k ≤ l.length) (i : Fin N) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ m, 0 < q m) : hr.tri k i q ∈ innerPage n := by
  rw [← (hr.isFixedIsotopy_motion k).mem_innerPage_iff 1, hr.motion_tri hk]
  refine stage_mem_innerPage _ fun m => ?_
  set σ := turnover (after T (l.take k) i).2
  obtain ⟨m, rfl⟩ := σ.surjective m
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simpa [Finset.sum_filter, σ.injective.eq_iff] using hq m

/-- **Between two windows the isotopy carries a triangle to its stage** at the depth of the
time. -/
theorem isotopy_tri {k : ℕ} (hk : k ≤ l.length) {t : Icc (0 : ℝ) 1}
    (ht : InSpan l.length k t) (i : Fin N) (q : stdSimplex ℝ (Fin 3)) :
    hr.isotopy (t, hr.tri k i q) = stage (hr.isStage_time hk ht) i
      (stdSimplex.map (turnover (after T (l.take k) i).2) q) :=
  hr.isotopy_of_motion hk ht (hr.motion_tri hk i q)

theorem exists_tri_eq {k : ℕ} (hk : k ≤ l.length) (p : page n) : ∃ i q, hr.tri k i q = p := by
  obtain ⟨i, q, e⟩ := exists_stage_eq (hr.isStage_start hk) (hr.motion k (1, p))
  set σ := turnover (after T (l.take k) i).2
  refine ⟨i, stdSimplex.map σ.symm q, ((hr.isFixedIsotopy_motion k).bijective 1).1 ?_⟩
  show hr.motion k (1, _) = hr.motion k (1, p)
  rw [hr.motion_tri hk, ← e]
  refine congrArg _ ?_
  show stdSimplex.map σ (stdSimplex.map σ.symm q) = q
  rw [stdSimplex.map_comp_apply, show (⇑σ ∘ ⇑σ.symm) = id from σ.self_comp_symm,
    stdSimplex.map_id_apply]

theorem after_take_succ {k : ℕ} (hk : k < l.length) :
    after T (l.take (k + 1)) = (l[k]).apply (after T (l.take k)) := by
  rw [← List.take_append_getElem hk, after_append, after_cons, after_nil]

theorem isStage_next {k : ℕ} (hk : k < l.length) :
    Triangulates (centres w (hr.depth (k + 1)))
      fun i => anticlockwise ((l[k]).apply (after T (l.take k)) i) :=
  after_take_succ hk ▸ hr.isStage_start (Nat.succ_le_of_lt hk)

/-- The quadrilateral of a flip at its depth. -/
theorem exists_flipSquare (k : Fin l.length) : ∃ (r : Ratios) (Q : C(Square, page n)),
    (r.coeff 0 • position (centres w (hr.depth (k.1 + 1))) (l[k.1].vertex (l[k.1].order 0)) +
        r.coeff 2 • position (centres w (hr.depth (k.1 + 1))) (l[k.1].vertex (l[k.1].order 2)) =
      r.coeff 1 • position (centres w (hr.depth (k.1 + 1))) (l[k.1].vertex (l[k.1].order 1)) +
        r.coeff 3 • position (centres w (hr.depth (k.1 + 1))) (l[k.1].vertex (l[k.1].order 3))) ∧
    Injective Q ∧ (∀ x ∈ innerSquare, Q x ∈ innerPage n) ∧
    (∀ b q, stage (hr.isStage_end k.isLt.le) (l[k.1].pair b)
        (stdSimplex.map (turnover (l[k.1].lower b).2) q) =
      Q (proj l[k.1].order r (stdSimplex.map (lowerFace l[k.1].order b).succAbove q))) ∧
    ∀ b q, stage (hr.isStage_next k.isLt) (l[k.1].pair b)
        (stdSimplex.map (turnover (l[k.1].upper b).2) q) =
      Q (proj l[k.1].order r (stdSimplex.map (upperFace l[k.1].order b).succAbove q)) := by
  have hv := hr.valid k.isLt
  obtain ⟨r, hrat⟩ := Flip.exists_ratios hv (hr.isStage_end k.isLt.le) (hr.isStage_next k.isLt)
  obtain ⟨Q, hQ⟩ := exists_quad (p := l[k.1].pair) (r := r) hv.injective
    (σ := fun b => turnover (l[k.1].lower b).2) (σ' := fun b => turnover (l[k.1].upper b).2)
    (fun b m => by rw [hv.eq_lower, anticlockwise_turnover]; rfl)
    (fun b m => by rw [Flip.apply_pair hv.pair_ne, anticlockwise_turnover]; rfl)
    (hr.isStage_end k.isLt.le) (hr.isStage_next k.isLt) hrat
  exact ⟨r, Q, hrat, hQ⟩

/-- The ratios of a flip. -/
def ratios (k : Fin l.length) : Ratios :=
  (hr.exists_flipSquare k).choose

/-- At the depth of its flip the diagonals of a quadrilateral cut each other in its ratios. -/
theorem coeff_smul_position (k : Fin l.length) :
    (hr.ratios k).coeff 0 • position (centres w (hr.depth (k.1 + 1)))
          (l[k.1].vertex (l[k.1].order 0)) +
        (hr.ratios k).coeff 2 • position (centres w (hr.depth (k.1 + 1)))
          (l[k.1].vertex (l[k.1].order 2)) =
      (hr.ratios k).coeff 1 • position (centres w (hr.depth (k.1 + 1)))
          (l[k.1].vertex (l[k.1].order 1)) +
        (hr.ratios k).coeff 3 • position (centres w (hr.depth (k.1 + 1)))
          (l[k.1].vertex (l[k.1].order 3)) :=
  (hr.exists_flipSquare k).choose_spec.choose_spec.1

/-- The quadrilateral of a flip on the unmoved page. -/
def quad (k : Fin l.length) : C(Square, page n) :=
  ⟨fun x => ((hr.isFixedIsotopy_motion (k.1 + 1)).homeomorph 1).symm
      ((hr.exists_flipSquare k).choose_spec.choose x),
    ((hr.isFixedIsotopy_motion _).homeomorph 1).symm.continuous.comp (map_continuous _)⟩

theorem motion_quad (k : Fin l.length) (x : Square) :
    hr.motion (k.1 + 1) (1, hr.quad k x) = (hr.exists_flipSquare k).choose_spec.choose x := by
  rw [← (hr.isFixedIsotopy_motion _).homeomorph_apply]
  exact Homeomorph.apply_symm_apply _ _

theorem quad_injective (k : Fin l.length) : Injective (hr.quad k) :=
  ((hr.isFixedIsotopy_motion _).homeomorph 1).symm.injective.comp
    (hr.exists_flipSquare k).choose_spec.choose_spec.2.1

theorem quad_mem (k : Fin l.length) {x : Square} (hx : x ∈ innerSquare) :
    hr.quad k x ∈ innerPage n := by
  rw [← (hr.isFixedIsotopy_motion (k.1 + 1)).mem_innerPage_iff 1, motion_quad]
  exact (hr.exists_flipSquare k).choose_spec.choose_spec.2.2.1 x hx

theorem tri_lower (k : Fin l.length) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    hr.tri k (l[k.1].pair b) q = hr.quad k
      (proj l[k.1].order (hr.ratios k) (stdSimplex.map (lowerFace l[k.1].order b).succAbove q)) := by
  refine ((hr.isFixedIsotopy_motion (k.1 + 1)).bijective 1).1 ?_
  show hr.motion _ (1, _) = hr.motion _ (1, _)
  rw [hr.motion_succ_tri k.isLt.le, motion_quad, (hr.valid k.isLt).eq_lower]
  exact (hr.exists_flipSquare k).choose_spec.choose_spec.2.2.2.1 b q

theorem tri_upper (k : Fin l.length) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    hr.tri (k.1 + 1) (l[k.1].pair b) q = hr.quad k
      (proj l[k.1].order (hr.ratios k) (stdSimplex.map (upperFace l[k.1].order b).succAbove q)) := by
  refine ((hr.isFixedIsotopy_motion (k.1 + 1)).bijective 1).1 ?_
  show hr.motion _ (1, _) = hr.motion _ (1, _)
  have e : after T (l.take (k.1 + 1)) (l[k.1].pair b) = l[k.1].upper b := by
    rw [after_take_succ k.isLt, Flip.apply_pair (hr.valid k.isLt).pair_ne]
  rw [hr.motion_tri (Nat.succ_le_of_lt k.isLt), motion_quad]
  refine Eq.trans ?_ ((hr.exists_flipSquare k).choose_spec.choose_spec.2.2.2.2 b q)
  rw [show (after T (l.take k.1.succ) (l[k.1].pair b)).2 = (l[k.1].upper b).2 from
    congrArg Prod.snd e]
  exact stage_congr rfl _ _
    (congrArg anticlockwise (congrFun (after_take_succ k.isLt) (l[k.1].pair b))) _

/-- **In the window of a flip the isotopy carries its quadrilateral to that at the depth of the
flip**, cut by either diagonal. -/
theorem isotopy_quad (k : Fin l.length) {t : Icc (0 : ℝ) 1}
    (ht : |(l.length : ℝ) * t - (k.1 + 1 / 2)| ≤ 1 / 10) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    hr.isotopy (t, hr.quad k
        (proj l[k.1].order (hr.ratios k) (stdSimplex.map (lowerFace l[k.1].order b).succAbove q))) =
        stage (hr.isStage_end k.isLt.le) (l[k.1].pair b)
          (stdSimplex.map (turnover (l[k.1].lower b).2) q) ∧
      hr.isotopy (t, hr.quad k
        (proj l[k.1].order (hr.ratios k) (stdSimplex.map (upperFace l[k.1].order b).succAbove q))) =
        stage (hr.isStage_next k.isLt) (l[k.1].pair b)
          (stdSimplex.map (turnover (l[k.1].upper b).2) q) := by
  obtain ⟨h₀, h₁⟩ := inSpan_of_window ht
  have hs : hr.time t = hr.depth (k.1 + 1) := staircase_of_window k.isLt ht
  have e : after T (l.take (k.1 + 1)) (l[k.1].pair b) = l[k.1].upper b := by
    rw [after_take_succ k.isLt, Flip.apply_pair (hr.valid k.isLt).pair_ne]
  rw [← hr.tri_lower, ← hr.tri_upper, hr.isotopy_tri k.isLt.le h₀, hr.isotopy_tri k.isLt h₁]
  refine ⟨?_, ?_⟩
  · rw [(hr.valid k.isLt).eq_lower]
    exact stage_congr hs _ _ rfl _
  · rw [e]
    exact stage_congr hs _ _
      (congrArg anticlockwise (congrFun (after_take_succ k.isLt) (l[k.1].pair b))) _

theorem tri_succ (k : Fin l.length) (i : Fin N) (h : ∀ b, l[k.1].pair b ≠ i) :
    hr.tri (k.1 + 1) i = hr.tri k i ∧
      (after T (l.take (k.1 + 1)) i).2 = (after T (l.take k) i).2 := by
  have e : after T (l.take (k.1 + 1)) i = after T (l.take k) i := by
    rw [after_take_succ k.isLt, Flip.apply_of_ne _ _ h]
  refine ⟨ContinuousMap.ext fun q => ?_, by rw [e]⟩
  refine ((hr.isFixedIsotopy_motion (k.1 + 1)).bijective 1).1 ?_
  show hr.motion _ (1, _) = hr.motion _ (1, _)
  rw [hr.motion_tri (Nat.succ_le_of_lt k.isLt), hr.motion_succ_tri k.isLt.le, e]
  exact stage_congr rfl _ _ (congrArg anticlockwise e) _

theorem tri_closing {closing : Fin N → Fin N}
    (hclose : ∀ i, T (closing i) = renameTri (rename (Braid.strandPerm w)) (after T l i))
    (i : Fin N) (q : stdSimplex ℝ (Fin 3)) :
    pageMonodromy w (hr.isotopy (1, hr.tri l.length i q)) = hr.tri 0 (closing i) q := by
  have e₁ := hr.depth_last
  have e₀ := hr.depth_zero
  have hT : after T (l.take l.length) = after T l := by rw [List.take_length]
  have hlast : IsStage (centres w w.length) (after T l) := by
    have h := hr.isStage_end (le_refl l.length)
    rwa [hT, e₁] at h
  have hfirst : IsStage (centres w 0) T := by
    have h := hr.isStage_start (Nat.zero_le l.length)
    rw [e₀, List.take_zero, after_nil] at h
    exact h
  rw [isotopy, hr.motion_succ_tri le_rfl,
    stage_congr e₁ _ hlast (j := i)
      (congrArg (fun t => anticlockwise (t i)) hT),
    pageMonodromy_stage hlast hfirst (j := closing i)
      (by rw [hclose]; rfl)]
  refine ((hr.isFixedIsotopy_motion 0).bijective 1).1 ?_
  show hr.motion 0 (1, _) = hr.motion 0 (1, _)
  rw [hr.motion_tri (Nat.zero_le _), hr.motion_zero]
  simp only [List.take_zero, after_nil]
  rw [show (after T (l.take l.length) i).2 = (T (closing i)).2 by rw [hT, hclose]; rfl]
  exact (stage_congr e₀ _ _ rfl _).symm

theorem tri_eq {k : ℕ} (hk : k ≤ l.length) {i i' : Fin N} {q q' : stdSimplex ℝ (Fin 3)}
    (hq : ∀ m, 0 < q m) (e : hr.tri k i q = hr.tri k i' q') : i = i' ∧ q = q' := by
  have h := hr.isStage_start hk
  have e' := congrArg (fun p => hr.motion k (1, p)) e
  simp only [hr.motion_tri hk] at e'
  set tri := fun j => anticlockwise (after T (l.take k) j)
  set σ := turnover (after T (l.take k) i).2
  have hpos : ∀ m, 0 < edgeCross (position (centres w (hr.depth k))) tri i m
      (point (position (centres w (hr.depth k))) tri i (stdSimplex.map σ q)) :=
    fun m => by
      rw [edgeCross_point]
      refine mul_pos ?_ (h.area_pos i)
      obtain ⟨m, rfl⟩ := σ.surjective m
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      simpa [Finset.sum_filter, σ.injective.eq_iff] using hq m
  rw [point_eq_of_weight_eq _ ((stage_eq_iff h _ _ _ _).1 e').1] at hpos
  obtain rfl : i = i' := by
    have hO : IsOpen {y | ∀ m, 0 < edgeCross (position (centres w (hr.depth k)))
        tri i m y} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun m =>
        isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)
    have := h.isPositive.mem_of_near hO (S := {i})
      (fun y hy _ _ => ⟨i, Finset.mem_singleton_self i, hy⟩) (j := i') hpos
    exact (Finset.mem_singleton.1 this).symm
  refine ⟨rfl, ?_⟩
  have := congrArg (stdSimplex.map σ.symm) (eq_of_stage_eq h e')
  simpa [σ, stdSimplex.map_comp_apply, stdSimplex.map_id_apply] using this

variable (hc : IsCovering T l)

include hc in
/-- **The quadrilaterals cover the inside of the page.** -/
theorem exists_mem_quad {p : page n} (hp' : p ∈ innerPage n) :
    ∃ k, p ∈ hr.quad k '' innerSquare := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, q₀, h₀⟩ := hr.exists_tri_eq (Nat.zero_le l.length) p
  have hproj : ∀ (k : Fin l.length) b q, hr.tri k (l[k.1].pair b) q = p →
      proj l[k.1].order (hr.ratios k) (stdSimplex.map (lowerFace l[k.1].order b).succAbove q) ∉
        innerSquare := fun k b q e hin => hnot k ⟨_, hin, (hr.tri_lower k b q).symm.trans e⟩
  by_cases hall : ∀ m, 0 < q₀ m
  · obtain ⟨f, hf, b, hb⟩ := hc.exists_pair i₀
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    have stay : ∀ k ≤ l.length, hr.tri k i₀ q₀ = p := by
      intro k hk
      induction k with
      | zero => exact h₀
      | succ k ih =>
        have e := ih (Nat.le_of_succ_le hk)
        by_cases hb' : ∃ b, l[k].pair b = i₀
        · obtain ⟨b', hb'⟩ := hb'
          exfalso
          refine hproj ⟨k, hk⟩ b' q₀ (hb' ▸ e) ((proj_mem_innerSquare ..).2 ?_)
          obtain ⟨⟨h₁, h₂⟩, -⟩ := weights_face l[k].order (hr.ratios ⟨k, hk⟩) hall b'
          rw [h₁, zero_add]
          exact h₂
        · rw [not_exists] at hb'
          rw [(hr.tri_succ ⟨k, hk⟩ i₀ hb').1]
          exact e
    refine hproj ⟨j, hj⟩ b q₀ (hb ▸ stay j hj.le) ((proj_mem_innerSquare ..).2 ?_)
    obtain ⟨⟨h₁, h₂⟩, -⟩ := weights_face l[j].order (hr.ratios ⟨j, hj⟩) hall b
    rw [h₁, zero_add]
    exact h₂
  -- a point of an edge
  set W : Vertex n → ℝ := weight (fun j => anticlockwise (T j)) i₀
    (stdSimplex.map (turnover (T i₀).2) q₀) with hW
  have stay : ∀ k ≤ l.length, ∃ i q, hr.tri k i q = p ∧
      weight (fun j => anticlockwise (after T (l.take k) j)) i
        (stdSimplex.map (turnover (after T (l.take k) i).2) q) = W := by
    intro k hk
    induction k with
    | zero => exact ⟨i₀, q₀, h₀, rfl⟩
    | succ k ih =>
      obtain ⟨i, q, e, hWk⟩ := ih (Nat.le_of_succ_le hk)
      have hv := hr.valid (show k < l.length from hk)
      by_cases hb : ∃ b, l[k].pair b = i
      · obtain ⟨b, rfl⟩ := hb
        set y := stdSimplex.map (lowerFace l[k].order b).succAbove q
        have hy := hproj ⟨k, hk⟩ b q e
        rw [proj_mem_innerSquare, lowWeight_face, zero_add, not_lt] at hy
        obtain ⟨b', q', hq'⟩ := exists_upperFace l[k].order (hr.ratios ⟨k, hk⟩) y
          (le_antisymm hy (highWeight_nonneg ..))
        refine ⟨_, q', (hr.tri_upper ⟨k, hk⟩ b' q').trans
          ((congrArg (fun z => hr.quad ⟨k, hk⟩ (proj l[k].order _ z)) hq').trans
            ((hr.tri_lower ⟨k, hk⟩ b q).symm.trans e)), ?_⟩
        rw [← hWk, weight_face (v := l[k].vertex) (a := upperFace l[k].order b') (fun m => ?_),
          weight_face (v := l[k].vertex) (a := lowerFace l[k].order b) (fun m => ?_), hq']
        · rw [hv.eq_lower, anticlockwise_turnover]; rfl
        · rw [after_take_succ hk, Flip.apply_pair hv.pair_ne, anticlockwise_turnover]; rfl
      · rw [not_exists] at hb
        have e' : after T (l.take (k + 1)) i = after T (l.take k) i := by
          rw [after_take_succ hk, Flip.apply_of_ne _ _ hb]
        refine ⟨i, q, by rw [(hr.tri_succ ⟨k, hk⟩ i hb).1]; exact e, ?_⟩
        rw [← hWk, e']
        funext u
        simp only [weight, e']
  -- the edge
  push Not at hall
  obtain ⟨m₀, hm₀⟩ := hall
  have hm₀' : q₀ m₀ = 0 := le_antisymm hm₀ (q₀.2.1 m₀)
  set σ := turnover (T i₀).2
  set m := σ m₀
  set u := anticlockwise (T i₀) (m + 1)
  set v := anticlockwise (T i₀) (m + 2)
  have hstage : IsStage (centres w (hr.depth 0)) T :=
    hr.isStage_start (Nat.zero_le _)
  have hnb : ¬ IsBound (fun j => anticlockwise (T j)) i₀ (stdSimplex.map σ q₀) := fun hb => by
    refine (isBound_iff_notMem hstage _ _).1 hb ?_
    have := hr.motion_tri (Nat.zero_le _) i₀ q₀
    rw [h₀, hr.motion_zero] at this
    exact this ▸ hp'
  have huv : u ≠ v := (hstage.tri_injective i₀).ne
    ((by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m)
  have hsum : W u + W v = 1 := by
    have hz : (stdSimplex.map σ q₀ : stdSimplex ℝ (Fin 3)) m = 0 := by
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      simpa [Finset.sum_filter, σ.injective.eq_iff, m] using hm₀'
    show weight _ i₀ _ u + weight _ i₀ _ v = 1
    simp only [u, v, Triangulates.weight_corner (tri := fun j => anticlockwise (T j))
      (hstage.tri_injective i₀)]
    have h3 := sum_simplex (stdSimplex.map σ q₀)
    have : ∀ m : Fin 3, ∀ x : Fin 3 → ℝ, x m = 0 → x 0 + x 1 + x 2 = 1 →
        x (m + 1) + x (m + 2) = 1 := by
      intro m x hx hs
      fin_cases m <;> simp at hx ⊢ <;> linarith
    exact this m _ hz h3
  have hu : 0 < W u := (weight_nonneg _ _ u).lt_of_ne fun e => hnb
    (isBound_of_weight_eq_one (u := v) (by
      have := hsum
      rw [show W u = 0 from e.symm, zero_add] at this
      exact this))
  have hv : 0 < W v := (weight_nonneg _ _ v).lt_of_ne fun e => hnb
    (isBound_of_weight_eq_one (u := u) (by
      have := hsum
      rw [show W v = 0 from e.symm, add_zero] at this
      exact this))
  rcases hc.exists_cut i₀ m with ⟨e, he, h'⟩ | ⟨k, h'⟩ | ⟨f, hf, h'⟩
  · refine hnb (Or.inl ⟨e, he, ?_⟩)
    rcases Sym2.eq_iff.1 h' with ⟨a, b⟩ | ⟨a, b⟩
    · show W e.1 + W e.2 = 1
      rw [← a, ← b]; exact hsum
    · show W e.1 + W e.2 = 1
      rw [← a, ← b, add_comm]; exact hsum
  · refine hnb (Or.inr ⟨k, ?_⟩)
    rcases Sym2.eq_iff.1 h' with ⟨a, b⟩ | ⟨a, b⟩
    · show W _ + W _ = 1
      rw [← a, ← b]; exact hsum
    · show W _ + W _ = 1
      rw [← a, ← b, add_comm]; exact hsum
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  obtain ⟨i, q, e, hWj⟩ := stay j hj.le
  have hvj := hr.valid hj
  set o := l[j].order
  set x := W (l[j].vertex (o 1))
  have hpair : x + W (l[j].vertex (o 3)) = 1 ∧ 0 < x ∧ 0 < W (l[j].vertex (o 3)) := by
    rcases Sym2.eq_iff.1 h' with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [x, o, ← a, ← b]; exact ⟨hsum, hu, hv⟩
    · simp only [x, o, ← a, ← b]; exact ⟨by rw [add_comm]; exact hsum, hv, hu⟩
  obtain ⟨q', hy₁, hy₃⟩ := exists_edgePoint (o.injective.ne (show (1 : Fin 4) ≠ 3 by decide))
    (o.injective.ne (show (1 : Fin 4) ≠ 0 by decide))
    (o.injective.ne (show (3 : Fin 4) ≠ 0 by decide))
    (x := x) ⟨hpair.2.1.le, by linarith [hpair.1, hpair.2.2]⟩
  set y := stdSimplex.map (o 0).succAbove q'
  have hy : spread l[j].vertex y = W := by
    have hy₀ : y (o 0) = 0 := Model.map_succAbove_apply_self _ _
    have hy₂ : y (o 2) = 0 := by
      have := sum_perm o y
      rw [hy₀, hy₁, hy₃] at this
      linarith
    funext z
    rw [spread, ← Equiv.sum_comp o, Fin.sum_univ_four, hy₀, hy₂, hy₁, hy₃, zero_smul, zero_smul,
      zero_add, add_zero, ← eq_sub_of_add_eq' hpair.1]
    by_cases z₁ : l[j].vertex (o 1) = z
    · rw [if_pos z₁, if_neg (z₁ ▸ hvj.injective.ne (o.injective.ne (by decide)))]
      simp [x, z₁]
    by_cases z₃ : l[j].vertex (o 3) = z
    · rw [if_neg z₁, if_pos z₃]
      simp [z₃]
    rw [if_neg z₁, if_neg z₃, smul_zero, smul_zero, add_zero]
    symm
    by_contra hz
    have hz' : z ∈ ({u, v} : Finset (Vertex n)) := by
      rcases eq_or_eq_of_onEdge (tri := fun j => anticlockwise (T j)) huv
        (show OnEdge _ i₀ (stdSimplex.map σ q₀) u v from hsum) hz with a | a <;> simp [a]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases Sym2.eq_iff.1 h' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hz' with rfl | rfl
    exacts [z₁ a.symm, z₃ b.symm, z₃ a.symm, z₁ b.symm]
  refine hproj ⟨j, hj⟩ false q' ?_ ((proj_mem_innerSquare ..).2 ?_)
  · refine ((hr.isFixedIsotopy_motion j).bijective 1).1 ?_
    show hr.motion j (1, _) = hr.motion j (1, _)
    rw [← e, hr.motion_tri hj.le, hr.motion_tri hj.le, stage_eq_iff]
    have hwt : weight (fun i => anticlockwise (after T (l.take j) i)) (l[j].pair false)
        (stdSimplex.map (turnover (after T (l.take j) (l[j].pair false)).2) q') =
          weight (fun i => anticlockwise (after T (l.take j) i)) i
            (stdSimplex.map (turnover (after T (l.take j) i).2) q) := by
      rw [hWj, weight_face (v := l[j].vertex) (a := o 0) (fun m => ?_), hy]
      rw [hvj.eq_lower, anticlockwise_turnover]
      rfl
    refine ⟨hwt, fun k hk => absurd hk.1 fun hk₁ => ?_⟩
    refine (isBound_iff_notMem (hr.isStage_start hj.le) i
      (stdSimplex.map (turnover (after T (l.take j) i).2) q)).1 (Or.inr ⟨k, ?_⟩) ?_
    · show weight _ i _ _ + weight _ i _ _ = 1
      rw [← hwt]
      exact hk₁
    · rw [← hr.motion_tri hj.le, e, (hr.isFixedIsotopy_motion j).mem_innerPage_iff]
      exact hp'
  · show 0 < lowWeight o (hr.ratios ⟨j, hj⟩) (stdSimplex.map (lowerFace o false).succAbove q') +
      highWeight o (hr.ratios ⟨j, hj⟩) y
    rw [lowWeight_face, zero_add]
    exact lt_min (div_pos (hy₁.symm ▸ hpair.2.1) ((hr.ratios ⟨j, hj⟩).pos 1))
      (div_pos (hy₃.symm ▸ by linarith [hpair.1, hpair.2.2]) ((hr.ratios ⟨j, hj⟩).pos 3))

/-- The rise over one flip. -/
theorem exists_rise (k : Fin l.length) : ∃ β : ℂ → ℝ, ContDiff ℝ ∞ β ∧
    (∀ z, 0 ≤ β z) ∧ ∀ p : page n, β p ≠ 0 ↔ p ∈ hr.quad k '' innerSquare := by
  set still : Set (page n) := ⋃ i : {i // ∀ b, l[k.1].pair b ≠ i}, range (hr.tri k i)
  set C : Set (page n) := still ∪ hr.quad k '' innerSquareᶜ
  have hsq : IsCompact (innerSquareᶜ : Set Square) := by
    have : IsClosed (innerSquareᶜ : Set Square) := by
      rw [isClosed_compl_iff]
      show IsOpen {x : Square | |x.1.1| + |x.1.2| < 1}
      exact isOpen_lt (by fun_prop) continuous_const
    have hK : CompactSpace Square := (isCompact_iff_compactSpace (s := {x : ℝ × ℝ | |x.1| + |x.2| ≤ 1})).1 (by
      refine Metric.isCompact_of_isClosed_isBounded
        (isClosed_le (by fun_prop) continuous_const) ?_
      refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun x hx => ?_
      simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      exact ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) hx,
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) hx⟩)
    exact this.isCompact
  have hC : IsCompact C := (isCompact_iUnion
    fun i : {i // ∀ b, l[k.1].pair b ≠ i} => isCompact_range
      (hr.tri k i.1).continuous).union (hsq.image (hr.quad k).continuous)
  have hCiff : ∀ p ∈ innerPage n, p ∉ C ↔ p ∈ hr.quad k '' innerSquare := fun p hp' => by
    constructor
    · intro hpC
      obtain ⟨i, q, e⟩ := hr.exists_tri_eq k.isLt.le p
      by_cases hb : ∃ b, l[k.1].pair b = i
      · obtain ⟨b, rfl⟩ := hb
        rw [hr.tri_lower] at e
        exact ⟨_, by_contra fun hx => hpC (Or.inr ⟨_, hx, e⟩), e⟩
      · rw [not_exists] at hb
        exact (hpC (Or.inl (mem_iUnion.2 ⟨⟨i, hb⟩, q, e⟩))).elim
    · rintro ⟨x, hx, rfl⟩ (hst | ⟨x', hx', e⟩)
      · obtain ⟨⟨i, hi⟩, q, e⟩ := mem_iUnion.1 hst
        obtain ⟨b₁, q₁, e₁⟩ := exists_proj_lowerFace l[k.1].order (hr.ratios k) x
        obtain ⟨b₂, q₂, e₂⟩ := exists_proj_upperFace l[k.1].order (hr.ratios k) x
        have a₁ := hr.tri_lower k b₁ q₁
        have a₂ := hr.tri_upper k b₂ q₂
        rw [e₁, ← e] at a₁
        rw [e₂, ← e, ← (hr.tri_succ k i hi).1] at a₂
        have w₁ := congrArg (fun p => hr.motion k (1, p)) a₁
        have w₂ := congrArg (fun p => hr.motion (k.1 + 1) (1, p)) a₂
        simp only [hr.motion_tri k.isLt.le, hr.motion_tri (Nat.succ_le_of_lt k.isLt)] at w₁ w₂
        have hv := hr.valid k.isLt
        have hsame : after T (l.take (k.1 + 1)) i = after T (l.take k) i := by
          rw [after_take_succ k.isLt, Flip.apply_of_ne _ _ hi]
        have v₁ := ((stage_eq_iff _ _ _ _ _).1 w₁).1
        have v₂ := ((stage_eq_iff _ _ _ _ _).1 w₂).1
        rw [weight_face (v := l[k.1].vertex) (a := lowerFace l[k.1].order b₁) (fun m => by
          rw [hv.eq_lower, anticlockwise_turnover]; rfl)] at v₁
        rw [weight_face (v := l[k.1].vertex) (a := upperFace l[k.1].order b₂) (fun m => by
          rw [after_take_succ k.isLt, Flip.apply_pair hv.pair_ne, anticlockwise_turnover]; rfl)]
          at v₂
        have hy : stdSimplex.map (lowerFace l[k.1].order b₁).succAbove q₁ =
            stdSimplex.map (upperFace l[k.1].order b₂).succAbove q₂ :=
          stdSimplex.ext (funext fun m => by
            rw [← spread_apply hv.injective _ m, ← spread_apply hv.injective _ m, v₁, v₂]
            simp only [weight, hsame])
        have := (proj_mem_innerSquare l[k.1].order (hr.ratios k) _).1 (e₁.symm ▸ hx)
        rw [lowWeight_face, zero_add, hy, highWeight_face] at this
        exact lt_irrefl _ this
      · exact hx' (hr.quad_injective k e ▸ hx)
  have hO : IsOpen (pageInterior n \ Subtype.val '' C) :=
    (isOpen_pageInterior n).sdiff (hC.image continuous_subtype_val).isClosed
  obtain ⟨β, hsupp, hβ, hrange⟩ := hO.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  refine ⟨β, hβ, fun z => (hrange ⟨z, rfl⟩).1, fun p => ?_⟩
  rw [← Function.mem_support, hsupp]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact (hCiff p h₁).1 fun hpC => h₂ ⟨p, hpC, rfl⟩
  · intro hq
    have hU : p ∈ innerPage n := by
      obtain ⟨x, hx, rfl⟩ := hq
      exact hr.quad_mem k hx
    refine ⟨hU, ?_⟩
    rintro ⟨p', hp'', e⟩
    exact (hCiff p hU).2 hq (Subtype.val_injective e ▸ hp'')

/-- The rise over the flip `k`. -/
def rise (k : Fin l.length) (p : page n) : ℝ :=
  (hr.exists_rise k).choose p

theorem rise_nonneg (k : Fin l.length) (p : page n) : 0 ≤ hr.rise k p :=
  (hr.exists_rise k).choose_spec.2.1 _

theorem rise_ne_zero_iff (k : Fin l.length) (p : page n) :
    hr.rise k p ≠ 0 ↔ p ∈ hr.quad k '' innerSquare :=
  (hr.exists_rise k).choose_spec.2.2 p

theorem continuous_rise (k : Fin l.length) : Continuous (hr.rise k) :=
  (hr.exists_rise k).choose_spec.1.continuous.comp continuous_subtype_val

/-- The height of the stage `k`: its share of the rises. -/
def height (k : ℕ) (p : page n) : ℝ :=
  open scoped Classical in
  if p ∈ innerPage n then
    (∑ j ∈ Finset.univ.filter (fun j : Fin l.length => j.1 < k), hr.rise j p) /
      ∑ j, hr.rise j p
  else 0

include hc in
theorem sum_rise_pos {p : page n} (hp' : p ∈ innerPage n) : 0 < ∑ j, hr.rise j p := by
  obtain ⟨k, hk⟩ := hr.exists_mem_quad hc hp'
  exact Finset.sum_pos' (fun j _ => hr.rise_nonneg j p)
    ⟨k, Finset.mem_univ k, (hr.rise_nonneg k p).lt_of_ne' ((hr.rise_ne_zero_iff k p).2 hk)⟩

theorem height_succ (k : Fin l.length) {p : page n} (hp' : p ∈ innerPage n) :
    hr.height (k.1 + 1) p = hr.height k p + hr.rise k p / ∑ j, hr.rise j p := by
  rw [height, height, if_pos hp', if_pos hp', ← add_div]
  congr 1
  rw [show (Finset.univ.filter fun j : Fin l.length => j.1 < k.1 + 1) =
      insert k (Finset.univ.filter fun j : Fin l.length => j.1 < k.1) by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega,
    Finset.sum_insert (by simp), add_comm]

/-- **The layering of a closed run**, for a monodromy equal to that of the word after the
isotopy. -/
def layering {μ : page n → page n} (hμ : ∀ p, μ p = pageMonodromy w (hr.isotopy (1, p)))
    (closing : Equiv.Perm (Fin N))
    (hclose : ∀ i, T (closing i) = renameTri (rename (Braid.strandPerm w)) (after T l i)) :
    Layering (page n) (innerPage n) μ where
  size := N
  flips := l.length
  tri := hr.tri
  rising k i := (after T (l.take k) i).2
  pair k := l[k.1].pair
  quad := hr.quad
  order k := l[k.1].order
  ratios := hr.ratios
  positive k := l[k.1].positive
  height := hr.height
  closing := closing
  pair_ne k := (hr.valid k.isLt).pair_ne
  tri_succ k i h := hr.tri_succ k i h
  tri_lower := hr.tri_lower
  tri_upper := hr.tri_upper
  rising_lower k b := by rw [(hr.valid k.isLt).eq_lower]; rfl
  rising_upper k b := by
    rw [after_take_succ k.isLt, Flip.apply_pair (hr.valid k.isLt).pair_ne]
    rfl
  tri_closing i q := (hμ _).trans (hr.tri_closing hclose i q)
  rising_closing i := by
    rw [List.take_length, List.take_zero, after_nil, hclose]
    rfl
  tri_mem k hk i _ hq := hr.tri_mem hk i hq
  tri_eq k hk _ _ _ _ hq e := hr.tri_eq hk hq e
  quad_eq k x x' _ e := hr.quad_injective k e
  quad_mem k x hx := hr.quad_mem k hx
  height_zero p := by simp [height]
  height_flips p hp' := by
    rw [height, if_pos hp', show (Finset.univ.filter fun j : Fin l.length => j.1 < l.length) =
      Finset.univ from Finset.filter_true_of_mem fun j _ => j.isLt,
      div_self (hr.sum_rise_pos hc hp').ne']
  height_le_one k _ p := by
    unfold height
    split_ifs with hp'
    · exact (div_le_one (hr.sum_rise_pos hc hp')).2 (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => hr.rise_nonneg j p)
    · exact zero_le_one
  height_le_succ k p := by
    by_cases hp' : p ∈ innerPage n
    · rw [hr.height_succ k hp']
      exact le_add_of_nonneg_right (div_nonneg (hr.rise_nonneg k p)
        (hr.sum_rise_pos hc hp').le)
    · simp [height, hp']
  height_lt_succ_iff k p hp' := by
    rw [hr.height_succ k hp', lt_add_iff_pos_right, ← hr.rise_ne_zero_iff]
    exact ⟨fun h e => h.ne' (by rw [e, zero_div]),
      fun h => div_pos ((hr.rise_nonneg k p).lt_of_ne' h) (hr.sum_rise_pos hc hp')⟩
  height_continuousOn k _ := by
    refine ContinuousOn.congr (f := fun p => (∑ j ∈ Finset.univ.filter
      (fun j : Fin l.length => j.1 < k), hr.rise j p) / ∑ j, hr.rise j p) ?_
      fun p hp' => if_pos hp'
    exact ((continuous_finsetSum _ fun j _ => hr.continuous_rise j).continuousOn).div
      (continuous_finsetSum _ fun j _ => hr.continuous_rise j).continuousOn
      fun p hp' => (hr.sum_rise_pos hc hp').ne'

end Schedule

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
