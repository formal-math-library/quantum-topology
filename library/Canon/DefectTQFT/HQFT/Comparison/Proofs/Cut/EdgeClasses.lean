/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.InnerSides
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.FreeColourings

/-!
# The classes of edges of the book of a layout cut along its segments

In the cut book of a layout the middles of the sides of the first stage on the boundary are one
exactly along the runs of the strands that enter no input, and the sides of the first stage inside
a segment have one middle each.

## Main definitions

* `FieldTheoryResults.CutBook.bindPoint`: the middle of an edge of the row on the boundary, in the cut book.
* `FieldTheoryResults.CutBook.innerPoint`: the middle of an inner side, in the cut book.

## Main results

* `FieldTheoryResults.CutBook.bindPoint_eq_iff`: the classes on the boundary.
-/

open Set Function

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : CutExterior.Layout w) (d : C(page n, ℝ))

/-- The middle of an edge of the row on the boundary, in the cut book. -/
def bindPoint (x : Fin 6 ⊕ (Fin n × Bool)) :=
  cutBookMap w (R := L.rects) d (bookSchedule w).isotopy (boundMiddle w x, 0)

/-- The middle of an inner side, in the cut book. -/
def innerPoint (s : InnerSide L) :=
  cutBookMap w (R := L.rects) d (bookSchedule w).isotopy (innerMiddle L s, 0)

variable {d} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
  (hd₀ : ∀ p, d p = 0 ↔ p ∉ L.segments)

include hd hd₀

/-- The identifications of the cut book of a layout. -/
theorem cutBookMap_eq_iff {x y : page n × Icc (0 : ℝ) 1} :
    cutBookMap w L.rects d (bookSchedule w).isotopy x =
        cutBookMap w L.rects d (bookSchedule w).isotopy y ↔
      Relation.EqvGen (GlueOff w L.segments) ((bookSchedule w).isotopy (x.2, x.1), x.2)
        ((bookSchedule w).isotopy (y.2, y.1), y.2) :=
  Subtype.ext_iff.trans ((cutQuot_eq_iff w L.rects).trans (eqvGen_glueOff_timeLift_iff w hd hd₀
    L.rects_subset_segments fun _ hx hb => L.mem_rects_of_notMem_innerPage hx hb))

/-- A point inside the segments at the time `0` is alone in its class. -/
theorem eq_of_cutBookMap_zero_eq {P : page n} (hP : P ∈ innerPage n) (hs : P ∈ L.segments)
    {p : page n} {t : Icc (0 : ℝ) 1}
    (e : cutBookMap w L.rects d (bookSchedule w).isotopy (P, 0) =
      cutBookMap w L.rects d (bookSchedule w).isotopy (p, t)) : p = P ∧ (t : ℝ) = 0 := by
  have hH := (bookSchedule w).isFixedIsotopy_isotopy
  have e' := (eqvGen_glueOff_iff w L.segments).1 ((cutBookMap_eq_iff L hd hd₀).1 e)
  simp only [hH.apply_zero] at e'
  rcases e' with e' | ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩
  · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e'
    rw [hH.apply_zero] at e₁
    exact ⟨e₁.symm, rfl⟩
  · exact absurd h (by norm_num)
  · exact absurd hs h
  · exact absurd hP h

/-- A point of the page off the segments at the time `0` is one at the time `1`. -/
theorem exists_cutBookMap_one_eq {P : page n} (hP : P ∈ innerPage n) (hs : P ∉ L.segments) :
    ∃ P', P' ∈ innerPage n ∧ cutBookMap w L.rects d (bookSchedule w).isotopy (P', 1) =
      cutBookMap w L.rects d (bookSchedule w).isotopy (P, 0) := by
  have e := (bookHomeomorph w).apply_symm_apply P
  rw [← bookHomeomorph_apply] at e
  refine ⟨(bookHomeomorph w).symm P,
    ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 _).1
      ((Model.pageMonodromy_mem_innerPage_iff w _).1 (e.symm ▸ hP)),
    (cutBookMap_eq_iff L hd hd₀).2 (.rel _ _ (Or.inl ?_))⟩
  simp only [(bookSchedule w).isFixedIsotopy_isotopy.apply_zero]
  exact ⟨rfl, rfl, e, hs⟩

omit hd hd₀ in
/-- The boundary of the page lies in the segments at the slits of the inputs only. -/
theorem boundMiddle_mem_segments_iff {x : Fin 6 ⊕ (Fin n × Bool)} :
    boundMiddle w x ∈ L.segments ↔ ∃ k b, x = .inr (k, b) ∧ k ∈ range L.slot := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := mem_iUnion.1 h
    obtain ⟨k', hk', e⟩ := exists_circle_of_mem_segmentOpen w hc (boundMiddle_notMem w x)
    rw [coe_boundMiddle] at e
    rcases x with j | ⟨k, b⟩
    · simp only [Sum.elim_inl] at e
      have h := norm_slot_add_ne k' e
      rw [add_sub_cancel] at h
      exact absurd (norm_rimMiddle (n := n) j) h
    · obtain ⟨rfl, -⟩ := slot_add_inj (Model.norm_slitOffset b) e (add_sub_cancel _ _).symm
      dsimp only at hk'
      exact ⟨k, b, rfl, ⟨c, k - L.first c, by omega⟩, Fin.ext (by
        simp [CutExterior.Layout.slot]
        omega)⟩
  · rintro ⟨k, b, rfl, hk⟩
    refine L.rects_subset_segments (L.holesInCut_rects k hk _ ?_)
    rw [coe_boundMiddle]
    simp [Model.norm_slitOffset]

omit hd hd₀ in
/-- The monodromy follows the strands at the slits. -/
theorem iterate_boundMiddle (k : Fin n) (b : Bool) :
    ∀ j, (pageMonodromy w)^[j] (boundMiddle w (.inr (k, b))) =
      boundMiddle w (.inr ((Braid.strandPerm w)^[j] k, b))
  | 0 => rfl
  | j + 1 => by
    rw [iterate_succ_apply', iterate_boundMiddle k b j, pageMonodromy_boundMiddle,
      iterate_succ_apply']

omit hd hd₀ in
/-- A run on the boundary outside the segments follows the strands into slots that are no
inputs. -/
theorem eq_or_strandStep_of_reach {x y : Fin 6 ⊕ (Fin n × Bool)}
    (h : Reach w L.segments (boundMiddle w x) (boundMiddle w y)) :
    (∃ j, x = .inl j ∧ y = .inl j) ∨ ∃ k k' b, x = .inr (k, b) ∧ y = .inr (k', b) ∧
      Relation.EqvGen (StrandStep L) k k' := by
  obtain ⟨j, hj, hout⟩ := h
  rcases x with i | ⟨k, b⟩
  · rw [iterate_fixed (pageMonodromy_rim w
      (by rw [coe_boundMiddle]; exact norm_rimMiddle i))] at hj
    exact Or.inl ⟨i, rfl, (FieldTheoryResults.BookStages.boundMiddle_injective hj).symm⟩
  rw [iterate_boundMiddle] at hj
  obtain rfl := FieldTheoryResults.BookStages.boundMiddle_injective hj
  refine Or.inr ⟨k, _, b, rfl, rfl, ?_⟩
  clear hj
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    refine (ih fun i hi => hout i (Nat.lt_succ_of_lt hi)).trans _ _ _
      (.rel _ _ ⟨(iterate_succ_apply' _ _ _).symm, fun hr => hout j (Nat.lt_succ_self j) ?_⟩)
    rw [iterate_boundMiddle]
    exact (boundMiddle_mem_segments_iff L).2 ⟨_, b, rfl, hr⟩

/-- **The classes on the boundary**: the sides of the rim, and on each side of the slits the runs
of the strands between inputs. -/
theorem bindPoint_eq_iff {x y : Fin 6 ⊕ (Fin n × Bool)} :
    bindPoint L d x = bindPoint L d y ↔
      (∃ j, x = .inl j ∧ y = .inl j) ∨ ∃ k k' b, x = .inr (k, b) ∧ y = .inr (k', b) ∧
        Relation.EqvGen (StrandStep L) k k' := by
  constructor
  · intro e
    have e' := (eqvGen_glueOff_iff w L.segments).1 ((cutBookMap_eq_iff L hd hd₀).1 e)
    simp only [(bookSchedule w).isFixedIsotopy_isotopy.apply_zero] at e'
    rcases e' with e' | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h | h⟩
    · obtain rfl := FieldTheoryResults.BookStages.boundMiddle_injective (Prod.ext_iff.1 e').1
      rcases x with j | ⟨k, b⟩
      · exact Or.inl ⟨j, rfl, rfl⟩
      · exact Or.inr ⟨k, k, b, rfl, rfl, .refl k⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact eq_or_strandStep_of_reach L h
    · rcases eq_or_strandStep_of_reach L h with ⟨j, e₁, e₂⟩ | ⟨k, k', b, e₁, e₂, h⟩
      · exact Or.inl ⟨j, e₂, e₁⟩
      · exact Or.inr ⟨k', k, b, e₂, e₁, h.symm _ _⟩
  · rintro (⟨j, rfl, rfl⟩ | ⟨k, k', b, rfl, rfl, h⟩)
    · rfl
    induction h with
    | rel k k' hk =>
      refine (cutBookMap_eq_iff L hd hd₀).2 ((eqvGen_glueOff_iff w L.segments).2 ?_)
      simp only [(bookSchedule w).isFixedIsotopy_isotopy.apply_zero]
      refine Or.inr (Or.inr (Or.inr ⟨boundMiddle_notMem w _, boundMiddle_notMem w _, Or.inl
        ⟨1, (pageMonodromy_boundMiddle w k b).trans (by rw [hk.1]), fun i hi => ?_⟩⟩))
      obtain rfl : i = 0 := by omega
      rw [zero_add, iterate_one, pageMonodromy_boundMiddle, hk.1, boundMiddle_mem_segments_iff]
      rintro ⟨a, b', e, ha⟩
      have ea : k' = a := congrArg Prod.fst (Sum.inr_injective e)
      exact hk.2 (ea ▸ ha)
    | refl k => rfl
    | symm k k' _ ih => exact ih.symm
    | trans a c e _ _ ih ih' => exact ih.trans ih'

theorem innerPoint_injective : Injective (innerPoint L d) := fun s _ e =>
  innerMiddle_injective L (eq_of_cutBookMap_zero_eq L hd hd₀ (innerMiddle_mem L s).1
    (innerMiddle_mem L s).2 e).1.symm

/-- An inner side is on no boundary class. -/
theorem innerPoint_ne_bindPoint (s : InnerSide L) (x : Fin 6 ⊕ (Fin n × Bool)) :
    innerPoint L d s ≠ bindPoint L d x := fun e =>
  boundMiddle_notMem w x <| (eq_of_cutBookMap_zero_eq L hd hd₀ (innerMiddle_mem L s).1
    (innerMiddle_mem L s).2 e).1 ▸ (innerMiddle_mem L s).1

omit hd hd₀ in
/-- The middles of the first stage on the boundary are those of the row. -/
theorem exists_boundMiddle_iff {P : page n} (hP : P ∉ innerPage n) :
    (∃ i m, stageMiddle (turnedLayering w) 0 i m = P) ↔ ∃ x, boundMiddle w x = P := by
  have hk : n + 1 ≤ (turnedLayering w).flips := Nat.le_add_right _ _
  have hbook : ∀ i m, stageMiddle (turnedLayering w) (n + 1) i m =
      (bookSchedule w).tri 0 i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) := fun i m =>
    congrArg (fun t : C(stdSimplex ℝ (Fin 3), page n) => t _)
      (turnedLayering_middle w (Nat.zero_le _) i).1
  rw [middle_iff_of_notMem hk fun l _ ⟨x, hx, e⟩ => hP (e ▸ (turnedLayering w).quad_mem l x hx)]
  constructor
  · rintro ⟨i, m, rfl⟩
    rw [hbook] at hP ⊢
    exact exists_boundMiddle_eq w (Nat.zero_le _) i
      (Fin.succAbove_right_injective.ne (by decide)) hP
  · rintro ⟨x, rfl⟩
    exact ⟨_, _, hbook _ _⟩

variable [T2Space (CutBook w ∅)]
  [T2Space (range ((cutQuot w L.rects).comp
    ((timeLift w d).comp (isotopyMap (bookSchedule w).isotopy))))]

/-- **The classes of edges of the cut book that are no upper diagonals** are the classes on the
boundary and the inner sides. -/
theorem mem_edgeCentres_and_ne_diag_iff {z} :
    (z ∈ (Layering.cutSystem (isBookMap_turnedBook w) (L.isCutMap hd hd₀)).edgeCentres ∧
      ∀ k, (Layering.cutSystem (isBookMap_turnedBook w) (L.isCutMap hd hd₀)).edgeCentre k
        ((turnedLayering w).order k 0) ((turnedLayering w).order k 2) ≠ z) ↔
      (∃ x, bindPoint L d x = z) ∨ ∃ s, innerPoint L d s = z := by
  have hg := L.isCutMap hd hd₀
  have hf := isBookMap_turnedBook w
  constructor
  · rintro ⟨hz, hne⟩
    obtain ⟨k, hk⟩ | ⟨i, m, rfl⟩ :=
      exists_diag_or_stageMiddle hf hg (isGlued_turnedLayering w) hz
    · exact absurd hk (hne k)
    by_cases hP : stageMiddle (turnedLayering w) 0 i m ∈ innerPage n
    · by_cases hs : stageMiddle (turnedLayering w) 0 i m ∈ L.segments
      · obtain ⟨s, hs⟩ := exists_innerMiddle_eq L hP hs
        exact Or.inr ⟨s, by rw [innerPoint, hs]⟩
      · obtain ⟨P', hP', e⟩ := exists_cutBookMap_one_eq L hd hd₀ hP hs
        obtain ⟨k, hk⟩ := exists_diag_eq_of_pos hf hg (isGlued_turnedLayering w) hP'
          (show (0 : ℝ) < ((1 : Icc (0 : ℝ) 1) : ℝ) from one_pos) (e.symm ▸ hz)
        exact absurd (hk.trans e) (hne k)
    · obtain ⟨x, hx⟩ := (exists_boundMiddle_iff hP).1 ⟨i, m, rfl⟩
      exact Or.inl ⟨x, by rw [bindPoint, hx]⟩
  · rintro (⟨x, rfl⟩ | ⟨s, rfl⟩)
    · obtain ⟨i, m, e⟩ := (exists_boundMiddle_iff (boundMiddle_notMem w x)).2 ⟨x, rfl⟩
      refine ⟨by rw [bindPoint, ← e]; exact stageMiddle_zero_mem_edgeCentres hf hg i m,
        fun k hk => ?_⟩
      obtain ⟨p, t, hp, ht, e', -⟩ := exists_diag_point hf hg k
      have h := hg.factor _ _ (e'.symm.trans hk)
      rcases (hf.eq_iff p hp _ t 0).1 h with ⟨rfl, -⟩ | ⟨-, -, h'⟩ | ⟨h', -⟩
      · exact boundMiddle_notMem w x hp
      · exact boundMiddle_notMem w x (h' ▸ hf.mapsTo hp)
      · linarith
    · refine ⟨stageMiddle_zero_mem_edgeCentres hf hg _ _, fun k hk => ?_⟩
      obtain ⟨p, t, hp, ht, e', -⟩ := exists_diag_point hf hg k
      exact ht.ne' (eq_of_cutBookMap_zero_eq L hd hd₀ (innerMiddle_mem L s).1
        (innerMiddle_mem L s).2 (hk.symm.trans e')).2

end FieldTheoryResults.CutBook

end
