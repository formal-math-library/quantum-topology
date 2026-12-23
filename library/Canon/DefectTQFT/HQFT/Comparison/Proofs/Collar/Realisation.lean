/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Slits
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.System
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PageDegrees

/-!
# The collar of a segment in the book cut along its rectangle

The upper sheet of the double moves at the start of the book, from the depth of the segment down
to the rectangle at the time `0`; the lower one moves at the end, read through the monodromy.  On
the edge the two are glued, and over the boundary inside the segment nothing moves, so this is a
map of the collar into the book cut along any set that meets the closed segment only inside the
rectangle.

## Main definitions

* `FieldTheoryResults.PinchCollar.Segment.startPoint`, `endPoint`: the moving sheets in the book.
* `FieldTheoryResults.PinchCollar.Segment.collarPoint`: the collar as a quotient of the double times time.
* `FieldTheoryResults.PinchCollar.Segment.collarMap`: the collar in the book.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.collarMap_inner`: the inner end is the squeezed cut.
* `FieldTheoryResults.PinchCollar.Segment.collarMap_outer`: the outer end is over the rectangle at the ends.
-/

open Set Function Topology
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Segment

variable {n : ℕ} (s : Segment n)

/-- The depth that is left at a time of the move. -/
def stepTime : C({x : page n // s.gauge (s.coord x) ≤ 1} × Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
  ⟨fun z => projIcc 0 1 zero_le_one ((1 - (z.2 : ℝ)) * s.depth z.1.1),
    continuous_projIcc.comp ((continuous_const.sub (continuous_subtype_val.comp
      continuous_snd)).mul (s.depth.continuous.comp (continuous_subtype_val.comp continuous_fst)))⟩

/-- It is this depth. -/
theorem stepTime_coe (z : {x : page n // s.gauge (s.coord x) ≤ 1} × Icc (0 : ℝ) 1) :
    (s.stepTime z : ℝ) = (1 - (z.2 : ℝ)) * s.depth z.1.1 := by
  obtain ⟨h₀, h₁⟩ := s.depth_mem z.1.1
  refine congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨?_, ?_⟩) <;>
    nlinarith [z.2.2.1, z.2.2.2]

/-- At the start nothing is moved. -/
theorem movedPoint_zero (x : {x : page n // s.gauge (s.coord x) ≤ 1}) :
    s.movedPoint (x, 0) = x.1 :=
  s.coord_injective (by rw [s.coord_movedPoint]; exact radialPush_zero _)

/-- A point in the core is not moved. -/
theorem movedPoint_of_core {x : {x : page n // s.gauge (s.coord x) ≤ 1}}
    (h : s.rect (s.coord x.1) ≤ s.core) (σ : Icc (0 : ℝ) 1) : s.movedPoint (x, σ) = x.1 :=
  s.coord_injective (by rw [s.coord_movedPoint]; exact radialPush_of_le s.core_mem.1 h _)

/-- On the edge no depth is left, and the moved point is not in the open rectangle. -/
theorem edge_spec {x : {x : page n // s.gauge (s.coord x) ≤ 1}}
    (h : s.gauge (s.coord x.1) = 1) (σ : Icc (0 : ℝ) 1) :
    s.stepTime (x, σ) = 0 ∧ 1 ≤ s.rect (s.coord (s.movedPoint (x, σ))) := by
  refine ⟨Subtype.ext ?_, ?_⟩
  · rw [s.stepTime_coe, (s.depth_eq_zero_iff [] x.1).2 fun hx =>
      ((s.mem_segmentOpen_iff [] _).1 hx).ne h, mul_zero]
    rfl
  · rw [s.coord_movedPoint]
    exact one_le_size_radialPush s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect)
      s.core_mem.1 s.core_mem.2 h σ.2

/-- The moved closed segment stays in it. -/
theorem gauge_movedPoint_le (x : {x : page n // s.gauge (s.coord x) ≤ 1}) (σ : Icc (0 : ℝ) 1) :
    s.gauge (s.coord (s.movedPoint (x, σ))) ≤ 1 := by
  rw [s.coord_movedPoint]
  exact (size_radialPush_le s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) s.core_mem.1
    s.core_mem.2 _ σ.2).trans x.2

variable (w : List (Fin (n - 1) × Bool)) (R : Set (page n))

/-- The sheet moving at the start of the book. -/
def startPoint : C({x : page n // s.gauge (s.coord x) ≤ 1} × Icc (0 : ℝ) 1, CutBook w R) :=
  (cutQuot w R).comp ⟨fun z => (s.movedPoint z, s.stepTime z),
    s.continuous_movedPoint.prodMk s.stepTime.continuous⟩

/-- The sheet moving at the end of the book, read through the monodromy. -/
def endPoint : C({x : page n // s.gauge (s.coord x) ≤ 1} × Icc (0 : ℝ) 1, CutBook w R) :=
  (cutQuot w R).comp
    ⟨fun z => ((pageMonodromyHomeo w).symm (s.movedPoint z), unitInterval.symm (s.stepTime z)),
    ((pageMonodromyHomeo w).symm.continuous.comp s.continuous_movedPoint).prodMk
      (unitInterval.continuous_symm.comp s.stepTime.continuous)⟩

variable {w R}
  (hR : ∀ x : page n, s.gauge (s.coord x) ≤ 1 → x ∈ R → s.rect (s.coord x) < 1)

include hR in
/-- **On the edge the two sheets are glued.** -/
theorem startPoint_eq_endPoint {x : {x : page n // s.gauge (s.coord x) ≤ 1}}
    (h : s.gauge (s.coord x.1) = 1) (σ : Icc (0 : ℝ) 1) :
    s.startPoint w R (x, σ) = s.endPoint w R (x, σ) := by
  obtain ⟨ht, hr⟩ := s.edge_spec h σ
  refine ((cutQuot_eq_iff w R).2 (.rel _ _ (Or.inl ⟨?_, ?_, pageMonodromy_symm_apply w _,
    fun hmem => (hR _ (s.gauge_movedPoint_le x σ) hmem).not_ge hr⟩))).symm
  · simp [ht]
  · simp [ht]

variable (w R)

/-- Over the boundary inside the segment the sheets stand still in the book. -/
theorem still_of_moved_eq_zero {z : s.DoublePoint}
    (h : (s.doublePattern w).moved z = 0) (σ σ' : Icc (0 : ℝ) 1) :
    s.startPoint w R (⟨z.1.1, z.2.1⟩, σ) = s.startPoint w R (⟨z.1.1, z.2.1⟩, σ') ∧
      s.endPoint w R (⟨z.1.1, z.2.1⟩, σ) = s.endPoint w R (⟨z.1.1, z.2.1⟩, σ') := by
  obtain ⟨hb, hg⟩ := (s.moved_eq_zero_iff w z).1 h
  obtain ⟨k, ⟨h₁, h₂⟩, hk⟩ := exists_circle_of_mem_segmentOpen w
    ((s.mem_segmentOpen_iff w _).2 hg) hb
  have hle : ‖((z.1.1 : page n) : ℂ) - k.val‖ ≤ 1 / 10 := by linarith
  have hcore : s.rect (s.coord z.1.1) ≤ s.core := by
    rw [s.coord_of_near hle]
    exact s.rect_le_core h₁ h₂ hle
  constructor <;>
    refine (cutQuot_eq_iff w R).2 (.rel _ _ (Or.inr ⟨?_, ?_⟩)) <;>
    simp only [ContinuousMap.coe_mk, s.movedPoint_of_core (x := ⟨z.1.1, z.2.1⟩) hcore]
  · exact hb
  · exact fun hin => hb
      (pageMonodromy_symm_apply w z.1.1 ▸ (monodromy_mem_pageInterior_iff w).2 hin)

variable {R}

/-- The collar as a quotient of the double times the interval. -/
def collarPoint : C(s.DoublePoint × Icc (0 : ℝ) 1, (s.doublePattern w).Space) where
  toFun z := ⟨(z.1, (z.2 : ℝ) * (s.doublePattern w).moved z.1),
    mul_nonneg z.2.2.1 ((s.doublePattern w).moved_mem z.1).1,
    mul_le_of_le_one_left ((s.doublePattern w).moved_mem z.1).1 z.2.2.2⟩
  continuous_toFun := (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul
    ((s.doublePattern w).moved.continuous.comp continuous_fst))).subtype_mk _

/-- Every point of the collar is over a time. -/
theorem surjective_collarPoint : Surjective (s.collarPoint w) := by
  rintro ⟨⟨z, m⟩, hm₀, hm⟩
  rcases eq_or_ne ((s.doublePattern w).moved z) 0 with h | h
  · refine ⟨(z, 0), Subtype.ext (Prod.ext rfl ?_)⟩
    simp [collarPoint]
    linarith
  · exact ⟨(z, ⟨m / (s.doublePattern w).moved z,
      div_nonneg hm₀ ((s.doublePattern w).moved_mem z).1,
      div_le_one_of_le₀ hm ((s.doublePattern w).moved_mem z).1⟩),
      Subtype.ext (Prod.ext rfl (div_mul_cancel₀ _ h))⟩

/-- The double is compact. -/
theorem compactSpace_doublePoint : CompactSpace s.DoublePoint := by
  have h : IsClosed {z : page n × ℝ |
      s.gauge (s.coord z.1) ≤ 1 ∧ |z.2| = 1 - s.gauge (s.coord z.1)} :=
    (isClosed_le ((s.isSize_gauge.continuous.comp s.continuous_coord).comp continuous_fst)
      continuous_const).inter (isClosed_eq (continuous_snd.abs) (continuous_const.sub
        ((s.isSize_gauge.continuous.comp s.continuous_coord).comp continuous_fst)))
  exact isCompact_iff_compactSpace.1 (((isCompact_univ (X := page n)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset h fun z hz => ⟨mem_univ _,
      abs_le.1 (hz.2.trans_le (sub_le_self _ (s.isSize_gauge.nonneg _)))⟩)

/-- The collar is a quotient of the double times the interval. -/
theorem isQuotientMap_collarPoint : IsQuotientMap (s.collarPoint w) :=
  haveI := s.compactSpace_doublePoint
  IsQuotientMap.of_surjective_continuous (s.surjective_collarPoint w) (s.collarPoint w).continuous

/-- The moving sheets over the double. -/
def sheetsMap : C(s.DoublePoint × Icc (0 : ℝ) 1, CutBook w R) where
  toFun z := if 0 ≤ z.1.1.2 then s.startPoint w R (⟨z.1.1.1, z.1.2.1⟩, z.2)
    else s.endPoint w R (⟨z.1.1.1, z.1.2.1⟩, z.2)
  continuous_toFun := by
    have hc : Continuous fun z : s.DoublePoint × Icc (0 : ℝ) 1 =>
        ((⟨z.1.1.1, z.1.2.1⟩ : {x : page n // s.gauge (s.coord x) ≤ 1}), z.2) :=
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk
        continuous_snd
    refine continuous_if_le continuous_const
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
      ((s.startPoint w R).continuous.comp hc).continuousOn
      ((s.endPoint w R).continuous.comp hc).continuousOn fun z hz => ?_
    refine s.startPoint_eq_endPoint hR ?_ _
    have h := z.1.2.2
    rw [← hz, abs_zero] at h
    linarith

/-- The moving sheets are constant over a point of the collar. -/
theorem factorsThrough_sheetsMap : FactorsThrough (s.sheetsMap w hR) (s.collarPoint w) :=
  fun z z' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨p, σ⟩ := z
    obtain ⟨p', σ'⟩ := z'
    obtain rfl : p = p' := h₁
    rcases eq_or_ne ((s.doublePattern w).moved p) 0 with h₀ | h₀
    · obtain ⟨a, b⟩ := s.still_of_moved_eq_zero w R h₀ σ σ'
      show (if 0 ≤ p.1.2 then _ else _) = (if 0 ≤ p.1.2 then _ else _)
      rw [a, b]
    · rw [Subtype.ext (mul_right_cancel₀ h₀ h₂) (a1 := σ) (a2 := σ')]

/-- **The collar of a segment in the book.** -/
def collarMap : C((s.doublePattern w).Space, CutBook w R) :=
  (s.isQuotientMap_collarPoint w).lift (s.sheetsMap w hR) (s.factorsThrough_sheetsMap w hR)

/-- **A point of a moving sheet in the book.** -/
theorem collarMap_sheet (e : Bool) (x : {x : page n // s.gauge (s.coord x) ≤ 1})
    (σ : Icc (0 : ℝ) 1) : s.collarMap w hR (s.collarPoint w (s.sheet e x, σ)) =
      bif e then s.startPoint w R (x, σ) else s.endPoint w R (x, σ) := by
  refine (DFunLike.congr_fun ((s.isQuotientMap_collarPoint w).lift_comp (s.sheetsMap w hR)
    (s.factorsThrough_sheetsMap w hR)) (s.sheet e x, σ)).trans ?_
  have hx := x.2
  cases e
  · show (if 0 ≤ (-1 : ℝ) * (1 - s.gauge (s.coord x.1)) then _ else _) = _
    split_ifs with h
    · exact s.startPoint_eq_endPoint hR (x := x) (by linarith) σ
    · rfl
  · show (if 0 ≤ (1 : ℝ) * (1 - s.gauge (s.coord x.1)) then _ else _) = _
    rw [if_pos (by linarith)]
    rfl

/-- **The inner end is the squeezed cut.** -/
theorem collarMap_inner (e : Bool) (x : {x : page n // s.gauge (s.coord x) ≤ 1}) :
    s.collarMap w hR ((s.doublePattern w).inner (s.sheet e x)) =
      cutQuot w R (bif e then (x.1, s.stepTime (x, 0))
        else ((pageMonodromyHomeo w).symm x.1, unitInterval.symm (s.stepTime (x, 0)))) := by
  rw [show (s.doublePattern w).inner (s.sheet e x) = s.collarPoint w (s.sheet e x, 0) from
    Subtype.ext (Prod.ext rfl (zero_mul _).symm), s.collarMap_sheet w hR e x 0]
  cases e <;>
    simp only [cond_true, cond_false, startPoint, endPoint, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, s.movedPoint_zero]

/-- **The outer end is over the rectangle at the ends of the book.** -/
theorem collarMap_outer (e : Bool) (x : {x : page n // s.gauge (s.coord x) ≤ 1}) :
    s.collarMap w hR ((s.doublePattern w).outer (s.sheet e x)) =
      cutQuot w R (bif e then (s.movedPoint (x, 1), 0)
        else ((pageMonodromyHomeo w).symm (s.movedPoint (x, 1)), 1)) := by
  have ht : s.stepTime (x, 1) = 0 := Subtype.ext (by rw [s.stepTime_coe]; simp)
  rw [show (s.doublePattern w).outer (s.sheet e x) = s.collarPoint w (s.sheet e x, 1) from
    Subtype.ext (Prod.ext rfl (one_mul _).symm), s.collarMap_sheet w hR e x 1]
  cases e <;>
    simp only [cond_true, cond_false, startPoint, endPoint, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ht, unitInterval.symm_zero]

end Segment

end FieldTheoryResults.PinchCollar

end
