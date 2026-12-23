/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Moves
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Realisation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Lift

/-!
# Where the collars meet one another and the squeezed book

Collars of one segment or of separate segments have equal points in the book cut along the
rectangles only at their pinches: the points of the inner end over the edge of the segment and
over the boundary of the page inside it.  With the squeezed book a collar shares exactly its
inner end.

## Main definitions

* `FieldTheoryResults.PinchCollar.Segment.bookPlace`: the place of a point of a moving sheet.
* `FieldTheoryResults.PinchCollar.Segment.pinched`: the pinches.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.eq_or_pinched`: one collar.
* `FieldTheoryResults.PinchCollar.Segment.pinched_of_apart`: two collars.
* `FieldTheoryResults.PinchCollar.Segment.collarMap_mem_range_iff`: a collar and the squeezed book.
-/

open Set Function
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Segment

variable {n : ℕ} (s : Segment n) (w : List (Fin (n - 1) × Bool))

/-- The place in the page times the interval of a point of a moving sheet. -/
def bookPlace (e : Bool) (z : {x : page n // s.gauge (s.coord x) ≤ 1} × Icc (0 : ℝ) 1) :
    page n × Icc (0 : ℝ) 1 :=
  bif e then (s.movedPoint z, s.stepTime z)
  else ((pageMonodromyHomeo w).symm (s.movedPoint z), unitInterval.symm (s.stepTime z))

/-- The pinches of the collar: its inner end over the edge and over the boundary inside. -/
def pinched : Set (s.doublePattern w).Space :=
  {p | p.1.2 = 0 ∧ (s.gauge (s.coord p.1.1.1.1) = 1 ∨ (s.doublePattern w).moved p.1.1 = 0)}

/-- A point of a closed segment and inside a separate one there is none. -/
theorem not_gauge_lt_of_apart {s' : Segment n}
    (hsep : s.first + s.size ≤ s'.first ∨ s'.first + s'.size ≤ s.first) {y : page n}
    (h : s'.gauge (s'.coord y) ≤ 1) : ¬s.gauge (s.coord y) < 1 := fun hlt => by
  obtain ⟨i, hi, q, e⟩ := (s'.gauge_le_one_iff_exists [] y).1 h
  exact (notMem_segmentOpen_iff []).2
    ⟨i, Finset.disjoint_right.1 (disjoint_segmentTriangles hsep) hi, q, e⟩
    ((s.mem_segmentOpen_iff [] y).2 hlt)

/-- Every point of the collar is over a point of a sheet and a time. -/
theorem exists_sheet_eq (p : (s.doublePattern w).Space) :
    ∃ e x σ, s.collarPoint w (s.sheet e x, σ) = p := by
  obtain ⟨⟨z, σ⟩, rfl⟩ := s.surjective_collarPoint w p
  obtain ⟨⟨y, t⟩, hy, ht⟩ := z
  refine ⟨decide (0 ≤ t), ⟨y, hy⟩, σ, congrArg (fun z => s.collarPoint w (z, σ))
    (Subtype.ext (Prod.ext rfl ?_))⟩
  show (bif decide (0 ≤ t) then (1 : ℝ) else -1) * (1 - s.gauge (s.coord y)) = t
  change |t| = 1 - s.gauge (s.coord y) at ht
  rw [← ht]
  rcases le_or_gt 0 t with h | h
  · simp [h, abs_of_nonneg h]
  · simp [not_le.2 h, abs_of_neg h]

variable {w} {R : Set (page n)}
  (hR : ∀ y : page n, s.gauge (s.coord y) ≤ 1 → (y ∈ R ↔ s.rect (s.coord y) < 1))

/-- A point of a sheet in the book. -/
theorem collarMap_collarPoint (e : Bool) (x : {x : page n // s.gauge (s.coord x) ≤ 1})
    (σ : Icc (0 : ℝ) 1) :
    s.collarMap w (fun y hy => (hR y hy).1) (s.collarPoint w (s.sheet e x, σ)) =
      cutQuot w R (s.bookPlace w e (x, σ)) := by
  rw [s.collarMap_sheet w]
  cases e <;> rfl

/-- The place of a sheet by its point and its time. -/
theorem bookPlace_spec (e : Bool) (z : {x : page n // s.gauge (s.coord x) ≤ 1} × Icc (0 : ℝ) 1) :
    (e = true ∧ s.bookPlace w e z = (s.movedPoint z, s.stepTime z) ∧
        ((s.bookPlace w e z).2 : ℝ) ≤ 1 / 4) ∨
      (e = false ∧ pageMonodromy w (s.bookPlace w e z).1 = s.movedPoint z ∧
        ((s.bookPlace w e z).2 : ℝ) = 1 - s.stepTime z ∧
        3 / 4 ≤ ((s.bookPlace w e z).2 : ℝ)) := by
  have ht : (s.stepTime z : ℝ) ≤ 1 / 4 := by
    obtain ⟨h₀, h₁⟩ := s.depth_mem z.1.1
    rw [s.stepTime_coe]
    nlinarith [z.2.2.1, z.2.2.2]
  cases e
  · refine Or.inr ⟨rfl, pageMonodromy_symm_apply w _, rfl, ?_⟩
    show 3 / 4 ≤ 1 - (s.stepTime z : ℝ)
    linarith
  · exact Or.inl ⟨rfl, rfl, ht⟩

/-- **A sheet is on the boundary of the page only at a pinch.** -/
theorem pinched_of_notMem_innerPage {e : Bool} {x : {x : page n // s.gauge (s.coord x) ≤ 1}}
    {σ : Icc (0 : ℝ) 1} (h : (s.bookPlace w e (x, σ)).1 ∉ innerPage n) :
    s.collarPoint w (s.sheet e x, σ) ∈ s.pinched w := by
  have hP : s.movedPoint (x, σ) ∉ innerPage n := by
    rcases s.bookPlace_spec (w := w) e (x, σ) with ⟨-, he, -⟩ | ⟨-, he, -⟩
    · rwa [he] at h
    · rw [← he]
      exact fun hin => h ((monodromy_mem_pageInterior_iff w).1 hin)
  rcases eq_or_lt_of_le σ.2.1 with hσ | hσ
  · obtain rfl : σ = 0 := Subtype.ext hσ.symm
    rw [s.movedPoint_zero] at hP
    refine ⟨show ((0 : Icc (0 : ℝ) 1) : ℝ) * _ = 0 by simp, ?_⟩
    rcases x.2.lt_or_eq with hx | hx
    · exact Or.inr ((s.moved_eq_zero_iff w (s.sheet e x)).2 ⟨hP, hx⟩)
    · exact Or.inl hx
  · have hlt := s.gauge_movedPoint_lt x hσ
    obtain ⟨k, ⟨h₁, h₂⟩, hk⟩ := exists_circle_of_mem_segmentOpen w
      ((s.mem_segmentOpen_iff w _).2 hlt) hP
    have hle : ‖((s.movedPoint (x, σ) : page n) : ℂ) - k.val‖ ≤ 1 / 10 := by linarith
    have hcore := s.rect_le_core h₁ h₂ hle
    rw [← s.coord_of_near hle, s.coord_movedPoint, s.rect_radialPush_le_iff σ.2] at hcore
    rw [s.movedPoint_of_core hcore] at hP
    have hm := (s.moved_eq_zero_iff w (s.sheet e x)).2 ⟨hP, s.gauge_lt_one_of_core hcore⟩
    exact ⟨show (σ : ℝ) * (s.doublePattern w).moved (s.sheet e x) = 0 by rw [hm, mul_zero],
      Or.inr hm⟩

/-- Inside the segment only the start of the move has the depth of the moved point. -/
theorem stepTime_lt_depth (x : {x : page n // s.gauge (s.coord x) ≤ 1}) {σ : Icc (0 : ℝ) 1}
    (hσ : 0 < (σ : ℝ)) : (s.stepTime (x, σ) : ℝ) < s.depth (s.movedPoint (x, σ)) := by
  rw [s.stepTime_coe, s.depth_eq_of_gauge_le x.2,
    s.depth_eq_of_gauge_le (s.gauge_movedPoint_le x σ)]
  have := s.weight_lt_of_pos x hσ
  linarith

include hR in
/-- Glued at the ends, a point of a sheet is on the edge. -/
theorem gauge_eq_one_of_glued {x : {x : page n // s.gauge (s.coord x) ≤ 1}} {σ : Icc (0 : ℝ) 1}
    (ht : (s.stepTime (x, σ) : ℝ) = 0) (hP : s.movedPoint (x, σ) ∉ R) :
    s.gauge (s.coord x.1) = 1 := by
  rw [s.stepTime_coe, mul_eq_zero] at ht
  rcases ht with ht | ht
  · have hr := mt (hR _ (s.gauge_movedPoint_le x σ)).2 hP
    rw [s.coord_movedPoint, show ((σ : ℝ)) = 1 by linarith, not_lt] at hr
    obtain ⟨hle, hiff⟩ := size_radialPush_one s.isSize_rect s.isSize_gauge
      (fun _ => s.gauge_lt_rect) s.core_mem.1 s.core_mem.2 x.2
    exact hiff.1 (le_antisymm hle hr)
  · exact le_antisymm x.2 (not_lt.1 fun h =>
      (s.depth_eq_zero_iff [] x.1).1 ht ((s.mem_segmentOpen_iff [] x.1).2 h))

variable {s' : Segment n}
  (hR' : ∀ y : page n, s'.gauge (s'.coord y) ≤ 1 → (y ∈ R ↔ s'.rect (s'.coord y) < 1))

include hR hR' in
/-- **Equal places of two sheets**: both at pinches, or moved to one point with one depth, in one
copy or from the two edges. -/
theorem cases_of_cutQuot_eq {e e' : Bool} {x : {x : page n // s.gauge (s.coord x) ≤ 1}}
    {x' : {x : page n // s'.gauge (s'.coord x) ≤ 1}} {σ σ' : Icc (0 : ℝ) 1}
    (h : cutQuot w R (s.bookPlace w e (x, σ)) = cutQuot w R (s'.bookPlace w e' (x', σ'))) :
    (s.collarPoint w (s.sheet e x, σ) ∈ s.pinched w ∧
        s'.collarPoint w (s'.sheet e' x', σ') ∈ s'.pinched w) ∨
      (s.movedPoint (x, σ) = s'.movedPoint (x', σ') ∧
        (s.stepTime (x, σ) : ℝ) = s'.stepTime (x', σ') ∧
        (e = e' ∨ (s.gauge (s.coord x.1) = 1 ∧ s'.gauge (s'.coord x'.1) = 1))) := by
  have hs := s.bookPlace_spec (w := w) e (x, σ)
  have hs' := s'.bookPlace_spec (w := w) e' (x', σ')
  rcases (eqvGen_glueOff_iff w R).1 ((cutQuot_eq_iff w R).1 h) with
    h | ⟨h₁, h₀, hμ, hn⟩ | ⟨h₁, h₀, hμ, hn⟩ | ⟨ha, hb, -⟩
  · right
    rcases hs with ⟨rfl, he, ht⟩ | ⟨rfl, he, ht, ht'⟩ <;>
      rcases hs' with ⟨rfl, he', hu⟩ | ⟨rfl, he', hu, hu'⟩
    · rw [he, he'] at h
      exact ⟨(Prod.mk.inj h).1, congrArg Subtype.val (Prod.mk.inj h).2, Or.inl rfl⟩
    · rw [h] at ht
      linarith
    · rw [h] at ht'
      linarith
    · rw [h, he'] at he
      rw [h, hu] at ht
      exact ⟨he.symm, by linarith, Or.inl rfl⟩
  · rcases hs with ⟨rfl, -, ht⟩ | ⟨rfl, he, ht, -⟩
    · linarith
    rcases hs' with ⟨rfl, he', -⟩ | ⟨rfl, -, -, hu'⟩
    swap
    · linarith
    rw [he, he'] at hμ
    rw [he'] at h₀ hn
    rw [h₁] at ht
    have e₁ : (s.stepTime (x, σ) : ℝ) = 0 := by linarith
    exact Or.inr ⟨hμ, e₁.trans h₀.symm, Or.inr ⟨s.gauge_eq_one_of_glued hR e₁ (hμ.symm ▸ hn),
      s'.gauge_eq_one_of_glued hR' h₀ hn⟩⟩
  · rcases hs' with ⟨rfl, -, ht⟩ | ⟨rfl, he', ht, -⟩
    · linarith
    rcases hs with ⟨rfl, he, -⟩ | ⟨rfl, -, -, hu⟩
    swap
    · linarith
    rw [he, he'] at hμ
    rw [he] at h₀ hn
    rw [h₁] at ht
    have e₁ : (s'.stepTime (x', σ') : ℝ) = 0 := by linarith
    exact Or.inr ⟨hμ.symm, h₀.trans e₁.symm, Or.inr ⟨s.gauge_eq_one_of_glued hR h₀ hn,
      s'.gauge_eq_one_of_glued hR' e₁ (hμ.symm ▸ hn)⟩⟩
  · exact Or.inl ⟨s.pinched_of_notMem_innerPage ha, s'.pinched_of_notMem_innerPage hb⟩

/-- **A collar has equal points only at its pinches.** -/
theorem eq_or_pinched {p p' : (s.doublePattern w).Space}
    (h : s.collarMap w (fun y hy => (hR y hy).1) p = s.collarMap w (fun y hy => (hR y hy).1) p') :
    p = p' ∨ (p ∈ s.pinched w ∧ p' ∈ s.pinched w) := by
  obtain ⟨e, x, σ, rfl⟩ := s.exists_sheet_eq w p
  obtain ⟨e', x', σ', rfl⟩ := s.exists_sheet_eq w p'
  rw [s.collarMap_collarPoint hR, s.collarMap_collarPoint hR] at h
  rcases s.cases_of_cutQuot_eq hR hR h with h | ⟨hP, ht, he⟩
  · exact Or.inr h
  rw [s.stepTime_coe, s.stepTime_coe] at ht
  obtain ⟨rfl, rfl⟩ := s.movedPoint_injective hP ht
  exact Or.inl (congrArg (fun z => s.collarPoint w (z, σ))
    (s.sheet_eq_iff.2 ⟨rfl, he.imp id And.left⟩))

include hR' in
/-- **Collars of separate segments have equal points only at their pinches.** -/
theorem pinched_of_apart (hsep : s.first + s.size ≤ s'.first ∨ s'.first + s'.size ≤ s.first)
    {p : (s.doublePattern w).Space} {p' : (s'.doublePattern w).Space}
    (h : s.collarMap w (fun y hy => (hR y hy).1) p =
      s'.collarMap w (fun y hy => (hR' y hy).1) p') :
    p ∈ s.pinched w ∧ p' ∈ s'.pinched w := by
  obtain ⟨e, x, σ, rfl⟩ := s.exists_sheet_eq w p
  obtain ⟨e', x', σ', rfl⟩ := s'.exists_sheet_eq w p'
  rw [s.collarMap_collarPoint hR, s'.collarMap_collarPoint hR'] at h
  rcases s.cases_of_cutQuot_eq hR hR' h with h | ⟨hP, -, -⟩
  · exact h
  have h₁ := not_lt.1 (s.not_gauge_lt_of_apart hsep (hP ▸ s'.gauge_movedPoint_le x' σ'))
  have h₂ := not_lt.1 (s'.not_gauge_lt_of_apart hsep.symm (hP ▸ s.gauge_movedPoint_le x σ))
  obtain rfl : σ = 0 := Subtype.ext (le_antisymm (not_lt.1 fun hσ =>
    (s.gauge_movedPoint_lt x hσ).not_ge h₁) σ.2.1)
  obtain rfl : σ' = 0 := Subtype.ext (le_antisymm (not_lt.1 fun hσ =>
    (s'.gauge_movedPoint_lt x' hσ).not_ge h₂) σ'.2.1)
  rw [s.movedPoint_zero] at h₁
  rw [s'.movedPoint_zero] at h₂
  exact ⟨⟨show ((0 : Icc (0 : ℝ) 1) : ℝ) * _ = 0 by simp, Or.inl (le_antisymm x.2 h₁)⟩,
    ⟨show ((0 : Icc (0 : ℝ) 1) : ℝ) * _ = 0 by simp, Or.inl (le_antisymm x'.2 h₂)⟩⟩

variable {d : C(page n, ℝ)} (hd : ∀ y, 0 ≤ d y ∧ d y ≤ 1 / 4)
  (hd' : ∀ y, s.gauge (s.coord y) ≤ 1 → d y = s.depth y)

include hd hd' in
/-- **A collar shares exactly its inner end with the squeezed book.** -/
theorem collarMap_mem_range_iff (p : (s.doublePattern w).Space) :
    s.collarMap w (fun y hy => (hR y hy).1) p ∈ range ((cutQuot w R).comp (timeLift w d)) ↔
      p.1.2 = 0 := by
  obtain ⟨e, x, σ, rfl⟩ := s.exists_sheet_eq w p
  rw [s.collarMap_collarPoint hR]
  set P := s.movedPoint (x, σ) with hPdef
  have hdP : d P = s.depth P := hd' P (s.gauge_movedPoint_le x σ)
  have hspec := s.bookPlace_spec (w := w) e (x, σ)
  rw [← hPdef] at hspec
  constructor
  · rintro ⟨⟨q, τ⟩, hy⟩
    have hy' := (eqvGen_glueOff_iff w R).1 ((cutQuot_eq_iff w R).1 hy)
    set T := timeLift w d (q, τ) with hT
    have hTq : T.1 = q := rfl
    have hT₁ : d q ≤ (T.2 : ℝ) ∧ (T.2 : ℝ) ≤ 1 - d (pageMonodromy w q) := by
      rw [hT, timeLift_snd w hd]
      obtain ⟨a, b⟩ := hd q
      obtain ⟨a', b'⟩ := hd (pageMonodromy w q)
      constructor <;> nlinarith [τ.2.1, τ.2.2]
    by_contra hne
    have hσ : 0 < (σ : ℝ) := lt_of_le_of_ne σ.2.1 fun h0 => hne <| by
      show (σ : ℝ) * _ = 0
      rw [← h0, zero_mul]
    have hlt := s.stepTime_lt_depth x hσ
    have hin : 0 < s.depth P := lt_of_le_of_lt (s.stepTime (x, σ)).2.1 hlt
    rcases hy' with h | ⟨h₁, h₀, hμ, hn⟩ | ⟨h₁, h₀, hμ, hn⟩ | ⟨-, hb, -⟩
    · rcases hspec with ⟨rfl, he, -⟩ | ⟨rfl, he, ht, -⟩
      · rw [he] at h
        rw [← hTq, h] at hT₁
        change d P ≤ (s.stepTime (x, σ) : ℝ) ∧ _ at hT₁
        linarith [hT₁.1]
      · rw [← h, hTq] at he
        rw [← h] at ht
        linarith [he ▸ hT₁.2]
    · rcases hspec with ⟨rfl, he, -⟩ | ⟨rfl, -, -, hu⟩
      swap
      · linarith
      rw [he, hTq] at hμ
      have : d P ≤ 0 := by
        rw [← show pageMonodromy w q = P from hμ]
        linarith [hT₁.2]
      linarith
    · rcases hspec with ⟨rfl, -, hu⟩ | ⟨rfl, he, -, -⟩
      · linarith
      rw [he, hTq] at hμ
      have : d P ≤ 0 := by
        rw [hμ]
        linarith [hT₁.1]
      linarith
    · exact hne (s.pinched_of_notMem_innerPage hb).1
  · intro h0
    have key : s.collarPoint w (s.sheet e x, σ) = s.collarPoint w (s.sheet e x, 0) :=
      Subtype.ext (Prod.ext rfl (h0.trans (zero_mul _).symm))
    rw [← s.collarMap_collarPoint hR, key, s.collarMap_collarPoint hR]
    have ht : (s.stepTime (x, 0) : ℝ) = d x.1 := by
      rw [s.stepTime_coe, hd' x.1 x.2]
      simp
    cases e
    · refine ⟨((pageMonodromyHomeo w).symm x.1, 1), congrArg (cutQuot w R) (Prod.ext ?_ ?_)⟩
      · exact congrArg (pageMonodromyHomeo w).symm (s.movedPoint_zero x).symm
      · refine Subtype.ext ((timeLift_snd w hd _).trans ?_)
        show _ = 1 - (s.stepTime (x, 0) : ℝ)
        simp only [Icc.coe_one, pageMonodromy_symm_apply, ht]
        ring
    · refine ⟨(x.1, 0), congrArg (cutQuot w R) (Prod.ext (s.movedPoint_zero x).symm ?_)⟩
      refine Subtype.ext ((timeLift_snd w hd _).trans ?_)
      show _ = (s.stepTime (x, 0) : ℝ)
      simp only [Icc.coe_zero, ht]
      ring

end Segment

end FieldTheoryResults.PinchCollar

end
