/-
The boundary of a region on the page.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straightened
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Binding
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PagePattern

/-!
# The boundary of a region on the page

The monodromy takes the circle of a hole to that of the next hole of its cycle and fixes the
outer circle.  So two points of the boundary of a region are one point of the book only if they
are equal, when the slots of the region and the two beside it are in different cycles.

## Main results

* `FieldTheoryResults.Orbifold.tri_zero_mem_innerPage`: points over the inside.
* `FieldTheoryResults.Orbifold.slot_mem_of_norm_eq`: the circles that a region meets.
* `FieldTheoryResults.Orbifold.eq_of_eqvGen_monodromy`: boundary points identified by the monodromy.
-/

open Set Function
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (number row rowTable bookSchedule bookFlips slots anticlockwise after turnover gapLeft gapRight)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightDomain)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The turned weights of a point over the first stage. -/
abbrev stageWeights (i : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  stdSimplex.map (turnover (after (rowTable n) ((bookFlips w).take 0) i).2) q

/-- A straight point inside and off the slits is over no boundary point. -/
theorem not_isBound_of_straight {i : Fin (4 * (n + 1))} {q : stdSimplex ℝ (Fin 3)}
    (hz : rowPoint i q ∈ straightDomain (slots n)) :
    ¬ IsBound (fun i => anticlockwise (after (rowTable n) ((bookFlips w).take 0) i)) i
      (stageWeights w i q) := by
  have h := triangulates_first w
  rw [rowPoint_eq_stage w] at hz
  rintro (⟨e, he, hq⟩ | ⟨k, hq⟩)
  · exact ((hexSize_lt_one_iff (slots n) _).1 hz.1 e he).ne' ((h.onEdge_rim_iff i _ he).1 hq)
  · exact hz.2 k ((Cell.mem_slit_iff (slots n) k _).2 ((h.onEdge_slit_iff i _ k).1.1 hq))

/-- **Over a straight point inside and off the slits is an inner point.** -/
theorem tri_zero_mem_innerPage {i : Fin (4 * (n + 1))} {q : stdSimplex ℝ (Fin 3)}
    (hz : rowPoint i q ∈ straightDomain (slots n)) :
    (bookSchedule w).tri 0 i q ∈ innerPage n := by
  set hr := bookSchedule w
  by_contra hb
  refine not_isBound_of_straight w hz ((isBound_iff_notMem (hr.isStage_start (Nat.zero_le _)) i
    _).2 ?_)
  rw [← hr.motion_tri (Nat.zero_le _), hr.motion_zero]
  exact hb

/-- The straight point of an inner point is inside and off the slits. -/
theorem rowPoint_mem_straightDomain {i : Fin (4 * (n + 1))} {q : stdSimplex ℝ (Fin 3)}
    (hp : (bookSchedule w).tri 0 i q ∈ innerPage n) : rowPoint i q ∈ straightDomain (slots n) := by
  set hr := bookSchedule w
  rw [rowPoint_eq_stage w]
  refine Cell.point_mem_straightDomain (triangulates_first w) fun hb => ?_
  rw [isBound_iff_notMem (hr.isStage_start (Nat.zero_le _)), ← hr.motion_tri (Nat.zero_le _),
    hr.motion_zero] at hb
  exact hb hp

/-- Over one straight point inside and off the slits is one point of the page. -/
theorem tri_zero_eq_of_straight {i i' : Fin (4 * (n + 1))} {q q' : stdSimplex ℝ (Fin 3)}
    (hz : rowPoint i q ∈ straightDomain (slots n)) (e : rowPoint i q = rowPoint i' q') :
    (bookSchedule w).tri 0 i q = (bookSchedule w).tri 0 i' q' := by
  set hr := bookSchedule w
  refine ((hr.isFixedIsotopy_motion 0).bijective 1).1 ?_
  show hr.motion 0 (1, _) = hr.motion 0 (1, _)
  rw [hr.motion_tri (Nat.zero_le _), hr.motion_tri (Nat.zero_le _), stage_eq_iff]
  refine ⟨(triangulates_first w).isPositive.weight_eq ?_, fun k hk => ?_⟩
  · rw [← rowPoint_eq_stage w, ← rowPoint_eq_stage w, e]
  · exact absurd (Or.inr ⟨k, hk.1⟩) (not_isBound_of_straight w hz)

variable {g a : ℕ}

/-- **The circles that a region meets**: those of its slots and of the two beside it. -/
theorem slot_mem_of_norm_eq (h : a + g ≤ n) {x : RegionIndex g}
    {q : stdSimplex ℝ (Fin 3)} {k : Fin n}
    (hk : ‖((bookSchedule w).tri 0 (regionTri h x) q : ℂ) - (k : ℕ)‖ = 1 / 20) :
    a ≤ (k : ℕ) + 1 ∧ (k : ℕ) ≤ a + g := by
  set hr := bookSchedule w
  set i := regionTri h x
  set p := stageWeights w i q
  set tri := fun i => anticlockwise (after (rowTable n) ((bookFlips w).take 0) i)
  have hst := hr.isStage_start (Nat.zero_le (bookFlips w).length)
  have hval : ((bookSchedule w).tri 0 i q : ℂ) = lift (slots n) tri i p := by
    rw [show (bookSchedule w).tri 0 i q = hr.motion 0 (1, hr.tri 0 i q) from rfl,
      hr.motion_tri (Nat.zero_le _), stage_apply, stagePoint, hr.depth_zero,
      turnInv_of_nonpos _ le_rfl,
      show centres (Stages.bookWord w) 0 = slots n from funext fun k => Braid.strand_zero _ k]
  rw [hval] at hk
  have h₁ := triangulates_first w
  rcases (h₁.isBound_iff i p).2 (Or.inr ⟨k, hk⟩) with ⟨e, he, hq⟩ | ⟨j, hj⟩
  · exact absurd (h₁.lift_of_rim he hq).2
      (norm_add_nine_lt_of_near (k := k) (by rw [hk]; norm_num)).ne
  · obtain rfl : j = k := by
      by_contra hjk
      have := norm_sub_slot_ge (p := lift (slots n) tri i p) (k := k.val) (δ := 1 / 20) hk.le
        (j := j.val) fun e => hjk (Fin.ext e)
      have hj' : ‖lift (slots n) tri i p - (j : ℕ)‖ = 1 / 20 := (h₁.lift_of_slit hj).2
      linarith
    obtain ⟨l, hl⟩ : ∃ l, p l ≠ 0 := by
      by_contra hall
      push Not at hall
      simpa [hall] using stdSimplex.sum_eq_one p
    have hc := hj.corner_eq (by simp) hl
    simp only [List.take_zero, after, List.foldl_nil, Stages.anticlockwise_rowTable] at hc
    simp only [Stages.rowStage, i, regionTri] at hc
    rcases x with ⟨m, b⟩ | ⟨m, b⟩ <;> simp only [Equiv.symm_apply_apply] at hc <;>
      cases b <;> fin_cases l <;> simp [row, gapLeft, gapRight] at hc <;>
      (try split_ifs at hc) <;> simp [Fin.ext_iff, Fin.val_pred] at hc <;> omega

/-- The outer circle stands still under the monodromy, the circle of a hole goes to the next. -/
theorem monodromy_boundary {p : page n} (hp : p ∉ innerPage n) :
    (∃ k : Fin n, ‖(p : ℂ) - (k : ℕ)‖ = 1 / 20 ∧
        (pageMonodromy w p : ℂ) - (Braid.strandPerm w k : ℕ) = (p : ℂ) - (k : ℕ)) ∨
      ((∀ k : Fin n, ‖(p : ℂ) - (k : ℕ)‖ ≠ 1 / 20) ∧ pageMonodromy w p = p) := by
  by_cases hk : ∃ k : Fin n, ‖(p : ℂ) - (k : ℕ)‖ = 1 / 20
  · obtain ⟨k, hk⟩ := hk
    refine Or.inl ⟨k, hk, ?_⟩
    show monodromy w (p : ℂ) - _ = _
    rw [turn_length_sub_slot (k := k) (by rw [hk]; norm_num), add_sub_cancel_left]
  · push Not at hk
    refine Or.inr ⟨hk, Subtype.ext ?_⟩
    have hout : ‖(p : ℂ) + 9‖ = n + 9 := by
      by_contra hne
      exact hp ⟨lt_of_le_of_ne p.2.1 hne, fun k => lt_of_le_of_ne (p.2.2 k) (hk k).symm⟩
    exact turn_of_notMem_box w _ fun hbox =>
      (norm_add_nine_lt_of_safe hbox.2.1.le hbox.1.le hbox.2.2.le).ne hout

/-- **Boundary points identified by the monodromy**: if their circles are in different cycles
for different slots, they are equal. -/
theorem eq_of_eqvGen_monodromy {S : Set (Fin n)}
    (hS : ∀ k ∈ S, ∀ k' ∈ S, (Braid.strandPerm w).SameCycle k k' → k = k') {p p' : page n}
    (hp : ∀ k : Fin n, ‖(p : ℂ) - (k : ℕ)‖ = 1 / 20 → k ∈ S)
    (hp' : ∀ k : Fin n, ‖(p' : ℂ) - (k : ℕ)‖ = 1 / 20 → k ∈ S)
    (e : Relation.EqvGen (fun a b => a ∉ innerPage n ∧ pageMonodromy w a = b) p p') : p = p' := by
  have huniq : ∀ {z : page n} {k k' : Fin n}, ‖(z : ℂ) - (k : ℕ)‖ = 1 / 20 →
      ‖(z : ℂ) - (k' : ℕ)‖ = 1 / 20 → k = k' := fun {z k k'} hk hk' => by
    by_contra hne
    have := norm_sub_slot_ge (p := (z : ℂ)) (k := k.val) (δ := 1 / 20) hk.le (j := k'.val)
      fun e => hne (Fin.ext e.symm)
    linarith
  let R : page n → page n → Prop := fun a b =>
    (∃ k k' : Fin n, (Braid.strandPerm w).SameCycle k k' ∧ ‖(a : ℂ) - (k : ℕ)‖ = 1 / 20 ∧
      (b : ℂ) - (k' : ℕ) = (a : ℂ) - (k : ℕ)) ∨ a = b
  have hR : R p p' := by
    clear hp hp'
    induction e with
    | rel a b h =>
      rcases monodromy_boundary w h.1 with ⟨k, hk, he⟩ | ⟨-, he⟩
      · exact Or.inl ⟨k, _, ⟨1, by simp⟩, hk, h.2 ▸ he⟩
      · exact Or.inr (he.symm.trans h.2)
    | refl a => exact Or.inr rfl
    | symm a b _ ih =>
      rcases ih with ⟨k, k', hc, hk, he⟩ | rfl
      · exact Or.inl ⟨k', k, hc.symm, he ▸ hk, he.symm⟩
      · exact Or.inr rfl
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨k, k', hc, hk, he⟩ | rfl
      · rcases ih₂ with ⟨l, l', hc', hl, he'⟩ | rfl
        · obtain rfl := huniq (he ▸ hk) hl
          exact Or.inl ⟨k, l', hc.trans hc', hk, he'.trans he⟩
        · exact Or.inl ⟨k, k', hc, hk, he⟩
      · exact ih₂
  rcases hR with ⟨k, k', hc, hk, he⟩ | h
  · obtain rfl := hS k (hp k hk) k' (hp' k' (he ▸ hk)) hc
    exact Subtype.ext (sub_left_injective he).symm
  · exact h

end FieldTheoryResults.Orbifold

end
