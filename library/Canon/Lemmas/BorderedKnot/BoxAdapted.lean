/-
The grading of a box product when the inner arcs run through.
-/
import Canon.Lemmas.BorderedKnot.BoxSettled
import Canon.Lemmas.BorderedKnot.GradingLaws

/-!
# The one-manifold of a box product

When every arc of the inner bimodule runs from one of its lines to the other, the arcs of the
outer bimodule, moved along them to the incoming line, are the arcs of the product, and the
product is graded by them.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.isGradedBy_box_of_through`: the product is graded.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- A point of the outer two lines, seen on the lines of the outer bimodule. -/
def pullPoint (WY : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim Sum.inl fun s => Sum.inr ((WY (Sum.inr s)).elim id id)

/-- A point of the lines of the outer bimodule, moved to the outer two lines. -/
def pushPoint (WY : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim Sum.inl fun t => WY (Sum.inl t)

/-- The arcs of the outer bimodule moved along those of the inner one. -/
def throughArcs (WX WY : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  pushPoint WY ∘ WX ∘ pullPoint WY

variable {WX WY : ℕ ⊕ ℕ → ℕ ⊕ ℕ}

/-- Moving to the lines of the outer bimodule and back. -/
theorem pullPoint_spec (hm : IsOrientedMatching m₂ S₂ m₁ S₁ WY) (hr : RunsThrough m₂ m₁ WY)
    {p : ℕ ⊕ ℕ} (hp : p ∈ boundaryPoints m₃ m₁) :
    pullPoint WY p ∈ boundaryPoints m₃ m₂ ∧ pushPoint WY (pullPoint WY p) = p := by
  rcases p with a | s
  · exact ⟨Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.1 hp), rfl⟩
  · have hs := Finset.inr_mem_disjSum.1 hp
    obtain ⟨t, ht⟩ := hr.2 s hs
    obtain ⟨hmem, hinv, -⟩ := hm _ (Finset.inr_mem_disjSum.2 hs)
    rw [ht] at hmem hinv
    simp only [pullPoint, pushPoint, Sum.elim_inr, ht, Sum.elim_inl, id, hinv, and_true]
    exact Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.1 hmem)

/-- Moving to the outer two lines and back. -/
theorem pushPoint_spec (hm : IsOrientedMatching m₂ S₂ m₁ S₁ WY) (hr : RunsThrough m₂ m₁ WY)
    {q : ℕ ⊕ ℕ} (hq : q ∈ boundaryPoints m₃ m₂) :
    pushPoint WY q ∈ boundaryPoints m₃ m₁ ∧ pullPoint WY (pushPoint WY q) = q ∧
      (pushPoint WY q).isLeft = q.isLeft ∧
      (IsUpward S₃ S₁ (pushPoint WY q) ↔ IsUpward S₃ S₂ q) := by
  rcases q with a | t
  · exact ⟨Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.1 hq), rfl, rfl, Iff.rfl⟩
  · have ht := Finset.inr_mem_disjSum.1 hq
    obtain ⟨s, hs⟩ := hr.1 t ht
    obtain ⟨hmem, hinv, -, hor⟩ := hm _ (Finset.inl_mem_disjSum.2 ht)
    rw [hs] at hmem hinv hor
    simp only [pushPoint, pullPoint, Sum.elim_inr, hs, hinv, Sum.elim_inl, id, true_and]
    refine ⟨Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.1 hmem), rfl, ?_⟩
    simp only [IsUpward, Sum.elim_inl, Sum.elim_inr, Sum.isLeft_inl, Sum.isLeft_inr] at hor ⊢
    simpa [iff_comm] using hor

/-- The moved arcs form an oriented matching. -/
theorem isOrientedMatching_through (hX : IsOrientedMatching m₃ S₃ m₂ S₂ WX)
    (hm : IsOrientedMatching m₂ S₂ m₁ S₁ WY) (hr : RunsThrough m₂ m₁ WY) :
    IsOrientedMatching m₃ S₃ m₁ S₁ (throughArcs WX WY) := fun p hp => by
  obtain ⟨hq, hpq⟩ := pullPoint_spec hm hr hp
  obtain ⟨hmem, hinv, hne, hor⟩ := hX _ hq
  obtain ⟨h1, h2, h3, h4⟩ := pushPoint_spec (S₃ := S₃) hm hr hmem
  obtain ⟨-, -, h5, h6⟩ := pushPoint_spec (S₃ := S₃) hm hr hq
  rw [hpq] at h5 h6
  refine ⟨h1, ?_, fun e => hne ?_, ?_⟩
  · simp only [throughArcs, Function.comp_apply, h2, hinv, hpq]
  · have := congrArg (pullPoint WY) e
    simp only [throughArcs, Function.comp_apply, h2] at this
    exact this
  · simp only [throughArcs, Function.comp_apply]
    rw [h3, h4, h5, h6]
    exact hor

open Classical in
/-- The box product with an inner bimodule whose arcs run through is graded by the moved arcs. -/
theorem isGradedBy_box_of_through (hX : X.IsGradedBy WX)
    (hAY : Y.IsGradedBy WY) (hr : RunsThrough m₂ m₁ WY) (hXY : (X.box Y).IsDABimodule) :
    (X.box Y).IsGradedBy (throughArcs WX WY) := by
  obtain ⟨hWX, -, grX, hgX1, hgX2, hgX3⟩ := hX
  obtain ⟨hm, -, grY, hgY1, hgY2, hgY3⟩ := hAY
  set mid : Y.Gen → ℕ ⊕ ℕ → ℚ := fun h => Sum.elim (fun _ => 0) fun t => grY h (Sum.inl t)
    with hmid
  let gr : (X.box Y).Gen → ℕ ⊕ ℕ → ℚ := fun g p => grX g.1.1 (pullPoint WY p) +
    mid g.1.2 (pullPoint WY p) + mid g.1.2 (WX (pullPoint WY p))
  refine ⟨isOrientedMatching_through hWX hm hr, hXY.maslov_op, gr, fun g p hp => ?_, fun g => ?_,
    fun g as h c hc p hp => ?_⟩
  · obtain ⟨hq, -⟩ := pullPoint_spec hm hr hp
    obtain ⟨hmem, hinv, -⟩ := hWX _ hq
    obtain ⟨-, h2, -⟩ := pushPoint_spec (S₃ := S₃) hm hr hmem
    simp only [gr, throughArcs, Function.comp_apply, h2, hinv, hgX1 g.1.1 _ hq]
    ring
  · have hsum : ∑ p ∈ boundaryPoints m₃ m₁, gr g p = ∑ q ∈ boundaryPoints m₃ m₂,
        (grX g.1.1 q + mid g.1.2 q + mid g.1.2 (WX q)) :=
      Finset.sum_nbij' (pullPoint WY) (pushPoint WY) (fun p hp => (pullPoint_spec hm hr hp).1)
        (fun q hq => (pushPoint_spec (S₃ := S₃) hm hr hq).1)
        (fun p hp => (pullPoint_spec hm hr hp).2)
        (fun q hq => (pushPoint_spec (S₃ := S₃) hm hr hq).2.1) fun _ _ => rfl
    have hY2 : ∑ s ∈ Finset.Icc 1 m₁, grY g.1.2 (Sum.inr s) =
        ∑ t ∈ Finset.Icc 1 m₂, grY g.1.2 (Sum.inl t) := by
      refine Finset.sum_nbij' (fun s => (WY (Sum.inr s)).elim id id)
        (fun t => (WY (Sum.inl t)).elim id id) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        obtain ⟨t, ht⟩ := hr.2 s hs
        have := (hm _ (Finset.inr_mem_disjSum.2 hs)).1
        rw [ht] at this
        simpa [ht] using Finset.inl_mem_disjSum.1 this
      · intro t ht
        obtain ⟨s, hs⟩ := hr.1 t ht
        have := (hm _ (Finset.inl_mem_disjSum.2 ht)).1
        rw [hs] at this
        simpa [hs] using Finset.inr_mem_disjSum.1 this
      · intro s hs
        obtain ⟨t, ht⟩ := hr.2 s hs
        have := (hm _ (Finset.inr_mem_disjSum.2 hs)).2.1
        rw [ht] at this
        simp [ht, this]
      · intro t ht
        obtain ⟨s, hs⟩ := hr.1 t ht
        have := (hm _ (Finset.inl_mem_disjSum.2 ht)).2.1
        rw [hs] at this
        simp [hs, this]
      · intro s hs
        obtain ⟨t, ht⟩ := hr.2 s hs
        rw [← hgY1 g.1.2 _ (Finset.inr_mem_disjSum.2 hs), ht]
        rfl
    show X.alexander g.1.1 + Y.alexander g.1.2 = _
    rw [hsum, hgX2, hgY2, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_boundaryPoints_comp hWX (mid g.1.2)]
    simp only [boundaryPoints, Finset.sum_disjSum, hY2, hmid, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const_zero, zero_add]
    ring
  · obtain ⟨steps, hfl, hpath, hx⟩ := exists_steps_of_box hc
    have hmain := hgX3 _ _ _ c hx (pullPoint WY p) (pullPoint_spec hm hr hp).1
    obtain ⟨hq, hpq⟩ := pullPoint_spec hm hr hp
    set q := pullPoint WY p
    have key : ∀ q' ∈ boundaryPoints m₃ m₂,
        mid g.1.2 q' + Sum.elim (fun t => if t ∈ S₃ then (-1 : ℚ) else 1)
            (fun t => if t ∈ S₁ then -1 else 1) (pushPoint WY q') *
              Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2) (pushPoint WY q') =
          mid h.1.2 q' + Sum.elim (fun t => if t ∈ S₃ then (-1 : ℚ) else 1)
            (fun t => if t ∈ S₂ then -1 else 1) q' *
              Sum.elim (fun _ => 0) (fun t => (inputWeight (Y.outputsOf steps) t : ℚ) / 2) q' := by
      rintro (a | t) hq'
      · simp [hmid, pushPoint]
      · obtain ⟨s, hs⟩ := hr.1 t (Finset.inr_mem_disjSum.1 hq')
        have := through_balance hgY3 (Finset.inr_mem_disjSum.1 hq') hs steps _ _ hpath
        rw [hfl] at this
        simpa [hmid, pushPoint, hs] using this
    have hout : ∀ q' : ℕ ⊕ ℕ, q' ∈ boundaryPoints m₃ m₂ →
        Sum.elim (fun t => if t ∈ S₃ then (-1 : ℚ) else 1)
            (fun t => if t ∈ S₁ then -1 else 1) (pushPoint WY q') *
              Sum.elim (fun t => (c.totalWeight t : ℚ) / 2) (fun _ => 0) (pushPoint WY q') =
          Sum.elim (fun t => if t ∈ S₃ then (-1 : ℚ) else 1)
            (fun t => if t ∈ S₂ then -1 else 1) q' *
              Sum.elim (fun t => (c.totalWeight t : ℚ) / 2) (fun _ => 0) q' := by
      rintro (a | t) hq'
      · rfl
      · obtain ⟨s, hs⟩ := hr.1 t (Finset.inr_mem_disjSum.1 hq')
        simp [pushPoint, hs]
    have k1 := key q hq
    have k2 := key _ (hWX q hq).1
    have o1 := hout q hq
    have o2 := hout _ (hWX q hq).1
    rw [hpq] at k1 o1
    simp only [gr, throughArcs, Function.comp_apply] at hmain ⊢
    linarith

end BorderedKnot.DAOperations
