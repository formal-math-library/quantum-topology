/-
The sign of moving the annuli of a cell to the front.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Cut

/-!
# The sign of cutting

The exponent `cutSign` counts, with the degrees, the pairs of items of which the second comes
before the first in the normal order: annuli in the order of their circles, then all other items.

* `ChainFactorization.CellList.cutSign_map`: it depends on degrees and places only.
* `ChainFactorization.CellList.negOnePow_cutSign_exchange`: the exchange of two neighbours.
* `ChainFactorization.CellList.cutSign_replace`: items behind all annuli may be replaced.
* `ChainFactorization.CellList.cutSign_graft`: a grafted cell is in normal order.
-/

universe u

namespace ChainFactorization.CellList

variable {L : Type u} {α β : OpenClosedBoundary L} {d : ℤ}

/-- The degree of the items before the place `r` in the normal order. -/
def degreeBelow (d : ℤ) (r : ℕ) (l : CellList α β) : ℤ :=
  ((l.filter fun y => decide (cutRank y < r)).map (CellItem.degree d)).sum

/-- The exponent of a list with a first item. -/
theorem cutSign_cons (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen)) (l : CellList α β) :
    cutSign d (x :: l) = x.degree d * degreeBelow d (cutRank x) l + cutSign d l := rfl

/-- The degree below a place is additive. -/
theorem degreeBelow_append (r : ℕ) (l l' : CellList α β) :
    degreeBelow d r (l ++ l') = degreeBelow d r l + degreeBelow d r l' := by
  simp [degreeBelow]

/-- The degree below a place with a first item. -/
theorem degreeBelow_cons (r : ℕ) (x : CellItem L (Fin β.numClosed) (Fin α.numClosed)
    (Fin α.numOpen) (Fin β.numOpen)) (l : CellList α β) :
    degreeBelow d r (x :: l) = (if cutRank x < r then x.degree d else 0) + degreeBelow d r l := by
  unfold degreeBelow
  split_ifs with h <;> simp [h]

/-- Places are at most the number of circles. -/
theorem cutRank_le (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen)) : cutRank x ≤ β.numClosed := by
  cases x with
  | annulus c v => exact c.isLt.le
  | _ => exact le_rfl

/-- A change of items that keeps places and degrees keeps the exponent. -/
theorem cutSign_map {f : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen) → CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen)} (hr : ∀ x, cutRank (f x) = cutRank x)
    (hd : ∀ x, (f x).degree d = x.degree d) (l : CellList α β) :
    cutSign d (l.map f) = cutSign d l := by
  have hb : ∀ r (l : CellList α β), degreeBelow d r (l.map f) = degreeBelow d r l := by
    intro r l
    induction l with
    | nil => rfl
    | cons x l ih => simp [degreeBelow_cons, hr, hd, ih]
  induction l with
  | nil => rfl
  | cons x l ih => simp [cutSign_cons, hr, hd, hb, ih]

/-- The exponent before a tail that is changed without moving degree across places. -/
theorem cutSign_append_congr (pre : CellList α β) {B B' : CellList α β}
    (h : ∀ r ≤ β.numClosed, degreeBelow d r B = degreeBelow d r B') :
    cutSign d (pre ++ B) - cutSign d B = cutSign d (pre ++ B') - cutSign d B' := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
    simp only [List.cons_append, cutSign_cons, degreeBelow_append, h _ (cutRank_le x)]
    linarith

/-- **Exchange of neighbours**: items in different places change the sign by the Koszul rule. -/
theorem negOnePow_cutSign_exchange (pre post : CellList α β) (x y : CellItem L (Fin β.numClosed)
    (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    (cutSign d (pre ++ y :: x :: post)).negOnePow = (cutSign d (pre ++ x :: y :: post)).negOnePow *
      if cutRank x = cutRank y then 1 else (x.degree d * y.degree d).negOnePow := by
  have h := cutSign_append_congr (d := d) pre (B := y :: x :: post) (B' := x :: y :: post)
    fun r _ => by simp only [degreeBelow_cons]; ring
  simp only [cutSign_cons, degreeBelow_cons] at h
  have hc : (-(x.degree d * y.degree d)).negOnePow = (x.degree d * y.degree d).negOnePow :=
    Int.negOnePow_neg _
  rcases lt_trichotomy (cutRank x) (cutRank y) with hlt | heq | hgt
  · rw [if_neg hlt.ne, ← Int.negOnePow_add]
    rw [if_pos hlt, if_neg hlt.not_gt] at h
    congr 1
    linear_combination h
  · rw [if_pos heq, mul_one]
    rw [if_neg heq.not_lt, if_neg (Eq.not_lt heq.symm)] at h
    congr 1
    linear_combination h
  · rw [if_neg hgt.ne', ← hc, ← Int.negOnePow_add]
    rw [if_neg hgt.not_gt, if_pos hgt] at h
    congr 1
    linear_combination h

/-- Items in the last place that have the same degree together may replace each other. -/
theorem cutSign_replace (pre post : CellList α β) {u u' : CellList α β}
    (hu : ∀ x ∈ u, cutRank x = β.numClosed) (hu' : ∀ x ∈ u', cutRank x = β.numClosed)
    (hd : u.degree d = u'.degree d) :
    cutSign d (pre ++ (u ++ post)) = cutSign d (pre ++ (u' ++ post)) := by
  have key : ∀ v : CellList α β, (∀ x ∈ v, cutRank x = β.numClosed) →
      cutSign d (v ++ post) = v.degree d * degreeBelow d β.numClosed post + cutSign d post ∧
        ∀ r ≤ β.numClosed, degreeBelow d r (v ++ post) = degreeBelow d r post := by
    intro v hv
    induction v with
    | nil => simp [CellList.degree]
    | cons x v ih =>
      obtain ⟨h₁, h₂⟩ := ih fun z hz => hv z (List.mem_cons_of_mem _ hz)
      have hx := hv x List.mem_cons_self
      refine ⟨?_, fun r hr => ?_⟩
      · rw [List.cons_append, cutSign_cons, hx, h₂ _ le_rfl, h₁]
        simp only [CellList.degree, List.map_cons, List.sum_cons]
        ring
      · rw [List.cons_append, degreeBelow_cons, if_neg (by omega), h₂ r hr, zero_add]
  obtain ⟨h₁, h₂⟩ := key u hu
  obtain ⟨h₁', h₂'⟩ := key u' hu'
  have := cutSign_append_congr (d := d) pre (B := u ++ post) (B' := u' ++ post)
    fun r hr => (h₂ r hr).trans (h₂' r hr).symm
  rw [h₁, h₁', hd] at this
  linarith

/-- A grafted cell is in normal order. -/
theorem cutSign_graft (w : Fin β.numClosed → List L) (m : CellList α (cutBoundary β w)) :
    cutSign d (graft w m) = 0 := by
  have hrank : ∀ x ∈ m.map (graftItem (α := α) w), cutRank x = β.numClosed := by
    intro x hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    cases z with
    | annulus c v => exact c.elim0
    | openOut j a => simp only [graftItem]; split <;> rfl
    | _ => rfl
  have hzero : ∀ l : CellList α β,
      l.Pairwise (fun x y => cutRank x ≤ cutRank y) → cutSign d l = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨hx, hl⟩ := List.pairwise_cons.1 hl
      have : degreeBelow d (cutRank x) l = 0 := by
        unfold degreeBelow
        rw [List.filter_eq_nil_iff.2 fun y hy => by simpa using hx y hy]
        rfl
      rw [cutSign_cons, this, ih hl, mul_zero, add_zero]
  refine hzero _ (List.pairwise_append.2 ⟨?_, ?_, fun x _ y hy => ?_⟩)
  · rw [graftAnnuli, List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun h => h.le
  · exact List.pairwise_iff_forall_sublist.2 fun {x y} h => by
      rw [hrank x (h.subset (by simp)), hrank y (h.subset (by simp))]
  · exact (cutRank_le x).trans (hrank y hy).ge

end ChainFactorization.CellList
