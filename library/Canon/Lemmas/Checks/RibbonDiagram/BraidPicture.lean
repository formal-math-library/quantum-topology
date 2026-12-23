import Canon.Lemmas.Checks.RibbonDiagram.ArcLabels
import Canon.Lemmas.ReshetikhinTuraev.ClosureDiagramLinking

/-!
# The letters and the closing arcs of a braid in the picture of a ribbon graph

The picture of the closure of a braid word is drawn from the bottom to the top: nested cups, the
letters of the word from the last to the first, and one closing arc for each strand, which is a
curl, a crossing and a cap.  This file follows the labels of the strands through the letters and the
closing arcs and counts the crossings.

## Main definitions

* `Checks.BraidPicture.letterEvents`, `Checks.BraidPicture.closingEvents`: the events of the
  letters and of the closing arcs.

## Main results

* `Checks.BraidPicture.exists_letters`: the letters permute the strands and add the signed numbers
  of crossings of the word.
* `Checks.BraidPicture.exists_closing`: the closing arcs join the strands in the reverse order, and
  their curls and crossings cancel.
-/

universe u v

open RibbonDiagramB LinkPicture SweepEvent

namespace Checks.BraidPicture

open Checks.ArcLabels

variable {C : Type u} {K : Type} {n : ℕ}

/-- The events of a braid word, from the bottom: the last letter comes first. -/
def letterEvents : List (Fin (n - 1) × Bool) → List (SweepEvent C)
  | [] => []
  | l :: w => letterEvents w ++ [SweepEvent.cross l.1.val (!l.2)]

/-- Replacing two neighbouring entries of a list. -/
theorem take_append_drop_eq_set {α : Type*} (x y : α) : ∀ (U : List α) (p : ℕ),
    p + 1 < U.length → U.take p ++ x :: y :: U.drop (p + 2) = (U.set p x).set (p + 1) y
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)
  | _ :: _ :: _, 0, _ => by simp
  | a :: b :: U, p + 1, h => by
    have ih := take_append_drop_eq_set x y (b :: U) p (by simpa using h)
    simpa using ih

/-- The row after a crossing of two strands. -/
def crossRow (p f : ℕ) (l : List (LinkStrand C)) (a b : LinkStrand C) : List (LinkStrand C) :=
  (l.set p (f + 1, b.2)).set (p + 1) (f, a.2)

/-- Drawing a crossing, by the entries of the row. -/
theorem draw_cross_of_lt (o : Bool) {p : ℕ} {U : List (LinkStrand C)} (h : p + 1 < U.length)
    (D : List (LinkStrand C)) (s : LinkState C) :
    (SweepEvent.cross p o).draw (U ++ D, s) = (crossRow p s.fresh U U[p] U[p + 1] ++ D,
      (LinkState.cross o U[p] U[p + 1] s).2.2) := by
  have hd : (U ++ D).drop p = U[p] :: U[p + 1] :: (U.drop (p + 2) ++ D) := by
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons h]
    rfl
  have ht : (U ++ D).take p = U.take p := List.take_append_of_le_length (by omega)
  simp only [SweepEvent.draw, hd, ht]
  refine Prod.ext ?_ rfl
  rw [crossRow, ← take_append_drop_eq_set _ _ U p h]
  simp [LinkState.cross]

/-- The arc of the strand at a position of a row. -/
def arc (U : List (LinkStrand C)) (q : ℕ) : ℕ := (U[q]?.map Prod.fst).getD 0

/-- The arc of the strand at a position, for a position of the row. -/
theorem arc_of_lt {U : List (LinkStrand C)} {q : ℕ} (h : q < U.length) : arc U q = U[q].1 := by
  simp [arc, h]

/-- The arcs of the row after a crossing. -/
theorem arc_crossRow {p f : ℕ} {U : List (LinkStrand C)} (a b : LinkStrand C)
    (h : p + 1 < U.length) (q : ℕ) : arc (crossRow p f U a b) q =
      if q = p + 1 then f else if q = p then f + 1 else arc U q := by
  unfold arc crossRow
  rw [List.getElem?_set, List.getElem?_set]
  by_cases h1 : q = p + 1
  · subst h1
    simp [h]
  · by_cases h2 : q = p
    · subst h2
      simp [(Nat.lt_succ_self q).trans h]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- A sum over the pairs of positions, for one letter. -/
theorem sum_ite_crossing [DecidableEq K] (A B : K) (z : Fin n → K) (p : Equiv.Perm (Fin n))
    (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (x y : Fin n)
    (hx : x = p ⟨l.1.val, by omega⟩) (hy : y = p ⟨l.1.val + 1, by omega⟩) :
    (∑ a, ∑ b, if z a = A ∧ z b = B then ReshetikhinTuraev.crossingAux (l :: w) p a b else 0) =
      (∑ a, ∑ b, if z a = A ∧ z b = B then
        ReshetikhinTuraev.crossingAux w (p * Braid.BraidGroup.adjSwap n l.1) a b else 0) +
      ((if z x = A ∧ z y = B then (if l.2 then (1 : ℤ) else -1) else 0) +
        if z y = A ∧ z x = B then (if l.2 then (1 : ℤ) else -1) else 0) := by
  have hxy : x ≠ y := by
    rw [hx, hy]
    intro h
    have := congrArg Fin.val (p.injective h)
    simp at this
  rw [← ReshetikhinTuraev.sum_sum_ite_eq_add hxy
    (fun a b => if z a = A ∧ z b = B then (if l.2 then (1 : ℤ) else -1) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ReshetikhinTuraev.crossingAux, ← hx, ← hy]
  by_cases h : z a = A ∧ z b = B
  · rw [if_pos h, if_pos h, if_pos h, add_comm]
  · rw [if_neg h, if_neg h, if_neg h, ite_self, add_zero]

/-- **The letters of a braid word.**  Drawn above `n` strands directed upwards, the letters permute
the strands and add their signed numbers of crossings. -/
theorem exists_letters (w : List (Fin (n - 1) × Bool)) (U D : List (LinkStrand C))
    (s : LinkState C) (hU : U.length = n) (hup : ∀ a ∈ U, a.2.2 = true) :
    ∃ (U' : List (LinkStrand C)) (s' : LinkState C),
      drawAll (letterEvents w) (U ++ D, s) = (U' ++ D, s') ∧ U'.length = n ∧
        (∀ a ∈ U', a.2.2 = true) ∧ ∀ (K : Type) [DecidableEq K] (lab : ℕ → K),
          IsLabelling lab s' →
            (∀ q : Fin n, lab (arc U' q) = lab (arc U (Braid.strandPerm w q))) ∧
            ∀ (A B : K) (z : Fin n → K) (p : Equiv.Perm (Fin n)),
              (∀ q : Fin n, lab (arc U' q) = z (p q)) →
              crossingSum lab A B s'.crossings = crossingSum lab A B s.crossings +
                ∑ a, ∑ b, if z a = A ∧ z b = B then
                  ReshetikhinTuraev.crossingAux w p a b else 0 := by
  induction w with
  | nil =>
    refine ⟨U, s, rfl, hU, hup, fun K _ lab _ => ⟨fun q => rfl, fun A B z p _ => ?_⟩⟩
    simp [ReshetikhinTuraev.crossingAux]
  | cons l w ih =>
    obtain ⟨U₁, s₁, e₁, hU₁, hup₁, h₁⟩ := ih
    have hi : l.1.val + 1 < U₁.length := by omega
    refine ⟨crossRow l.1.val s₁.fresh U₁ U₁[l.1.val] U₁[l.1.val + 1],
      (LinkState.cross (!l.2) U₁[l.1.val] U₁[l.1.val + 1] s₁).2.2, ?_, ?_, fun a ha => ?_,
      fun K _ lab hlab => ?_⟩
    · rw [letterEvents, drawAll_append, e₁, drawAll_cons, drawAll_nil, draw_cross_of_lt _ hi]
    · simp [crossRow, hU₁]
    · rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · rcases List.mem_or_eq_of_mem_set ha with ha | rfl
        · exact hup₁ a ha
        · exact hup₁ U₁[l.1.val + 1] (List.getElem_mem hi)
      · exact hup₁ U₁[l.1.val] (List.getElem_mem _)
    have hlab₁ : IsLabelling lab s₁ :=
      ⟨fun k hk => hlab.keeps k (List.mem_append_left _ hk), hlab.name⟩
    obtain ⟨k0, k1⟩ := hlab.keeps _ (List.mem_append_right s₁.crossings (List.mem_singleton_self _))
    obtain ⟨h₂, h₃⟩ := h₁ K lab hlab₁
    have key : ∀ q : Fin n, lab (arc (crossRow l.1.val s₁.fresh U₁ U₁[l.1.val] U₁[l.1.val + 1]) q) =
        lab (arc U₁ (Braid.BraidGroup.adjSwap n l.1 q)) := fun q => by
      rw [arc_crossRow _ _ hi]
      by_cases h1 : q.val = l.1.val + 1
      · have hq : q = ⟨l.1.val + 1, by omega⟩ := Fin.ext h1
        rw [if_pos h1, hq, Braid.BraidGroup.adjSwap, Equiv.swap_apply_right]
        exact k0.trans (congrArg lab (arc_of_lt _).symm)
      · by_cases h2 : q.val = l.1.val
        · have hq : q = ⟨l.1.val, by omega⟩ := Fin.ext h2
          rw [if_neg h1, if_pos h2, hq, Braid.BraidGroup.adjSwap, Equiv.swap_apply_left]
          exact k1.trans (congrArg lab (arc_of_lt _).symm)
        · rw [if_neg h1, if_neg h2, Braid.BraidGroup.adjSwap, Equiv.swap_apply_of_ne_of_ne
            (fun h => h2 (congrArg Fin.val h)) fun h => h1 (congrArg Fin.val h)]
    refine ⟨fun q => (key q).trans (h₂ _), fun A B z p hz => ?_⟩
    have hz₁ : ∀ q : Fin n, lab (arc U₁ q) = z ((p * Braid.BraidGroup.adjSwap n l.1) q) :=
      fun q => by
        have h := key (Braid.BraidGroup.adjSwap n l.1 q)
        rw [hz, Braid.BraidGroup.adjSwap, Equiv.swap_apply_self] at h
        exact h.symm
    have hx : lab U₁[l.1.val].1 = z (p ⟨l.1.val + 1, by omega⟩) := by
      have h := hz₁ ⟨l.1.val, by omega⟩
      rw [arc_of_lt (by omega), Equiv.Perm.mul_apply, Braid.BraidGroup.adjSwap,
        Equiv.swap_apply_left] at h
      exact h
    have hy : lab U₁[l.1.val + 1].1 = z (p ⟨l.1.val, by omega⟩) := by
      have h := hz₁ ⟨l.1.val + 1, by omega⟩
      rw [arc_of_lt hi, Equiv.Perm.mul_apply, Braid.BraidGroup.adjSwap,
        Equiv.swap_apply_right] at h
      exact h
    have hs : crossingSign (U₁[l.1.val], U₁[l.1.val + 1], s₁.fresh, s₁.fresh + 1, !l.2) =
        if l.2 then 1 else -1 := by
      rw [crossingSign, hup₁ _ (List.getElem_mem _), hup₁ _ (List.getElem_mem _)]
      cases l.2 <;> rfl
    rw [sum_ite_crossing A B z p l w _ _ rfl rfl, ← add_assoc, ← h₃ A B z _ hz₁]
    have happ : (LinkState.cross (!l.2) U₁[l.1.val] U₁[l.1.val + 1] s₁).2.2.crossings =
      s₁.crossings ++ [(U₁[l.1.val], U₁[l.1.val + 1], s₁.fresh, s₁.fresh + 1, !l.2)] := rfl
    rw [happ, crossingSum, crossingSum, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hs, hx, hy]
    rw [add_comm (ite _ _ _) (ite _ _ _)]

/-- The events that join `k` strands directed upwards to the `k` strands on their right, one after
the other from the inside: a curl, a crossing and a cap for each. -/
def closingEvents : ℕ → List (SweepEvent C)
  | 0 => []
  | k + 1 => SweepEvent.curl k false :: SweepEvent.cross k false :: SweepEvent.cap k ::
      closingEvents k

/-- The picture after the curl and the crossing of a closing arc. -/
def closingState (u d : LinkStrand C) (s : LinkState C) : LinkState C :=
  (s.fresh + 4, s.crossings ++ [(u, (s.fresh, u.2), s.fresh, s.fresh + 1, false),
    ((s.fresh + 1, u.2), d, s.fresh + 2, s.fresh + 3, false)], s.name, s.circles, s.ok)

/-- The curl and the crossing of a closing arc. -/
theorem draw_curl_cross (pre post : List (LinkStrand C)) (u d : LinkStrand C) (s : LinkState C) :
    (SweepEvent.cross pre.length false).draw
        ((SweepEvent.curl pre.length false).draw (pre ++ u :: d :: post, s)) =
      (pre ++ (s.fresh + 3, d.2) :: (s.fresh + 2, u.2) :: post, closingState u d s) := by
  rw [draw_curl_append, draw_cross_append]
  simp [LinkState.cross, LinkState.curl, closingState, LinkState.fresh, LinkState.crossings,
    LinkState.name, LinkState.circles, LinkState.ok]

/-- The row after a cap. -/
theorem draw_cap_fst (pre post : List (LinkStrand C)) (a b : LinkStrand C) (s : LinkState C) :
    ((SweepEvent.cap pre.length).draw (pre ++ a :: b :: post, s)).1 = pre ++ post := by
  rw [draw_cap_append]
  split <;> rfl

/-- The labels at a closing arc. -/
theorem label_closingState {lab : ℕ → K} {u d : LinkStrand C} {s : LinkState C}
    (h : IsLabelling lab (closingState u d s)) : lab s.fresh = lab u.1 ∧
      lab (s.fresh + 1) = lab u.1 ∧ lab (s.fresh + 2) = lab u.1 ∧ lab (s.fresh + 3) = lab d.1 := by
  obtain ⟨h0, h1⟩ := h.keeps (u, (s.fresh, u.2), s.fresh, s.fresh + 1, false)
    (List.mem_append_right _ (by simp))
  obtain ⟨h2, h3⟩ := h.keeps ((s.fresh + 1, u.2), d, s.fresh + 2, s.fresh + 3, false)
    (List.mem_append_right _ (by simp))
  exact ⟨h0, h1.trans h0, h2.trans (h1.trans h0), h3⟩

/-- The picture after one closing arc. -/
def closedState (pre post : List (LinkStrand C)) (u d : LinkStrand C) (s : LinkState C) :
    LinkState C :=
  ((SweepEvent.cap pre.length).draw
    (pre ++ (s.fresh + 3, d.2) :: (s.fresh + 2, u.2) :: post, closingState u d s)).2

/-- The closing arcs are drawn one after the other. -/
theorem drawAll_closingEvents (pre post : List (LinkStrand C)) (u d : LinkStrand C)
    (s : LinkState C) :
    drawAll (closingEvents (pre ++ [u]).length) ((pre ++ [u]) ++ d :: post, s) =
      drawAll (closingEvents pre.length) (pre ++ post, closedState pre post u d s) := by
  rw [List.length_append, List.length_singleton, closingEvents, drawAll_cons, drawAll_cons,
    drawAll_cons, List.append_assoc, List.singleton_append, draw_curl_cross]
  exact congrArg _ (Prod.ext (draw_cap_fst _ _ _ _ _) rfl)

/-- **The closing arcs.**  They join the strands to the strands on their right in the reverse
order, and do not change the signed numbers of crossings. -/
theorem exists_closing (U D : List (LinkStrand C)) (s : LinkState C) (hD : D.length = U.length)
    (hup : ∀ a ∈ U, a.2.2 = true) (hdown : ∀ a ∈ D, a.2.2 = false) :
    ∃ s' : LinkState C, drawAll (closingEvents U.length) (U ++ D, s) = ([], s') ∧
      ∀ (K : Type) [DecidableEq K] (lab : ℕ → K), IsLabelling lab s' →
        (D.map fun a => lab a.1) = (U.map fun a => lab a.1).reverse ∧
          ∀ A B : K, crossingSum lab A B s'.crossings = crossingSum lab A B s.crossings := by
  induction U using List.reverseRecOn generalizing D s with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 hD
    exact ⟨s, rfl, fun K _ lab _ => ⟨rfl, fun A B => rfl⟩⟩
  | append_singleton pre u ih =>
    obtain ⟨d, post, rfl⟩ : ∃ d post, D = d :: post := by
      cases D with
      | nil => simp at hD
      | cons d post => exact ⟨d, post, rfl⟩
    obtain ⟨s', e', h'⟩ := ih post (closedState pre post u d s)
      (by simpa using hD) (fun a ha => hup a (List.mem_append_left _ ha))
      fun a ha => hdown a (List.mem_cons_of_mem _ ha)
    refine ⟨s', (drawAll_closingEvents pre post u d s).trans e', fun K _ lab hlab => ?_⟩
    have h3 : IsLabelling lab (closedState pre post u d s) :=
      IsLabelling.of_drawAll (es := closingEvents pre.length)
        (x := (pre ++ post, closedState pre post u d s)) (by rw [e']; exact hlab)
    obtain ⟨l0, l1, l2, l3⟩ := label_closingState h3.of_draw
    have hdu : lab d.1 = lab u.1 := l3.symm.trans (h3.eq_of_draw_cap.trans l2)
    obtain ⟨hmap, hsum⟩ := h' K lab hlab
    refine ⟨by simp [hmap, hdu], fun A B => ?_⟩
    have hd : d.2.2 = false := hdown d List.mem_cons_self
    have hu : u.2.2 = true := hup u (by simp)
    rw [hsum, closedState, crossings_draw_cap]
    have happ : (closingState u d s).crossings =
      s.crossings ++ [(u, (s.fresh, u.2), s.fresh, s.fresh + 1, false),
        ((s.fresh + 1, u.2), d, s.fresh + 2, s.fresh + 3, false)] := rfl
    rw [happ, crossingSum, crossingSum, List.map_append, List.sum_append]
    simp only [crossingSign, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, l0, l1,
      hdu, hd, hu]
    by_cases h : lab u.1 = A ∧ lab u.1 = B
    · rw [if_pos h, if_pos h]
      simp
    · rw [if_neg h, if_neg h]
      simp

/-- A labelling extends over the closing arcs if the strands that they join have the same
labels. -/
theorem exists_labelling_closing (U D : List (LinkStrand C)) (s : LinkState C) {r : RegionState}
    (hr : Reach (U ++ D, s) r) (hD : D.length = U.length) (hup : ∀ a ∈ U, a.2.2 = true)
    (hdown : ∀ a ∈ D, a.2.2 = false) {lab : ℕ → K} (h : IsLabelling lab s)
    (hl : (D.map fun a => lab a.1) = (U.map fun a => lab a.1).reverse) :
    ∃ lab' : ℕ → K, (∀ z < s.fresh, lab' z = lab z) ∧
      IsLabelling lab' (drawAll (closingEvents U.length) (U ++ D, s)).2 := by
  induction U using List.reverseRecOn generalizing D s r lab with
  | nil => exact ⟨lab, fun _ _ => rfl, h⟩
  | append_singleton pre u ih =>
    obtain ⟨d, post, rfl⟩ : ∃ d post, D = d :: post := by
      cases D with
      | nil => simp at hD
      | cons d post => exact ⟨d, post, rfl⟩
    have hd : d.2.2 = false := hdown d List.mem_cons_self
    have hu : u.2.2 = true := hup u (by simp)
    have hrow : (pre ++ [u]) ++ d :: post = pre ++ u :: d :: post := by simp
    have hlt : ∀ a ∈ (pre ++ [u]) ++ d :: post, a.1 < s.fresh := fun a ha => hr.strand_lt ha
    have hr₀ := hr
    rw [hrow] at hr₀
    have hf₁ : (SweepEvent.curl (C := C) pre.length false).Fits (pre ++ u :: d :: post) := by
      simp [Fits]
    have hr₁ := Reach.step _ hr₀ hf₁
    have hf₂ : (SweepEvent.cross (C := C) pre.length false).Fits
        ((SweepEvent.curl pre.length false).draw (pre ++ u :: d :: post, s)).1 := by
      rw [draw_curl_append]
      simp [Fits]
    have hr₂ := Reach.step _ hr₁ hf₂
    obtain ⟨lab₁, e₁, h₁⟩ := h.exists_drawAll hr₀ (es := [SweepEvent.curl pre.length false,
      SweepEvent.cross pre.length false]) (by simp) ⟨hf₁, hf₂, trivial⟩
    rw [drawAll_cons, drawAll_cons, drawAll_nil, draw_curl_cross] at h₁
    rw [draw_curl_cross] at hr₂
    have hr₃ := Reach.step (SweepEvent.cap pre.length) hr₂
      ⟨(s.fresh + 3, d.2), (s.fresh + 2, u.2), by simp, by simp, hd, hu⟩
    have e₃ : (SweepEvent.cap pre.length).draw (pre ++ (s.fresh + 3, d.2) :: (s.fresh + 2, u.2) ::
        post, closingState u d s) = (pre ++ post, closedState pre post u d s) :=
      Prod.ext (draw_cap_fst _ _ _ _ _) rfl
    rw [e₃] at hr₃
    obtain ⟨-, -, l2, l3⟩ := label_closingState h₁
    have hl' : lab d.1 = lab u.1 ∧ (post.map fun a => lab a.1) =
        (pre.map fun a => lab a.1).reverse := by simpa using hl
    have hcap : lab₁ (s.fresh + 3) = lab₁ (s.fresh + 2) := by
      rw [l2, l3, e₁ d.1 (hlt d (by simp)), e₁ u.1 (hlt u (by simp)), hl'.1]
    obtain ⟨lab₂, e₂, h₂⟩ := ih post (closedState pre post u d s) hr₃ (by simpa using hD)
      (fun a ha => hup a (List.mem_append_left _ ha))
      (fun a ha => hdown a (List.mem_cons_of_mem _ ha)) (h₁.draw_cap hcap) (by
        rw [List.map_congr_left fun a ha => e₁ a.1 (hlt a (by simp [ha])),
          List.map_congr_left (l := pre) fun a ha => e₁ a.1 (hlt a (by simp [ha]))]
        exact hl'.2)
    rw [drawAll_closingEvents]
    have hfr : s.fresh + 4 ≤ (closedState pre post u d s).fresh :=
      fresh_le_draw (SweepEvent.cap pre.length)
        (pre ++ (s.fresh + 3, d.2) :: (s.fresh + 2, u.2) :: post, closingState u d s)
    exact ⟨lab₂, fun z hz => (e₂ z (by omega)).trans (e₁ z hz), h₂⟩

end Checks.BraidPicture
