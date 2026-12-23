/-
Letters read by a leftmost minimum.
-/
import Canon.Lemmas.BorderedKnot.Duality.DualBasis
import Canon.Lemmas.BorderedKnot.MinimumFirstBimodule

/-!
# Letters read by a leftmost minimum

A variable at an upward point has no partner.  So a path of the operation graph of a leftmost
minimum that is spelt by letters with a product of partners that is not zero runs through each
vertex at most once: it has at most three letters, all of them at the two legs.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimumQuotient.ClearLegs`: an element with nothing at the legs.

## Main results

* `BorderedKnot.Duality.exists_partner_of_wordMap_ne_zero`: the letters have partners.
* `BorderedKnot.MinimumQuotient.edgeOf_eq_none_of_clearLegs`: no path reads such an element.
* `BorderedKnot.MinimumQuotient.clearLegs_or_isPath_of_op`: a loop or a path.
* `BorderedKnot.MinimumQuotient.letters_of_isPath`, `BorderedKnot.MinimumQuotient.letters_of_op`:
  the shape of what a leftmost minimum reads from letters with partners.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations

variable {m k : ℕ} {S : Finset ℕ}

/-- Every entry of a list with a product of partners that is not zero has a partner. -/
theorem Duality.exists_partner_of_wordMap_ne_zero {w : List (PureElement m k S)}
    (h : Duality.wordMap w ≠ 0) : ∀ a ∈ w, ∃ u, a.partner = some u := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [Duality.wordMap_cons] at h
    refine List.forall_mem_cons.2 ⟨?_, ih (right_ne_zero_of_mul h)⟩
    have ha := left_ne_zero_of_mul h
    cases hp : a.partner with
    | none => exact absurd (by simp [letterMap, hp, ofOption]) ha
    | some u => exact ⟨u, rfl⟩

namespace MinimumQuotient

open MinimumVertex

/-- Nothing at the two legs of a leftmost minimum. -/
def ClearLegs (a : PureElement m k S) : Prop :=
  a.weight 1 = 0 ∧ a.weight 2 = 0 ∧ 1 ∉ a.gens ∧ 2 ∉ a.gens

/-- An edge is read off from the weights at the two legs and the generator at the upward one. -/
theorem edgeOf_eq_edge (r : Bool) (a : PureElement m k S) (v : MinimumVertex) :
    edgeOf r a v = edge (a.weight (dn r)) (a.weight (up r)) (decide (up r ∈ a.gens)) v := by
  cases r <;> simp [edgeOf, up, dn]

/-- No edge is labelled by an element with nothing at the legs. -/
theorem edgeOf_eq_none_of_clearLegs (r : Bool) {a : PureElement m k S} (h : ClearLegs a)
    (v : MinimumVertex) : edgeOf r a v = none := by
  obtain ⟨h1, h2, g1, g2⟩ := h
  cases r <;> cases v <;> simp [edgeOf, edge, h1, h2, g1, g2]

/-- A path reads no element with nothing at the legs. -/
theorem not_clearLegs_of_isPath {r : Bool} : ∀ {as : List (PureElement m k S)}
    {v w : MinimumVertex}, IsPath r v as w → ∀ a ∈ as, ¬ ClearLegs a
  | [], _, _, h => h.elim
  | [a], v, w, ⟨h, _⟩ => by
    simp only [List.mem_singleton, forall_eq]
    exact fun hc => by simp [edgeOf_eq_none_of_clearLegs r hc] at h
  | a :: b :: as, v, w, ⟨u, h, _, hp⟩ =>
    List.forall_mem_cons.2 ⟨fun hc => by simp [edgeOf_eq_none_of_clearLegs r hc] at h,
      not_clearLegs_of_isPath hp⟩

/-- A letter with a partner has nothing at the legs, or its weights at the legs are half a turn at
one of them, a variable at the downward one or the exterior generator at the upward one, and it
has nothing elsewhere. -/
theorem letter_at_legs {r : Bool} (hdn : dn r ∉ S) (hup : up r ∈ S) {a : PureElement m k S}
    (h : ∃ u, a.partner = some u) :
    ClearLegs a ∨
      ((∀ t, 2 < t → a.weight t = 0 ∧ t ∉ a.gens) ∧
        (a.weight (dn r), a.weight (up r), decide (up r ∈ a.gens)) ∈
          [(1, 0, false), (0, 1, false), (2, 0, false), (0, 0, true)]) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨hl, -, -, -, hg⟩ := PureElement.data_of_partner hu
  obtain ⟨i, hi, him, hs⟩ := hl.shape
  have hU : a.weight i = 2 → i ∉ S := fun e hS => by
    have : i ∈ u.gens := by rw [hg]; simp [hi, him, e]
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 (u.gens_subset this)).1).2 hS
  have hC : i ∈ a.gens → i ∈ S := fun e => (Finset.mem_inter.1 (a.gens_subset e)).1
  rcases Nat.lt_or_ge 2 i with hi2 | hi2
  · refine .inl ?_
    rcases hs with ⟨hw, hj⟩ | ⟨hw, hj⟩ | ⟨hw, hj⟩ <;>
      exact ⟨by simp [hw, show (1 : ℕ) ≠ i by omega], by simp [hw, show (2 : ℕ) ≠ i by omega],
        by simp [hj, show (1 : ℕ) ≠ i by omega], by simp [hj, show (2 : ℕ) ≠ i by omega]⟩
  refine .inr ⟨fun t ht => ?_, ?_⟩
  · rcases hs with ⟨hw, hj⟩ | ⟨hw, hj⟩ | ⟨hw, hj⟩ <;>
      exact ⟨by simp [hw, show t ≠ i by omega], by simp [hj, show t ≠ i by omega]⟩
  obtain rfl | rfl : i = dn r ∨ i = up r := by
    rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
  all_goals
    rcases hs with ⟨hw, hj⟩ | ⟨hw, hj⟩ | ⟨hw, hj⟩ <;>
      simp [hw, hj, up_ne_dn r, dn_ne_up r] at hU hC ⊢
    all_goals first | exact absurd hup hU | exact absurd hC hdn

/-- An upper bound on the length of a path from a vertex that is spelt by letters with partners. -/
def depth : MinimumVertex → ℕ
  | .boundaryR => 3
  | .boundaryLC => 2
  | .innerC => 2
  | .power t => t + 1
  | .leftPower t => t + 1

/-- A letter at the legs leads to a boundary vertex or to one of smaller depth. -/
theorem depth_lt_of_edge {q : ℕ × ℕ × Bool}
    (hq : q ∈ [(1, 0, false), (0, 1, false), (2, 0, false), (0, 0, true)]) {v u : MinimumVertex}
    (h : edge q.1 q.2.1 q.2.2 v = some u) : u.IsBoundary ∨ depth u < depth v := by
  rcases v with _ | _ | _ | (_ | t) | (_ | t) <;> fin_cases hq <;> simp [edge] at h <;>
    subst h <;> simp [MinimumVertex.IsBoundary, depth]

/-- A path spelt by letters with partners stays at the legs and is at most as long as the depth of
its first vertex. -/
theorem letters_of_isPath {r : Bool} (hdn : dn r ∉ S) (hup : up r ∈ S) :
    ∀ {as : List (PureElement m k S)} {v w : MinimumVertex},
      (∀ a ∈ as, ∃ u, a.partner = some u) → IsPath r v as w →
        as.length ≤ depth v ∧ ∀ a ∈ as, ¬ ClearLegs a ∧ ∀ t, 2 < t → a.weight t = 0 ∧ t ∉ a.gens
  | [], _, _, _, h => h.elim
  | a :: as, v, w, hl, h => by
    have hclear := not_clearLegs_of_isPath h a (List.mem_cons_self ..)
    obtain hc | ⟨hfar, hq⟩ := letter_at_legs hdn hup (hl a (List.mem_cons_self ..))
    · exact absurd hc hclear
    have hpos : 1 ≤ depth v := by cases v <;> simp [depth]
    cases as with
    | nil => exact ⟨hpos, List.forall_mem_singleton.2 ⟨hclear, hfar⟩⟩
    | cons b as =>
      obtain ⟨u, he, hb, hp⟩ := h
      rw [edgeOf_eq_edge] at he
      obtain ⟨h1, h2⟩ := letters_of_isPath hdn hup (fun c hc => hl c (List.mem_cons_of_mem _ hc)) hp
      have hlt := (depth_lt_of_edge hq he).resolve_left hb
      exact ⟨by simp only [List.length_cons] at h1 ⊢; omega,
        List.forall_mem_cons.2 ⟨⟨hclear, hfar⟩, h2⟩⟩

/-- A leftmost minimum reads one element with nothing at the legs, or a path, none of whose
elements is such. -/
theorem clearLegs_or_isPath_of_op {S₂ : Finset ℕ} (h12 : 1 ∈ S ↔ 2 ∉ S) {x y : MinGen m k}
    {as : List (PureElement m k S)} (h : (firstMinimum m k S₂ S).op x as y ≠ 0) :
    (∃ a, as = [a] ∧ ClearLegs a) ∨
      ∃ w, IsPath (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) x.1.1) as w := by
  cases as with
  | nil => exact absurd (firstMinimum_op_nil x y) h
  | cons a l =>
    rw [firstMinimum_op_cons] at h
    split_ifs at h with hc
    · obtain ⟨w, ⟨⟨c, hl, -, h1, h2, h3⟩, -⟩ | hp⟩ := hc.2.2
      · refine .inl ⟨c, hl, h1, h2, ?_⟩
        have hdn := dn_notMem h12
        have hg : dn (decide (2 ∈ S)) ∉ c.gens := fun e =>
          hdn (Finset.mem_inter.1 (c.gens_subset e)).1
        by_cases h2 : 2 ∈ S <;> simp_all [dn]
      · exact .inr ⟨w, hp⟩
    · exact absurd rfl h

/-- On letters with partners a leftmost minimum reads one with nothing at the legs, or at most
three letters, all at the legs. -/
theorem letters_of_op (h12 : 1 ∈ S ↔ 2 ∉ S) {x y : MinGen m k}
    {as : List (PureElement m k S)} (hl : ∀ a ∈ as, ∃ u, a.partner = some u)
    (h : (firstMinimum m k (minimumPoints 1 S) S).op x as y ≠ 0) :
    (∃ a, as = [a] ∧ ClearLegs a) ∨
      (as.length ≤ 3 ∧ ∀ a ∈ as, ¬ ClearLegs a ∧ ∀ t, 2 < t → a.weight t = 0 ∧ t ∉ a.gens) := by
  have hup : up (decide (2 ∈ S)) ∈ S := by
    by_cases h2 : 2 ∈ S <;> simp [up, h2, h12]
  obtain h | ⟨w, hp⟩ := clearLegs_or_isPath_of_op h12 h
  · exact .inl h
  · obtain ⟨h1, h2⟩ := letters_of_isPath (dn_notMem h12) hup hl hp
    refine .inr ⟨h1.trans ?_, h2⟩
    unfold MinimumVertex.ofState
    split_ifs <;> simp [depth]

end MinimumQuotient

end BorderedKnot
