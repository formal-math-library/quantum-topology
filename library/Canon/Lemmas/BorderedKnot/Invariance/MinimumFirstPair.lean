/-
Two inputs to the zigzag of a leftmost minimum.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstSingle

/-!
# Two inputs to the zigzag of a leftmost minimum with an upward first point

From a vertex of the operation graph with the interval `0` free, a path reads each input with
half a turn or a full one at the first point, and only the last can have half a turn.  So two
inputs with at most a full turn in all are not read.

## Main results

* `BorderedKnot.zigzagFirst_pair_eq_zero`: two inputs with little weight give zero.
-/

namespace BorderedKnot

open SliceState SliceAlgebra MinimumQuotient DAOperations MinimumVertex ZigzagKind

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- Along a path from a vertex with no exterior generator the inputs have full turns at the first
point, except perhaps the last. -/
theorem length_le_weight_of_isPath (h1 : 1 ∈ S) :
    ∀ (l : List (maximum m k S 2 false).Step) (y z : MaxGen m k 2) (v v' : MinimumVertex),
      (maximum m k S 2 false).pathCoeff y l z ≠ 0 →
      (v = boundaryLC ∨ v = power 0 ∨ v = innerC ∨ v = leftPower 0) →
      (∀ a ∈ (l.map fun s => s.1).flatten, 1 ∉ a.gens) →
      IsPath false v ((maximum m k S 2 false).outputsOf l) v' →
        2 * (l.map fun s => s.1).flatten.length ≤
          inputWeight (l.map fun s => s.1).flatten 1 + 1
  | [], _, _, _, _, _, _, _, h => h.elim
  | (as, b, w) :: r, y, z, v, v', hp, hv, hg, h => by
    have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
    simp only [pathCoeff] at hp
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hp
    -- the edge of the first step and the contribution of its input
    have key : ∀ x, edgeOf false b v = some x →
        (x = boundaryLC ∧ as = []) ∨ (x = boundaryR ∧ 2 * as.length ≤ inputWeight as 1 + 1) ∨
          ((x = power 0 ∨ x = innerC ∨ x = leftPower 0) ∧
            2 * as.length ≤ inputWeight as 1) := by
      intro x hx
      have hlabel : ∀ a : PureElement m k S, (as = [] ∨ as = [a]) → 1 ∉ a.gens →
          (ofStep (as, b, w)).next false (a.weight 1) false v = some x := fun a ha hga => by
        have e := edgeOf_step hu hb ha v
        rwa [decide_eq_false hga, hx, eq_comm] at e
      obtain ⟨-, -, ⟨hk, e, -, hw, hgb⟩ | ⟨hk, e, -, -, hw, hgb⟩ |
          ⟨a, hk, e, -⟩⟩ := step_data hb
      · subst e
        rcases hv with rfl | rfl | rfl | rfl <;>
          simp [edgeOf, edge, hw, hgb, maxEnds, SlicePure.raise] at hx <;>
          subst hx <;> simp [inputWeight]
      · subst e
        rcases hv with rfl | rfl | rfl | rfl <;>
          simp [edgeOf, edge, hw, hgb] at hx <;>
          subst hx <;> simp [inputWeight]
      · have hga := hg a (by simp [e])
        have e2 := hlabel a (Or.inr e) hga
        rw [hk] at e2
        subst e
        have ht : a.totalWeight 1 = a.weight 1 := by simp [PureElement.totalWeight, hga]
        rcases hv with rfl | rfl | rfl | rfl <;>
          simp [next, label, edge] at e2
        · split_ifs at e2 with c1 c2 <;> cases e2 <;> simp [inputWeight, ht] <;> omega
    rcases r with _ | ⟨s, r⟩
    · obtain ⟨hx, hvb⟩ := h
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      rcases key v' hx with ⟨-, rfl⟩ | ⟨-, hle⟩ | ⟨-, hle⟩ <;> simp <;> omega
    · obtain ⟨x, hx, hxb, hrest⟩ := h
      have hx' : (x = power 0 ∨ x = innerC ∨ x = leftPower 0) ∧
          2 * as.length ≤ inputWeight as 1 := by
        rcases key x hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hh
        exacts [absurd trivial hxb, absurd trivial hxb, hh]
      have ih := length_le_weight_of_isPath h1 (s :: r) w z x v' hr (Or.inr hx'.1)
        (fun a ha => hg a (by
          simp only [List.map_cons, List.flatten_cons] at ha ⊢
          exact List.mem_append_right _ ha)) hrest
      simp only [List.map_cons, List.flatten_cons, List.length_append, inputWeight,
        List.map_append, List.sum_append] at ih hx' ⊢
      omega

/-- The inputs of a term of a leftmost minimum spell a path or are one loop. -/
theorem spells_of_firstMinimum {n l : ℕ} {T S₂ : Finset ℕ} (hS₂ : S₂ = minimumPoints 1 T)
    {x y : MinGen n l} {as : List (PureElement n l T)} {c : PureElement (n - 2) (l - 1) S₂}
    (hc : coeff ((firstMinimum n l S₂ T).op x as y) c ≠ 0) :
    Spells (decide (2 ∈ T)) (ofState (decide (2 ∈ T)) x.1.1) as := by
  subst hS₂
  obtain ⟨a, r, -, -, -, hs, -⟩ := firstMinimum_coeff hc
  exact hs

/-- With the interval `0` free, two inputs with at most a full turn in all give zero. -/
theorem zigzagFirst_pair_eq_zero (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (h1 : 1 ∈ S)
    (p q : (zigzagFirst m k S false).Gen) (a c : PureElement m k S)
    (h0 : 0 ∉ ((zigzagFirst m k S false).right p).1) (hw : a.weight 1 + c.weight 1 ≤ 2) :
    (zigzagFirst m k S false).op p [a, c] q = 0 := by
  by_contra hne
  obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
  have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
  obtain ⟨-, ha, hc⟩ := zigzagFirst_pair_one_mem hS hm hu hb
  obtain ⟨steps, hfl, hp, hx⟩ := exists_steps_of_box hb
  have hs := spells_of_firstMinimum (minimumPoints_maximumPoints_two hS hu).symm hx
  rw [decide_two_mem, ofState_zigzagFirst, decide_eq_false h0, if_pos rfl] at hs
  obtain ⟨v', ⟨⟨d, hd, -⟩, -⟩ | hpath⟩ := hs
  · obtain ⟨s, rfl⟩ : ∃ s, steps = [s] :=
      List.length_eq_one_iff.1 ((List.length_map _).symm.trans (congrArg List.length hd))
    obtain ⟨as, b', w⟩ := s
    simp only [pathCoeff] at hp
    obtain ⟨-, -, ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨a', -, e, -⟩⟩ :=
      step_data (mul_ne_zero_iff.1 hp).1 <;> simp [e] at hfl
  · have h := length_le_weight_of_isPath h1 steps _ _ _ v' hp (Or.inl rfl)
      (by rw [hfl]; simp [ha, hc]) hpath
    rw [hfl] at h
    simp [inputWeight, PureElement.totalWeight, ha, hc] at h
    omega

end BorderedKnot
