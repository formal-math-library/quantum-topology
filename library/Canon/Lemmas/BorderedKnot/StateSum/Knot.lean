/-
The state sum of a row diagram of a knot.
-/
import Canon.Lemmas.BorderedKnot.StateSum.ToPD
import Canon.Lemmas.Diagram.Pieces

/-!
# The state sum of a knot

A knot diagram has crossings and no free component, or it is one free component without
crossings.  In the second case the weights do not depend on the variable, so the value of the
state sum is one.

## Main results

* `BorderedKnot.StateSum.IsRowDiagram.value_eq_symmetrizedAlexander_of_knot`: the state sum of a
  knot diagram is its symmetrised Alexander polynomial.
-/

open scoped LaurentPolynomial

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced Function

variable {R : Type*} [CommRing R] {w : List (List Elementary)} {o : List (List Bool)}

/-- Without crossings the weights do not depend on the variable. -/
theorem weights_eq_of_not_isCross (u u' : Rˣ) (S : Finset ℕ) (c : ℕ → Bool) (j : ℕ)
    (h : ∀ i < j, (turnPiece (layer w i)).isCross = false) :
    weights u w o S c j = weights u' w o S c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj := h j (by omega)
    rw [weights, weights, ih fun i hi => h i (by omega)]
    cases hp : turnPiece (layer w j) <;> simp [hp, Elementary.isCross] at hj ⊢ <;> rfl

/-- A row diagram with one leader is one cycle. -/
theorem IsRowDiagram.sameCycle_of_leaders (hd : IsRowDiagram w o)
    (hone : (leaders w).length ≤ 1) (g h : Entering w o) : (stepPerm hd ∅).SameCycle g h := by
  have hw := hd.sliced
  obtain ⟨g₁, hg₁, n, hn⟩ := hd.exists_leader g.1 g.2
  obtain ⟨g₂, hg₂, m, hm⟩ := hd.exists_leader h.1 h.2
  obtain ⟨a, ha⟩ : ∃ a, leaders w = [a] := by
    match hlist : leaders w, hone with
    | [], _ => simp [hlist] at hg₁
    | [a], _ => exact ⟨a, rfl⟩
  rw [ha, List.mem_singleton] at hg₁ hg₂
  subst hg₁ hg₂
  have hend : IsEnd w g₂ := isEnd_of_mem_leaders (by simp [ha])
  have key : ∃ i, (Sliced.next w)^[i] g.1 = h.1 := by
    have hsign : ∀ (x : Entering w o) (i : ℕ), (Sliced.next w)^[i] g₂ = x.1 ∨
        (Sliced.next w)^[i] g₂ = exit w x.1 → if along o g₂ then (Sliced.next w)^[i] g₂ = x.1
          else (Sliced.next w)^[i] g₂ = exit w x.1 := by
      intro x i hi
      rcases hi with hi | hi <;> have ha' := hd.along_iterate hend i <;> rw [hi] at ha'
      · rw [if_pos (ha'.symm.trans x.2.2)]
        exact hi
      · rw [hd.along_exit x.2.1, x.2.2] at ha'
        rw [if_neg (by simp [← ha'])]
        exact hi
    have h₁ := hsign g n hn
    have h₂ := hsign h m hm
    obtain ⟨p, hp, -, hper⟩ := hend.exists_period hw
    have hmul : ∀ i k, (Sliced.next w)^[i + p * k] g₂ = (Sliced.next w)^[i] g₂ := fun i k => by
      rw [iterate_add_apply, iterate_mul, iterate_fixed hper k]
    cases hs : along o g₂ <;> simp only [hs, if_true, Bool.false_eq_true, if_false] at h₁ h₂
    · refine ⟨n + p * m - m, ?_⟩
      have hle : m ≤ n + p * m := (Nat.le_mul_of_pos_left m hp).trans (Nat.le_add_left ..)
      have hback : ∀ (x : Entering w o) (i : ℕ), (Sliced.next w)^[i] g₂ = exit w x.1 →
          x.1 = Sliced.cross ((Sliced.next w)^[i + 1] g₂) := by
        intro x i hi
        rw [iterate_succ_apply', hi, Sliced.next, x.2.1.exit_exit, x.2.1.cross_cross hw]
      rw [hback g (n + p * m) ((hmul n m).trans h₁), hback h m h₂,
        hend.iterate_next_cross_iterate_next hw (n + p * m + 1) (n + p * m - m) (by omega),
        show n + p * m + 1 - (n + p * m - m) = m + 1 by omega]
    · refine ⟨m + p * n - n, ?_⟩
      have hle : n ≤ m + p * n := (Nat.le_mul_of_pos_left n hp).trans (Nat.le_add_left ..)
      rw [← h₁, ← iterate_add_apply, Nat.sub_add_cancel hle, hmul, h₂]
  obtain ⟨i, hi⟩ := key
  refine ⟨(i : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  refine Subtype.ext ?_
  rw [stepPerm_iterate_val, ← hi]
  congr 2

/-- **The value of a crossingless row diagram of one component is one.** -/
theorem IsRowDiagram.value_eq_one (hd : IsRowDiagram w o) (hone : (leaders w).length ≤ 1)
    (hc : ∀ j < w.length, (turnPiece (layer w j)).isCross = false) (u : Rˣ) (c : ℕ → Bool) :
    value u w o ∅ c = 1 := by
  obtain ⟨T, K, s₀, -, -, -, -, -, -, hT, hK⟩ := exists_time hd ∅
  rcases hK with ⟨rfl, -⟩ | ⟨-, ⟨g, hg⟩, -⟩
  · obtain ⟨k, hk⟩ := exists_value_eq_zpow (c := c) hd.sliced hd.one_turn hd.oriented hd.ne_nil
      (1 : Rˣ) hT fun i hi hci => absurd hci (by simp [hc i (by omega)])
    rw [value, weights_eq_of_not_isCross u 1 ∅ c _ fun i hi => hc i (by omega)]
    simpa [value] using hk
  · exact absurd (hd.sameCycle_of_leaders hone s₀ g) hg

/-- The code of a row diagram without crossings. -/
theorem IsRowDiagram.loops_of_numCrossings (hd : IsRowDiagram w o)
    (hn : (toPD w).numCrossings = 0) :
    (∀ j < w.length, (turnPiece (layer w j)).isCross = false) ∧
      (toPD w).loops = (leaders w).length := by
  revert hn
  generalize hD : toPD w = D
  rw [toPD_eq] at hD
  simp only [dif_pos (And.intro hd.sliced hd.edgeFun_pairing)] at hD
  subst hD
  intro hn
  have hno : ∀ j < w.length, (turnPiece (layer w j)).isCross = false := by
    intro j hj
    by_contra hne
    obtain ⟨q, hs⟩ := hd.shape hj
    obtain ⟨c, -⟩ := exists_crossing_dartEnd hs.row (by simpa using hne)
    exact absurd c.isLt (by simp only at hn; omega)
  refine ⟨hno, congrArg List.length (List.filter_eq_self.2 fun g hg => ?_)⟩
  refine List.all_eq_true.2 fun x hx => ?_
  have hx' := (isEnd_of_mem_leaders hg).orbit_closed hd.sliced |>.2.1 x hx
  cases hcx : isCrossEnd w x
  · rfl
  · exfalso
    obtain ⟨d, -⟩ := exists_dartEnd_eq (mem_dartEnds_iff.2 ⟨hx', hcx⟩)
    exact absurd d.1.isLt (by simp only at hn; omega)

/-- **The state sum of a knot diagram is its symmetrised Alexander polynomial.** -/
theorem IsRowDiagram.value_eq_symmetrizedAlexander_of_knot (hd : IsRowDiagram w o)
    (hk : (toPD w).numComponentsB = 1) (O : (toPD w).Orientation)
    (hO : ∀ d, O.out d = !along o ((dartEnds w).getD (4 * d.1.val + d.2.val) (0, false, 0))) :
    value (Knot.CrowellMurasugi.tUnit : (ℤ[T;T⁻¹])ˣ) w o ∅
        (fun j => decide (turnPiece (layer w j) = Elementary.crossPos)) =
      LinkPoly.symmetrizedAlexander (toPD w) O := by
  by_cases hn : (toPD w).numCrossings = 0
  · have hl : (toPD w).loops = 1 := by
      rcases (toPD w).numComponents_eq_one_iff.1 hk with ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · have := (toPD w).numComponents_eq_zero_iff.2 ⟨hn, h⟩
        omega
    obtain ⟨hno, hlen⟩ := hd.loops_of_numCrossings hn
    rw [hd.value_eq_one (by omega) hno, LinkPoly.symmetrizedAlexander,
      LinkPoly.conway.conway_of_numCrossings_eq_zero _ O hn, if_pos hl.le, map_one]
  · refine hd.value_eq_symmetrizedAlexander (Nat.pos_of_ne_zero hn) ?_ O hO
    rcases (toPD w).numComponents_eq_one_iff.1 hk with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hn
    · exact h

end BorderedKnot.StateSum
