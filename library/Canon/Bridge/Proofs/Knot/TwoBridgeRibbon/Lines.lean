import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedProjection
import Canon.Bridge.Proofs.Knot.BridgePlat.Position
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.SixPlatWord

/-!
# Traced lines of six ends

A crossing, three minima and three maxima on lines of six ends are traced along a link by their
points at each place.

## Main results

* `Canon.SlicedTangle.traced_crossingAt_six`: a crossing on a line of six ends.
* `Canon.SlicedTangle.traced_sixCups`, `Canon.SlicedTangle.traced_sixCaps`: three extrema.
* `Canon.BridgePlat.turnsLeft_of_slopes`: the sign of a crossing from the slopes of its strands.
-/

noncomputable section

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace SlicedTangle

open BraidGroup (left right)

variable {L : Link}

/-- The line of six ends with the given directions. -/
def endsLine (d : Fin 6 → Bool) : List (TangleEnd Unit) := List.ofFn fun q => ((), d q)

/-- Exchanging two neighbours of a line. -/
theorem swapAt_endsLine (d : Fin 6 → Bool) (i : Fin (6 - 1)) :
    swapAt (endsLine d) i = endsLine fun q => d (Equiv.swap (left i) (right i) q) := by
  fin_cases i <;> rfl

/-- Strands that move, one beside the other. -/
theorem tracedStrands_map (d : Fin 6 → Bool) (P Q : Fin 6 → E) :
    ∀ l : List (Fin 6), (∀ q ∈ l, L.Moves (d q) (P q) (Q q)) →
      TracedStrands L (l.map fun q => ((), d q)) (l.map P) (l.map Q)
  | [], _ => .nil
  | q :: l, h => .cons (h q List.mem_cons_self)
      (tracedStrands_map d P Q l fun r hr => h r (List.mem_cons_of_mem q hr))

/-- A crossing on a line of six ends is traced by the two runs through its double point and by the
moves of the other strands. -/
theorem traced_crossingAt_six {d : Fin 6 → Bool} {P Q : Fin 6 → E} {xa xb : E} (i : Fin (6 - 1))
    (o : Bool) (hP : ∀ q, L.IsSimplePoint (P q)) (hQ : ∀ q, L.IsSimplePoint (Q q))
    (hmove : ∀ q, q ≠ left i → q ≠ right i → L.Moves (d q) (P q) (Q q))
    (ha : L.DirLeads (d (left i)) (P (left i)) xa ∧ L.DirLeads (d (left i)) xa (Q (right i)))
    (hb : L.DirLeads (d (right i)) (P (right i)) xb ∧ L.DirLeads (d (right i)) xb (Q (left i)))
    (hg : groundPoint xa = groundPoint xb) (hz : if o then xb 2 < xa 2 else xa 2 < xb 2)
    (hturn : L.TurnsLeft (d (left i)) (d (right i)) xa xb) :
    Traced L (crossingAt (endsLine d) i o) (List.ofFn P) (List.ofFn Q)
      [if o then (xa, xb) else (xb, xa)] := by
  have key : ∀ l r : List (Fin 6), (∀ q ∈ l ++ r, q ≠ left i ∧ q ≠ right i) →
      TracedSlice L ⟨l.map fun q => ((), d q),
          .crossing ((), d (left i)) ((), d (right i)) o, r.map fun q => ((), d q)⟩
        (l.map P ++ ([P (left i), P (right i)] ++ r.map P))
        (l.map Q ++ ([Q (left i), Q (right i)] ++ r.map Q))
        [if o then (xa, xb) else (xb, xa)] := by
    intro l r hlr
    refine ⟨fun p hp => ?_, _, [_, _], _, _, [_, _], _, rfl, rfl,
      tracedStrands_map d P Q l fun q hq => ?_, tracedStrands_map d P Q r fun q hq => ?_,
      P (left i), P (right i), Q (right i), Q (left i), xa, xb, rfl, rfl, rfl, ha, hb, hg, hz,
      hturn⟩
    · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (⟨q, -, rfl⟩ | (rfl | rfl) | ⟨q, -, rfl⟩) |
        (⟨q, -, rfl⟩ | (rfl | rfl) | ⟨q, -, rfl⟩)
      exacts [hP q, hP _, hP _, hP q, hQ q, hQ _, hQ _, hQ q]
    · exact (hlr q (List.mem_append_left _ hq)).elim (hmove q)
    · exact (hlr q (List.mem_append_right _ hq)).elim (hmove q)
  fin_cases i <;>
    [have := key [] [2, 3, 4, 5] (by decide); have := key [0] [3, 4, 5] (by decide);
      have := key [0, 1] [4, 5] (by decide); have := key [0, 1, 2] [5] (by decide);
      have := key [0, 1, 2, 3] [] (by decide)] <;>
    simpa [endsLine, crossingAt, List.ofFn_succ, Slice.whisker, left, right] using
      Traced.cons this (.nil _)

/-- Three minima side by side are traced by arcs between their pairs of points. -/
theorem traced_sixCups {Q : Fin 6 → E} {a b c : TangleEnd Unit}
    (hQ : ∀ q, L.IsSimplePoint (Q q)) (hne : Function.Injective Q)
    (ha : L.DirLeads a.2 (Q 1) (Q 0)) (hb : L.DirLeads b.2 (Q 3) (Q 2))
    (hc : L.DirLeads c.2 (Q 5) (Q 4)) :
    Traced L (sixCups a b c) [] (List.ofFn Q) [] := by
  have h₁ : TracedSlice L ⟨[], .cup a, []⟩ [] [Q 0, Q 1] [] :=
    ⟨by simp [hQ], [], [], [], [], [Q 0, Q 1], [], rfl, rfl, .nil, .nil,
      Q 0, Q 1, rfl, rfl, rfl, hne.ne (by decide), ha⟩
  have h₂ : TracedSlice L ⟨[a, a.flip], .cup b, []⟩ [Q 0, Q 1] [Q 0, Q 1, Q 2, Q 3] [] :=
    ⟨by simp [hQ], [Q 0, Q 1], [], [], [Q 0, Q 1], [Q 2, Q 3], [], rfl, rfl,
      TracedStrands.refl rfl, .nil, Q 2, Q 3, rfl, rfl, rfl, hne.ne (by decide), hb⟩
  have h₃ : TracedSlice L ⟨[a, a.flip, b, b.flip], .cup c, []⟩ [Q 0, Q 1, Q 2, Q 3]
      [Q 0, Q 1, Q 2, Q 3, Q 4, Q 5] [] :=
    ⟨by simp [hQ], [Q 0, Q 1, Q 2, Q 3], [], [], [Q 0, Q 1, Q 2, Q 3], [Q 4, Q 5], [], rfl, rfl,
      TracedStrands.refl rfl, .nil, Q 4, Q 5, rfl, rfl, rfl, hne.ne (by decide), hc⟩
  simpa [sixCups, List.ofFn_succ] using Traced.cons h₁ (.cons h₂ (.cons h₃ (.nil _)))

/-- Three maxima side by side are traced by arcs between their pairs of points. -/
theorem traced_sixCaps {P : Fin 6 → E} {a b c : TangleEnd Unit}
    (hP : ∀ q, L.IsSimplePoint (P q)) (hne : Function.Injective P)
    (ha : L.DirLeads a.2 (P 0) (P 1)) (hb : L.DirLeads b.2 (P 2) (P 3))
    (hc : L.DirLeads c.2 (P 4) (P 5)) :
    Traced L (sixCaps a b c) (List.ofFn P) [] [] := by
  have h₁ : TracedSlice L ⟨[], .cap a, []⟩ [P 0, P 1] [] [] :=
    ⟨by simp [hP], [], [P 0, P 1], [], [], [], [], rfl, rfl, .nil, .nil,
      P 0, P 1, rfl, rfl, rfl, hne.ne (by decide), ha⟩
  have h₂ : TracedSlice L ⟨[a, a.flip], .cap b, []⟩ [P 0, P 1, P 2, P 3] [P 0, P 1] [] :=
    ⟨by simp [hP], [P 0, P 1], [P 2, P 3], [], [P 0, P 1], [], [], rfl, rfl,
      TracedStrands.refl rfl, .nil, P 2, P 3, rfl, rfl, rfl, hne.ne (by decide), hb⟩
  have h₃ : TracedSlice L ⟨[a, a.flip, b, b.flip], .cap c, []⟩
      [P 0, P 1, P 2, P 3, P 4, P 5] [P 0, P 1, P 2, P 3] [] :=
    ⟨by simp [hP], [P 0, P 1, P 2, P 3], [P 4, P 5], [], [P 0, P 1, P 2, P 3], [], [], rfl, rfl,
      TracedStrands.refl rfl, .nil, P 4, P 5, rfl, rfl, rfl, hne.ne (by decide), hc⟩
  simpa [sixCaps, List.ofFn_succ] using Traced.cons h₃ (.cons h₂ (.cons h₁ (.nil _)))

end SlicedTangle

namespace BridgePlat

/-- Two branches whose velocities in the shadow are multiples, signed by their directions, of two
upward vectors, the first leaning further to the right, turn left along their directions. -/
theorem turnsLeft_of_slopes {K : Knot} {s s' c xa xb y : ℝ} {d e : Bool} (hc : 0 < c) (hy : 0 < y)
    (hx : xb < xa) (hs : deriv (shadowAt K) s = (c * (if d then 1 else -1)) • (xa, y))
    (hs' : deriv (shadowAt K) s' = (c * (if e then 1 else -1)) • (xb, y)) :
    K.1.TurnsLeft d e (K.curve s) (K.curve s') := by
  intro i u i' u' hu hu'
  rw [eq_component i] at hu
  rw [eq_component i'] at hu'
  obtain ⟨-, k, hk⟩ := K.1.eq_imp _ (component K) _ s hu
  obtain ⟨-, k', hk'⟩ := K.1.eq_imp _ (component K) _ s' hu'
  have e₁ : deriv (K.1.shadow i) u = deriv (shadowAt K) s := by
    rw [eq_component i, hk, ← shadow_component, K.1.deriv_shadow_add_int]
  have e₂ : deriv (K.1.shadow i') u' = deriv (shadowAt K) s' := by
    rw [eq_component i', hk', ← shadow_component, K.1.deriv_shadow_add_int]
  rw [e₁, e₂, hs, hs']
  have hm : 0 < c * c * y * (xa - xb) := by have := sub_pos.2 hx; positivity
  cases d <;> cases e <;> simp [Link.planeCross] <;> nlinarith [hm]

end BridgePlat

end Canon
