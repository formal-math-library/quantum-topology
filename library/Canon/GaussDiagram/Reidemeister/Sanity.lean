import Canon.GaussDiagram.Reidemeister
import Canon.GaussDiagram.Basic.Sanity
import Canon.Lemmas.GaussDiagram.ThirdMove

/-!
# Tests for the Reidemeister moves on Gauss diagrams and for virtual links

Each move is tested on small diagrams: kinks, bigons, the closures of the three-strand braids on
both sides of the braid relation with all choices of signs, and the trefoil diagram with one
crossing changed.  The general part proves what each move does to the number of arrows and to the
writhe, that the third move can be undone by a third move, and that virtual equivalence is an
equivalence relation.  Two invariants tell virtual links apart: the signs of the arrows between
different circles (the Hopf link is not the unlink), and on one circle the odd writhe (the virtual
trefoil is not the unknot, and the forbidden move is not an equivalence).  The last section shows
that one version of the third move is enough: with renumberings and the first and second moves,
the third moves of any one of the eight versions generate virtual equivalence.  On two closed
braids that differ by a third move with a negative arrow the chain of moves is written out: a
second move, a third move on three positive arrows, and a second move backwards.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- One circle with one arrow of sign `s`, whose ends are neighbours: a kink on the unknot. -/
abbrev kinkDiagram (s : ℤˣ) : GaussDiagramB 1 where
  arrows := 1
  circle := fun _ => ↑[tail (0 : Fin 1), head 0]
  sign := fun _ => s
  nodup := by decide
  mem_iff := by decide

/-- The word of a trefoil diagram with a kink: the kink, arrow `3`, is met first at its tail for
`d = false`, first at its head for `d = true`. -/
abbrev kinkedTrefoilWord (d : Bool) : List (Fin 4 × Bool) :=
  [tail (0 : Fin 4), head 1, tail 2, head 0, tail 1, head 2, ((3 : Fin 4), d), ((3 : Fin 4), !d)]

/-- The word of the kinked trefoil has no repetition. -/
theorem kinkedTrefoilWord_nodup : ∀ d, (kinkedTrefoilWord d : Cycle (Fin 4 × Bool)).Nodup := by
  decide

/-- Every arrow end lies on the one circle of the kinked trefoil. -/
theorem kinkedTrefoilWord_mem_iff :
    ∀ (d : Bool) (e : Fin 4 × Bool),
      ∃ i : Fin 1, ∀ j : Fin 1, e ∈ (kinkedTrefoilWord d : Cycle (Fin 4 × Bool)) ↔ j = i := by
  decide

/-- A trefoil diagram with all crossings of sign `s` and one more arrow of sign `t` whose two ends
are neighbours: a kink.  The kink is met first at its tail for `d = false`, first at its head for
`d = true`. -/
abbrev kinkedTrefoilDiagram (s t : ℤˣ) (d : Bool) : GaussDiagramB 1 where
  arrows := 4
  circle := fun _ => ↑(kinkedTrefoilWord d)
  sign := ![s, s, s, t]
  nodup := fun _ => kinkedTrefoilWord_nodup d
  mem_iff := kinkedTrefoilWord_mem_iff d

/-- The Gauss diagram of two unlinked round circles. -/
abbrev unlinkDiagram : GaussDiagramB 2 where
  arrows := 0
  circle := fun _ => Cycle.nil
  sign := fun _ => 1
  nodup := by decide
  mem_iff := by decide

/-- One circle passing twice over itself with crossings of signs `s` and `t`, the second strand
running the opposite way: the diagram of the unknot after a second Reidemeister move when
`t = -s`. -/
abbrev bigonDiagram (s t : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[tail (0 : Fin 2), tail 1, head 1, head 0]
  sign := ![s, t]
  nodup := by decide
  mem_iff := by decide

/-- Two arrows of signs `s` and `t` that cross each other on one circle, tails next to each other
and heads next to each other. -/
abbrev crossedBigonDiagram (s t : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[tail (0 : Fin 2), tail 1, head 0, head 1]
  sign := ![s, t]
  nodup := by decide
  mem_iff := by decide

/-- Two kinks of signs `s` and `t`, one after the other on one circle. -/
abbrev twoKinksDiagram (s t : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[tail (0 : Fin 2), head 0, tail 1, head 1]
  sign := ![s, t]
  nodup := by decide
  mem_iff := by decide

/-- Two circles, the first passing twice over the second, with crossings of signs `s` and `t`. -/
abbrev overlapDiagram (s t : ℤˣ) : GaussDiagramB 2 where
  arrows := 2
  circle := ![(↑[tail (0 : Fin 2), tail 1] : Cycle (Fin 2 × Bool)), ↑[head (0 : Fin 2), head 1]]
  sign := ![s, t]
  nodup := by decide
  mem_iff := by decide

/-- The diagram `overlapDiagram s t` with its two circles exchanged. -/
abbrev underlapDiagram (s t : ℤˣ) : GaussDiagramB 2 where
  arrows := 2
  circle := ![(↑[head (0 : Fin 2), head 1] : Cycle (Fin 2 × Bool)), ↑[tail (0 : Fin 2), tail 1]]
  sign := ![s, t]
  nodup := by decide
  mem_iff := by decide

/-- Two circles, each passing once over the other, with crossings of signs `s` and `t`. -/
abbrev claspDiagram (s t : ℤˣ) : GaussDiagramB 2 where
  arrows := 2
  circle := ![(↑[tail (0 : Fin 2), head 1] : Cycle (Fin 2 × Bool)), ↑[head (0 : Fin 2), tail 1]]
  sign := ![s, t]
  nodup := by decide
  mem_iff := by decide

/-- A kink of sign `1` together with two arrows of signs `s` and `t` whose tails are neighbours
and whose heads are separated by the kink. -/
abbrev apartDiagram (s t : ℤˣ) : GaussDiagramB 1 where
  arrows := 3
  circle := fun _ => ↑[tail (0 : Fin 3), tail 1, head 0, tail 2, head 2, head 1]
  sign := ![s, t, 1]
  nodup := by decide
  mem_iff := by decide

/-- The standard trefoil diagram with the crossing `1` changed, with signs `s`: a diagram of the
unknot when `s = ![1, -1, 1]` or `s = ![-1, 1, -1]`.  The arcs `(0, 1)`, `(2, 0)`, `(1, 2)` bound
the central triangle. -/
abbrev changedTrefoilDiagram (s : Fin 3 → ℤˣ) : GaussDiagramB 1 where
  arrows := 3
  circle := fun _ => ↑[tail (0 : Fin 3), tail 1, tail 2, head 0, head 1, head 2]
  sign := s
  nodup := by decide
  mem_iff := by decide

/-- Three kinks on one circle, with signs `s`: what the third move on the central triangle makes
of `changedTrefoilDiagram s`. -/
abbrev threeKinksDiagram (s : Fin 3 → ℤˣ) : GaussDiagramB 1 where
  arrows := 3
  circle := fun _ => ↑[tail (1 : Fin 3), tail 0, head 0, tail 2, head 2, head 1]
  sign := s
  nodup := by decide
  mem_iff := by decide

/-- The end of a crossing of sign `e` of a braid on its strand coming from the left (`r = false`)
or from the right (`r = true`), all strands pointing down: at a positive crossing the strand from
the right is the upper one. -/
abbrev braidEnd {m : ℕ} (a : Fin m) (e : ℤˣ) (r : Bool) : Fin m × Bool :=
  (a, (e == 1) != r)

/-- The word of the closure of the braid `σ₁^e₁ σ₂^e₂ σ₁^e₃ σ₁` on three strands, the crossings
numbered in this order. -/
abbrev braidWord (e₁ e₂ e₃ : ℤˣ) : List (Fin 4 × Bool) :=
  [braidEnd (0 : Fin 4) e₁ false, braidEnd 1 e₂ false,
    braidEnd 1 e₂ true, braidEnd 2 e₃ true, braidEnd 3 1 false,
    braidEnd 0 e₁ true, braidEnd 2 e₃ false, braidEnd 3 1 true]

/-- The word of the closure of the braid `σ₂^e₃ σ₁^e₂ σ₂^e₁ σ₁` on three strands, the crossings
numbered as in `braidWord e₁ e₂ e₃`. -/
abbrev braidWord' (e₁ e₂ e₃ : ℤˣ) : List (Fin 4 × Bool) :=
  [braidEnd (1 : Fin 4) e₂ false, braidEnd 0 e₁ false,
    braidEnd 2 e₃ true, braidEnd 1 e₂ true, braidEnd 3 1 false,
    braidEnd 2 e₃ false, braidEnd 0 e₁ true, braidEnd 3 1 true]

/-- The words of the two braid closures have no repetition. -/
theorem braidWord_nodup :
    ∀ e₁ e₂ e₃, (braidWord e₁ e₂ e₃ : Cycle (Fin 4 × Bool)).Nodup ∧
      (braidWord' e₁ e₂ e₃ : Cycle (Fin 4 × Bool)).Nodup := by
  decide

/-- Every arrow end lies on the one circle of each of the two braid closures. -/
theorem braidWord_mem_iff :
    ∀ (e₁ e₂ e₃ : ℤˣ) (e : Fin 4 × Bool),
      (∃ i : Fin 1, ∀ j : Fin 1, e ∈ (braidWord e₁ e₂ e₃ : Cycle (Fin 4 × Bool)) ↔ j = i) ∧
        ∃ i : Fin 1, ∀ j : Fin 1, e ∈ (braidWord' e₁ e₂ e₃ : Cycle (Fin 4 × Bool)) ↔ j = i := by
  decide

/-- The Gauss diagram of the closure of the braid `σ₁^e₁ σ₂^e₂ σ₁^e₃ σ₁` on three strands, with
the crossings numbered in this order and given the signs `s`; the diagram of the closed braid has
`s = ![e₁, e₂, e₃, 1]`. -/
abbrev braidDiagram (e₁ e₂ e₃ : ℤˣ) (s : Fin 4 → ℤˣ) : GaussDiagramB 1 where
  arrows := 4
  circle := fun _ => ↑(braidWord e₁ e₂ e₃)
  sign := s
  nodup := fun _ => (braidWord_nodup e₁ e₂ e₃).1
  mem_iff := fun e => (braidWord_mem_iff e₁ e₂ e₃ e).1

/-- The Gauss diagram of the closure of the braid `σ₂^e₃ σ₁^e₂ σ₂^e₁ σ₁` on three strands, with
the crossings numbered as in `braidDiagram e₁ e₂ e₃ s`. -/
abbrev braidDiagram' (e₁ e₂ e₃ : ℤˣ) (s : Fin 4 → ℤˣ) : GaussDiagramB 1 where
  arrows := 4
  circle := fun _ => ↑(braidWord' e₁ e₂ e₃)
  sign := s
  nodup := fun _ => (braidWord_nodup e₁ e₂ e₃).2
  mem_iff := fun e => (braidWord_mem_iff e₁ e₂ e₃ e).2

/-- The step along the circle of the trefoil diagram, at two of its ends. -/
theorem next_trefoilDiagram :
    (trefoilDiagram 1).next (tail 0) = head 1 ∧ (trefoilDiagram 1).next (head 2) = tail 0 := by
  decide

/-- The step along the circles of the Hopf link diagram: each circle carries two ends. -/
theorem next_hopfDiagram :
    (hopfDiagram 1).next (tail 0) = head 1 ∧ (hopfDiagram 1).next (head 0) = tail 1 := by
  decide

/-! ### The first move -/

/-- Adding a kink of either sign to the diagram without arrows is a first move. -/
theorem isOmega1Move_unknot_kink :
    ∀ s, VirtualEquiv.IsOmega1Move unknotDiagram (kinkDiagram s) := by
  decide

/-- A kink of either sign, met first at its tail or first at its head, may be added. -/
theorem isOmega1Move_trefoil_kinkedTrefoil :
    ∀ s t d, VirtualEquiv.IsOmega1Move (trefoilDiagram s) (kinkedTrefoilDiagram s t d) := by
  decide

/-- The relation goes from the diagram with fewer arrows to the one with more. -/
theorem not_isOmega1Move_kink_unknot :
    ∀ s, ¬ VirtualEquiv.IsOmega1Move (kinkDiagram s) unknotDiagram := by
  decide

/-- A first move adds an arrow: it does not relate a diagram to itself. -/
theorem not_isOmega1Move_unknot_unknot :
    ¬ VirtualEquiv.IsOmega1Move unknotDiagram unknotDiagram := by
  decide

/-- The ends of the new arrow must be neighbours. -/
theorem not_isOmega1Move_kink_crossed :
    ∀ s t, ¬ VirtualEquiv.IsOmega1Move (kinkDiagram s) (crossedDiagram t) := by
  decide

/-- The other arrows keep their signs. -/
theorem not_isOmega1Move_of_sign_ne :
    ∀ s t d, ¬ VirtualEquiv.IsOmega1Move (trefoilDiagram s) (kinkedTrefoilDiagram (-s) t d) := by
  decide

/-! ### The second move -/

/-- Adding two parallel arrows of opposite signs to the diagram without arrows is a second move. -/
theorem isOmega2Move_unknot_bigon :
    ∀ s, VirtualEquiv.IsOmega2Move unknotDiagram (bigonDiagram s (-s)) := by
  decide

/-- The two new arrows may cross each other; the diagram reached is then not the Gauss diagram of
a plane diagram. -/
theorem isOmega2Move_unknot_crossedBigon :
    ∀ s, VirtualEquiv.IsOmega2Move unknotDiagram (crossedBigonDiagram s (-s)) := by
  decide

/-- Laying one circle of the unlink over the other is a second move: two arrows of opposite
signs between the circles. -/
theorem isOmega2Move_unlink_overlap :
    ∀ s, VirtualEquiv.IsOmega2Move unlinkDiagram (overlapDiagram s (-s)) := by
  decide

/-- The two new arrows have opposite signs. -/
theorem not_isOmega2Move_of_sign_eq :
    ∀ s, ¬ VirtualEquiv.IsOmega2Move unknotDiagram (bigonDiagram s s) ∧
      ¬ VirtualEquiv.IsOmega2Move unknotDiagram (crossedBigonDiagram s s) ∧
      ¬ VirtualEquiv.IsOmega2Move unlinkDiagram (overlapDiagram s s) := by
  decide

/-- Two kinks are not the two arrows of a second move. -/
theorem not_isOmega2Move_unknot_twoKinks :
    ∀ s t, ¬ VirtualEquiv.IsOmega2Move unknotDiagram (twoKinksDiagram s t) := by
  decide

/-- Two circles that pass once over each other are not related to the unlink by a second move:
the same strand is the upper one at both crossings of the move. -/
theorem not_isOmega2Move_unlink_clasp :
    ∀ s t, ¬ VirtualEquiv.IsOmega2Move unlinkDiagram (claspDiagram s t) := by
  decide

/-- The heads of the two new arrows must be neighbours, as well as their tails. -/
theorem not_isOmega2Move_kink_apart :
    ∀ s t, ¬ VirtualEquiv.IsOmega2Move (kinkDiagram 1) (apartDiagram s t) := by
  decide

/-- A second move adds arrows: read backwards it is not a second move. -/
theorem not_isOmega2Move_bigon_unknot :
    ∀ s, ¬ VirtualEquiv.IsOmega2Move (bigonDiagram s (-s)) unknotDiagram := by
  decide

/-! ### The third move -/

/-- The third move on the central triangle of the trefoil diagram with one crossing changed: it
is a move exactly for the signs of that diagram, `(1, -1, 1)` and `(-1, 1, -1)`.  These are the
two versions of the move in which the triangle is oriented cyclically. -/
theorem isOmega3Move_changedTrefoil_iff :
    ∀ s₀ s₁ s₂, VirtualEquiv.IsOmega3Move (changedTrefoilDiagram ![s₀, s₁, s₂])
      (threeKinksDiagram ![s₀, s₁, s₂]) ↔
      s₀ = s₂ ∧ s₁ = -s₀ := by
  decide

/-- The braid relation `σ₁^e₁ σ₂^e₂ σ₁^e₃ = σ₂^e₃ σ₁^e₂ σ₂^e₁` holds unless the middle exponent
differs from the two others, which are equal; the closures differ by a third move in exactly these
six cases, which are the six versions of the move with three strands running the same way. -/
theorem isOmega3Move_braid_iff :
    ∀ e₁ e₂ e₃, VirtualEquiv.IsOmega3Move (braidDiagram e₁ e₂ e₃ ![e₁, e₂, e₃, 1])
      (braidDiagram' e₁ e₂ e₃ ![e₁, e₂, e₃, 1]) ↔ ¬ (e₁ = e₃ ∧ e₂ ≠ e₁) := by
  decide

/-! ### Cyclic words and the step along the circles -/

/-- Renaming a cyclic word by the identity changes nothing. -/
theorem cycle_map_id {α : Type*} (s : Cycle α) : s.map id = s := by
  induction s using Quotient.inductionOn' with
  | h l => rw [Cycle.mk''_eq_coe, Cycle.map_coe, List.map_id]

/-- Renaming a cyclic word twice is renaming it by the composite. -/
theorem cycle_map_map {α β γ : Type*} (f : α → β) (g : β → γ) (s : Cycle α) :
    (s.map f).map g = s.map (g ∘ f) := by
  induction s using Quotient.inductionOn' with
  | h l => rw [Cycle.mk''_eq_coe, Cycle.map_coe, Cycle.map_coe, Cycle.map_coe, List.map_map]

/-- The entries of the filtered cyclic word are the entries that satisfy the condition. -/
theorem mem_filterCycle {α : Type*} (p : α → Bool) (s : Cycle α) (x : α) :
    x ∈ filterCycle p s ↔ x ∈ s ∧ p x = true := by
  induction s using Quotient.inductionOn' with
  | h l => exact List.mem_filter

/-- Filtering a cyclic word without repetition leaves no repetition. -/
theorem nodup_filterCycle {α : Type*} (p : α → Bool) (s : Cycle α) (h : s.Nodup) :
    (filterCycle p s).Nodup := by
  induction s using Quotient.inductionOn' with
  | h l => exact List.Nodup.filter p h

/-- A product of permutations that all fix `x` fixes `x`. -/
theorem list_prod_apply_of_forall_fix {α : Type*} (l : List (Equiv.Perm α)) (x : α)
    (h : ∀ p ∈ l, p x = x) : l.prod x = x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    exact h p List.mem_cons_self

/-- A product of permutations of which only one moves `x`, and the others fix its image. -/
theorem map_prod_apply {ι α : Type*} (f : ι → Equiv.Perm α) (l : List ι) (hl : l.Nodup) (i : ι)
    (hi : i ∈ l) (x : α) (h : ∀ j, j ≠ i → f j x = x ∧ f j (f i x) = f i x) :
    (l.map f).prod x = f i x := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [List.nodup_cons] at hl
    by_cases hji : j = i
    · subst hji
      rw [list_prod_apply_of_forall_fix]
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      exact (h k fun hkj => hl.1 (hkj ▸ hk)).1
    · have hi' : i ∈ l := by
        rcases List.mem_cons.1 hi with rfl | h'
        · exact absurd rfl hji
        · exact h'
      rw [ih hl.2 hi']
      exact (h j hji).2

/-- On the ends of a circle, `next` is the successor in the cyclic word of that circle. -/
theorem next_apply_of_mem (D : GaussDiagramB n) {i : Fin n} {x : Fin D.arrows × Bool}
    (hx : x ∈ D.circle i) : D.next x = (D.circle i).next (D.nodup i) x hx := by
  rw [← Cycle.formPerm_apply_mem_eq_next]
  unfold next
  rw [List.ofFn_eq_map]
  refine map_prod_apply (fun j => (D.circle j).formPerm (D.nodup j)) _ (List.nodup_finRange n) i
    (List.mem_finRange i) x ?_
  intro j hj
  constructor
  · exact Cycle.formPerm_eq_self_of_notMem _ _ _ fun hxj => hj (D.circle_unique x hxj hx)
  · refine Cycle.formPerm_eq_self_of_notMem _ _ _ fun hxj => hj (D.circle_unique _ hxj ?_)
    rw [Cycle.formPerm_apply_mem_eq_next _ _ _ hx]
    exact Cycle.next_mem _ _ _ _

/-- Stepping along a circle stays on the circle. -/
theorem next_mem (D : GaussDiagramB n) {i : Fin n} {x : Fin D.arrows × Bool}
    (hx : x ∈ D.circle i) : D.next x ∈ D.circle i := by
  rw [D.next_apply_of_mem hx]
  exact Cycle.next_mem _ _ _ _

/-- Neighbours lie on one circle. -/
theorem Adjacent.mem_circle_iff {D : GaussDiagramB n} {x y : Fin D.arrows × Bool}
    (h : D.Adjacent x y) (i : Fin n) : x ∈ D.circle i ↔ y ∈ D.circle i := by
  rcases h with h | h
  · constructor
    · intro hx
      exact h ▸ D.next_mem hx
    · intro hy
      obtain ⟨j, hj⟩ := D.exists_mem_circle x
      have := D.circle_unique y (h ▸ D.next_mem hj) hy
      exact this ▸ hj
  · constructor
    · intro hx
      obtain ⟨j, hj⟩ := D.exists_mem_circle y
      have := D.circle_unique x (h ▸ D.next_mem hj) hx
      exact this ▸ hj
    · intro hy
      exact h ▸ D.next_mem hy

/-! ### Renumbering -/

/-- Every Gauss diagram is isomorphic to itself. -/
theorem Iso.refl (D : GaussDiagramB n) : D.Iso D := by
  refine ⟨1, Equiv.refl _, fun i => ?_, fun _ => rfl⟩
  have h : (Prod.map (Equiv.refl (Fin D.arrows)) id : Fin D.arrows × Bool → _) = id := by
    funext x
    rfl
  rw [h, cycle_map_id]
  rfl

/-- Isomorphism of Gauss diagrams is symmetric. -/
theorem Iso.symm {D D' : GaussDiagramB n} (h : D.Iso D') : D'.Iso D := by
  obtain ⟨ρ, σ, h₁, h₂⟩ := h
  refine ⟨ρ⁻¹, σ.symm, fun j => ?_, fun a => ?_⟩
  · have hj : D'.circle j = (D.circle (ρ⁻¹ j)).map (Prod.map σ id) := by
      rw [h₁]
      simp
    rw [hj, cycle_map_map]
    have h : (Prod.map σ.symm id ∘ Prod.map σ id : Fin D.arrows × Bool → _) = id := by
      funext x
      exact Prod.ext (σ.symm_apply_apply _) rfl
    rw [h, cycle_map_id]
  · rw [h₂, Equiv.apply_symm_apply]

/-- Isomorphism of Gauss diagrams is transitive. -/
theorem Iso.trans {D D' D'' : GaussDiagramB n} (h : D.Iso D') (h' : D'.Iso D'') : D.Iso D'' := by
  obtain ⟨ρ, σ, h₁, h₂⟩ := h
  obtain ⟨ρ', σ', h₁', h₂'⟩ := h'
  refine ⟨ρ' * ρ, σ.trans σ', fun i => ?_, fun a => ?_⟩
  · rw [Equiv.Perm.mul_apply, ← h₁', ← h₁, cycle_map_map]
    rfl
  · rw [h₂, h₂']
    rfl

/-- Renumbered diagrams have equally many arrows. -/
theorem Iso.arrows_eq {D D' : GaussDiagramB n} (h : D.Iso D') : D.arrows = D'.arrows := by
  obtain ⟨-, σ, -, -⟩ := h
  simpa using Fintype.card_congr σ

/-- Renumbered diagrams have the same writhe. -/
theorem Iso.writhe_eq {D D' : GaussDiagramB n} (h : D.Iso D') : D.writhe = D'.writhe := by
  obtain ⟨-, σ, -, h₂⟩ := h
  unfold writhe
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun a _ => by rw [h₂]

/-- A trefoil diagram with its arrows numbered in another order. -/
theorem iso_trefoilDiagram (s : ℤˣ) :
    Iso (trefoilDiagram s)
      ⟨3, fun _ => ↑[tail (2 : Fin 3), head 0, tail 1, head 2, tail 0, head 1], by decide,
        by decide, fun _ => s⟩ := by
  revert s
  decide

/-- The two circles may be renumbered. -/
theorem iso_overlap_underlap : ∀ s t, Iso (overlapDiagram s t) (underlapDiagram s t) := by
  decide

/-- Exchanging the two circles is one step between Gauss diagrams: the circles are not numbered. -/
theorem step_overlap_underlap :
    ∀ s t, VirtualEquiv.Step (overlapDiagram s t) (underlapDiagram s t) :=
  fun s t => Or.inl (iso_overlap_underlap s t)

/-- A renumbering of the arrows alone does not exchange the two circles. -/
theorem not_exists_equiv_overlap_underlap :
    ∀ s t, ¬ ∃ σ : Fin 2 ≃ Fin 2, ∀ i,
      ((overlapDiagram s t).circle i).map (Prod.map σ id) = (underlapDiagram s t).circle i := by
  decide

/-- The signs are kept: the two trefoil diagrams differ. -/
theorem not_iso_trefoilDiagram : ¬ Iso (trefoilDiagram 1) (trefoilDiagram (-1)) := by
  decide

/-- The directions of the arrows are kept. -/
theorem not_iso_kinkedTrefoilDiagram :
    ∀ s t, ¬ Iso (kinkedTrefoilDiagram s t false) (kinkedTrefoilDiagram s t true) := by
  decide

/-- The cyclic orders are kept. -/
theorem not_iso_bigon_crossedBigon :
    ∀ s t s' t', ¬ Iso (bigonDiagram s t) (crossedBigonDiagram s' t') := by
  decide

/-! ### Subdiagrams and the numbers of arrows -/

/-- Two signs with product `-1` add up to zero. -/
theorem units_add_eq_zero {u v : ℤˣ} (h : u * v = -1) : (u : ℤ) + (v : ℤ) = 0 := by
  revert u v
  decide

/-- An end lies on a circle of `D` exactly if its image lies on that circle of `D'`, as soon as the
words of `D`, renamed by `ι`, are the words of `D'` without the ends outside the range of `ι`. -/
theorem mem_circle_iff_of_map_eq_filterCycle {D D' : GaussDiagramB n}
    {ι : Fin D.arrows → Fin D'.arrows}
    (h : ∀ i, (D.circle i).map (Prod.map ι id) =
      filterCycle (fun e => decide (∃ b, ι b = e.1)) (D'.circle i))
    (e : Fin D.arrows × Bool) (i : Fin n) :
    e ∈ D.circle i ↔ (ι e.1, e.2) ∈ D'.circle i := by
  have key : ∀ j, e ∈ D.circle j → (ι e.1, e.2) ∈ D'.circle j := by
    intro j he
    have h1 : Prod.map ι id e ∈ (D.circle j).map (Prod.map ι id) :=
      Cycle.mem_map.2 ⟨e, he, rfl⟩
    rw [h j, mem_filterCycle] at h1
    exact h1.1
  refine ⟨key i, fun he => ?_⟩
  obtain ⟨j, hj⟩ := D.exists_mem_circle e
  rw [← D'.circle_unique _ (key j hj) he]
  exact hj

/-- The condition on the words alone forces the renaming of the arrows to be injective. -/
theorem injective_of_map_eq_filterCycle {D D' : GaussDiagramB n} {ι : Fin D.arrows → Fin D'.arrows}
    (h : ∀ i, (D.circle i).map (Prod.map ι id) =
      filterCycle (fun e => decide (∃ b, ι b = e.1)) (D'.circle i)) :
    Function.Injective ι := by
  intro b b' hb
  obtain ⟨i, hi⟩ := D.exists_mem_circle (tail b)
  have hi' : tail b' ∈ D.circle i := by
    rw [mem_circle_iff_of_map_eq_filterCycle h]
    have := (mem_circle_iff_of_map_eq_filterCycle h (tail b) i).1 hi
    simp only [tail] at this ⊢
    rw [← hb]
    exact this
  have hnd : ((D.circle i).map (Prod.map ι id)).Nodup := by
    rw [h i]
    exact nodup_filterCycle _ _ (D'.nodup i)
  have hinj : ∀ x ∈ D.circle i, ∀ y ∈ D.circle i, Prod.map ι id x = Prod.map ι id y → x = y := by
    revert hnd
    refine Quotient.inductionOn' (D.circle i) fun l hnd => ?_
    exact fun x hx y hy hxy => List.inj_on_of_nodup_map hnd hx hy hxy
  have := hinj _ hi _ hi' (by simp [tail, hb])
  simpa [tail] using this

/-- In the definition of a subdiagram the injectivity of the renaming follows from the rest. -/
theorem isSubdiagram_iff {D D' : GaussDiagramB n} {ι : Fin D.arrows → Fin D'.arrows} :
    IsSubdiagram D D' ι ↔
      (∀ i, (D.circle i).map (Prod.map ι id) =
        filterCycle (fun e => decide (∃ b, ι b = e.1)) (D'.circle i)) ∧
      ∀ b, D.sign b = D'.sign (ι b) :=
  ⟨fun h => h.2, fun h => ⟨injective_of_map_eq_filterCycle h.1, h⟩⟩

/-- An end lies on a circle of a subdiagram exactly if its image lies on that circle. -/
theorem IsSubdiagram.mem_circle_iff {D D' : GaussDiagramB n} {ι : Fin D.arrows → Fin D'.arrows}
    (h : IsSubdiagram D D' ι) (e : Fin D.arrows × Bool) (i : Fin n) :
    e ∈ D.circle i ↔ (ι e.1, e.2) ∈ D'.circle i :=
  mem_circle_iff_of_map_eq_filterCycle h.2.1 e i

/-- The arrows of a subdiagram are different arrows of the larger diagram. -/
theorem IsSubdiagram.injective {D D' : GaussDiagramB n} {ι : Fin D.arrows → Fin D'.arrows}
    (h : IsSubdiagram D D' ι) : Function.Injective ι :=
  h.1

/-- The first move adds one arrow. -/
theorem VirtualEquiv.IsOmega1Move.arrows_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move D D') :
    D'.arrows = D.arrows + 1 := by
  obtain ⟨a, ι, hι, -, hsub⟩ := h
  have h1 : (Finset.univ.image ι).card = D.arrows := by
    rw [Finset.card_image_of_injective _ hsub.injective, Finset.card_univ, Fintype.card_fin]
  have h2 : Finset.univ.image ι = Finset.univ.erase a := by
    ext x
    simp [hι x]
  rw [h2, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h1
  have := a.pos
  omega

/-- The first move changes the writhe by the sign of the new arrow, that is by `1` or by `-1`. -/
theorem VirtualEquiv.IsOmega1Move.writhe_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move D D') :
    D'.writhe = D.writhe + 1 ∨ D'.writhe = D.writhe - 1 := by
  obtain ⟨a, ι, hι, -, hsub⟩ := h
  have h2 : Finset.univ.image ι = Finset.univ.erase a := by
    ext x
    simp [hι x]
  have h3 : D'.writhe = (D'.sign a : ℤ) + D.writhe := by
    unfold writhe
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← h2,
      Finset.sum_image fun x _ y _ hxy => hsub.injective hxy]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by rw [hsub.2.2]
  rcases Int.units_eq_one_or (D'.sign a) with hs | hs
  · left
    rw [h3, hs]
    simp [add_comm]
  · right
    rw [h3, hs]
    simp
    ring

/-- The second move adds two arrows. -/
theorem VirtualEquiv.IsOmega2Move.arrows_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega2Move D D') :
    D'.arrows = D.arrows + 2 := by
  obtain ⟨a, b, ι, hab, hι, hs, -, -, hsub⟩ := h
  have h1 : (Finset.univ.image ι).card = D.arrows := by
    rw [Finset.card_image_of_injective _ hsub.injective, Finset.card_univ, Fintype.card_fin]
  have h2 : Finset.univ.image ι = (Finset.univ.erase a).erase b := by
    ext x
    simp [hι x, and_comm]
  rw [h2, Finset.card_erase_of_mem (by simp [hab.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h1
  have h3 : 2 ≤ D'.arrows := by
    have : ({a, b} : Finset (Fin D'.arrows)).card ≤ Fintype.card (Fin D'.arrows) :=
      Finset.card_le_univ _
    rwa [Finset.card_pair hab, Fintype.card_fin] at this
  omega

/-- The second move keeps the writhe: the signs of the two new arrows cancel. -/
theorem VirtualEquiv.IsOmega2Move.writhe_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega2Move D D') :
    D'.writhe = D.writhe := by
  obtain ⟨a, b, ι, hab, hι, hs, -, -, hsub⟩ := h
  have h2 : Finset.univ.image ι = (Finset.univ.erase a).erase b := by
    ext x
    simp [hι x, and_comm]
  unfold writhe
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (show b ∈ Finset.univ.erase a by simp [hab.symm]), ← h2,
    Finset.sum_image fun x _ y _ hxy => hsub.injective hxy, ← add_assoc,
    units_add_eq_zero hs, zero_add]
  exact Finset.sum_congr rfl fun b _ => by rw [hsub.2.2]

/-- The third move keeps the number of arrows. -/
theorem VirtualEquiv.IsOmega3Move.arrows_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') :
    D'.arrows = D.arrows := by
  obtain ⟨-, -, -, -, σ, -⟩ := h
  simpa using (Fintype.card_congr σ).symm

/-- The third move keeps the writhe. -/
theorem VirtualEquiv.IsOmega3Move.writhe_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') :
    D'.writhe = D.writhe := by
  obtain ⟨-, -, -, -, σ, -, -, -, -, -, -, -, hs⟩ := h
  unfold writhe
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun a _ => by rw [hs]

/-! ### Virtual equivalence and virtual links -/

/-- One step is a virtual equivalence. -/
theorem VirtualEquiv.Step.virtualEquiv {D D' : GaussDiagramB n} (h : VirtualEquiv.Step D D') :
    D.VirtualEquiv D' :=
  Relation.EqvGen.rel _ _ h

/-- Isomorphic Gauss diagrams are virtually equivalent. -/
theorem Iso.virtualEquiv {D D' : GaussDiagramB n} (h : D.Iso D') : D.VirtualEquiv D' :=
  VirtualEquiv.Step.virtualEquiv (Or.inl h)

/-- A Gauss diagram and the same diagram with its arrows renumbered differ only in the
numbering. -/
theorem iso_relabel (D : GaussDiagramB n) (σ : Equiv.Perm (Fin D.arrows)) : D.Iso (D.relabel σ) :=
  ⟨Equiv.refl _, σ, fun _ => rfl, fun a => (D.sign_relabel σ a).symm⟩

/-- The numbering of the arrows does not matter for the virtual link: renumbering the arrows of a
Gauss diagram gives a virtually equivalent diagram. -/
theorem virtualEquiv_relabel (D : GaussDiagramB n) (σ : Equiv.Perm (Fin D.arrows)) :
    D.VirtualEquiv (D.relabel σ) :=
  (iso_relabel D σ).virtualEquiv

/-- A first move is a virtual equivalence. -/
theorem VirtualEquiv.IsOmega1Move.virtualEquiv {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move D D') :
    D.VirtualEquiv D' :=
  VirtualEquiv.Step.virtualEquiv (Or.inr (Or.inl h))

/-- A second move is a virtual equivalence. -/
theorem VirtualEquiv.IsOmega2Move.virtualEquiv {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega2Move D D') :
    D.VirtualEquiv D' :=
  VirtualEquiv.Step.virtualEquiv (Or.inr (Or.inr (Or.inl h)))

/-- A third move is a virtual equivalence. -/
theorem VirtualEquiv.IsOmega3Move.virtualEquiv {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') :
    D.VirtualEquiv D' :=
  VirtualEquiv.Step.virtualEquiv (Or.inr (Or.inr (Or.inr h)))

/-- Virtual equivalence is an equivalence relation. -/
theorem virtualEquiv_equivalence : Equivalence (VirtualEquiv (n := n)) :=
  Relation.EqvGen.is_equivalence _

/-- Virtual equivalence is reflexive. -/
theorem VirtualEquiv.refl (D : GaussDiagramB n) : D.VirtualEquiv D :=
  virtualEquiv_equivalence.refl D

/-- Virtual equivalence is symmetric. -/
theorem VirtualEquiv.symm {D D' : GaussDiagramB n} (h : D.VirtualEquiv D') : D'.VirtualEquiv D :=
  virtualEquiv_equivalence.symm h

/-- Virtual equivalence is transitive. -/
theorem VirtualEquiv.trans {D D' D'' : GaussDiagramB n} (h : D.VirtualEquiv D')
    (h' : D'.VirtualEquiv D'') : D.VirtualEquiv D'' :=
  virtualEquiv_equivalence.trans h h'

/-- A quantity that no step changes is the same for virtually equivalent diagrams. -/
theorem VirtualEquiv.eq_of_forall_step {α : Type*} (f : GaussDiagramB n → α)
    (hf : ∀ D D' : GaussDiagramB n, VirtualEquiv.Step D D' → f D = f D') {D D' : GaussDiagramB n}
    (h : D.VirtualEquiv D') : f D = f D' := by
  induction h with
  | rel D D' h => exact hf D D' h
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- In the quotient by virtual equivalence, the set of virtual links, two Gauss diagrams have the
same class exactly if they are virtually equivalent. -/
theorem quotMk_virtualEquiv_eq_iff {D D' : GaussDiagramB n} :
    Quot.mk VirtualEquiv D = Quot.mk VirtualEquiv D' ↔ D.VirtualEquiv D' :=
  Quot.eq.trans virtualEquiv_equivalence.eqvGen_iff

/-- A quantity that no step changes is a function of the virtual link. -/
theorem exists_forall_quotMk_virtualEquiv {α : Type*} (f : GaussDiagramB n → α)
    (hf : ∀ D D' : GaussDiagramB n, VirtualEquiv.Step D D' → f D = f D') :
    ∃ g : Quot (VirtualEquiv (n := n)) → α, ∀ D : GaussDiagramB n, g (Quot.mk _ D) = f D :=
  ⟨Quot.lift f fun _ _ h => VirtualEquiv.eq_of_forall_step f hf h, fun _ => rfl⟩

/-- Each kind of step is a step. -/
theorem step_examples :
    VirtualEquiv.Step (overlapDiagram 1 (-1)) (underlapDiagram 1 (-1)) ∧
      VirtualEquiv.Step unknotDiagram (kinkDiagram 1) ∧
      VirtualEquiv.Step unknotDiagram (bigonDiagram 1 (-1)) ∧
      VirtualEquiv.Step (changedTrefoilDiagram ![1, -1, 1]) (threeKinksDiagram ![1, -1, 1]) := by
  decide

/-- A step from the unknot diagram goes to a diagram with at most two arrows. -/
theorem not_step_unknot_trefoil : ∀ s, ¬ VirtualEquiv.Step unknotDiagram (trefoilDiagram s) := by
  decide

/-- A trefoil diagram with a kink is virtually equivalent to the trefoil diagram. -/
theorem virtualEquiv_trefoil_kinkedTrefoil (s t : ℤˣ) (d : Bool) :
    VirtualEquiv (trefoilDiagram s) (kinkedTrefoilDiagram s t d) :=
  (isOmega1Move_trefoil_kinkedTrefoil s t d).virtualEquiv

/-- A kink can be removed: the moves are used in both directions. -/
theorem virtualEquiv_kink_unknot : ∀ s, VirtualEquiv (kinkDiagram s) unknotDiagram :=
  fun s => (isOmega1Move_unknot_kink s).virtualEquiv.symm

/-- A Gauss diagram of a plane diagram may be virtually equivalent to one that no plane diagram
gives: the unknot diagram and two crossed arrows of opposite signs. -/
theorem virtualEquiv_unknot_crossedBigon (s : ℤˣ) :
    VirtualEquiv unknotDiagram (crossedBigonDiagram s (-s)) :=
  (isOmega2Move_unknot_crossedBigon s).virtualEquiv

/-- The trefoil diagram with one crossing changed is a diagram of the unknot: a third move makes
three kinks of it, and three first moves remove them. -/
theorem virtualEquiv_changedTrefoil_unknot :
    VirtualEquiv (changedTrefoilDiagram ![1, -1, 1]) unknotDiagram := by
  have h₁ : VirtualEquiv.IsOmega3Move (changedTrefoilDiagram ![1, -1, 1])
      (threeKinksDiagram ![1, -1, 1]) := by
    decide
  have h₂ : VirtualEquiv.IsOmega1Move (twoKinksDiagram 1 1)
      (threeKinksDiagram ![1, -1, 1]) := by decide
  have h₃ : VirtualEquiv.IsOmega1Move (kinkDiagram 1) (twoKinksDiagram 1 1) := by decide
  have h₄ : VirtualEquiv.IsOmega1Move unknotDiagram (kinkDiagram 1) := by decide
  exact h₁.virtualEquiv.trans (h₂.virtualEquiv.symm.trans
    (h₃.virtualEquiv.symm.trans h₄.virtualEquiv.symm))

/-! ### An invariant: the signs of the arrows between different circles -/

/-- The sum of the signs of the arrows whose two ends lie on different circles.  For the Gauss
diagram of a plane diagram of a link this is twice the sum of the linking numbers of the pairs of
components. -/
def mixedWrithe (D : GaussDiagramB n) : ℤ :=
  ∑ a, if ∃ i, tail a ∈ D.circle i ∧ head a ∈ D.circle i then 0 else (D.sign a : ℤ)

/-- A bijection between the arrows that keeps the signs and the property of joining two circles
keeps the mixed writhe. -/
theorem mixedWrithe_eq_of_equiv {D D' : GaussDiagramB n} (σ : Fin D.arrows ≃ Fin D'.arrows)
    (hs : ∀ a, D'.sign (σ a) = D.sign a)
    (hm : ∀ a, (∃ i, tail (σ a) ∈ D'.circle i ∧ head (σ a) ∈ D'.circle i) ↔
      ∃ i, tail a ∈ D.circle i ∧ head a ∈ D.circle i) :
    D'.mixedWrithe = D.mixedWrithe := by
  unfold mixedWrithe
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs a]
  exact if_congr (hm a) rfl rfl

/-- A renumbering carries the ends on a circle to the ends on the renumbered circle. -/
theorem Iso.exists_mem_circle_iff {D D' : GaussDiagramB n} (h : D.Iso D') :
    ∃ (ρ : Equiv.Perm (Fin n)) (σ : Fin D.arrows ≃ Fin D'.arrows),
      (∀ a, D'.sign (σ a) = D.sign a) ∧
        ∀ (e : Fin D.arrows × Bool) (i : Fin n),
          (σ e.1, e.2) ∈ D'.circle (ρ i) ↔ e ∈ D.circle i := by
  obtain ⟨ρ, σ, h₁, h₂⟩ := h
  refine ⟨ρ, σ, fun a => (h₂ a).symm, fun e i => ?_⟩
  rw [← h₁ i, Cycle.mem_map]
  constructor
  · rintro ⟨e', he', h⟩
    have : e' = e :=
      Prod.ext (σ.injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
    exact this ▸ he'
  · exact fun he => ⟨e, he, rfl⟩

/-- Isomorphic Gauss diagrams have the same mixed writhe. -/
theorem Iso.mixedWrithe_eq {D D' : GaussDiagramB n} (h : D.Iso D') :
    D'.mixedWrithe = D.mixedWrithe := by
  obtain ⟨ρ, σ, hs, hm⟩ := h.exists_mem_circle_iff
  refine mixedWrithe_eq_of_equiv σ hs fun a => ⟨?_, ?_⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨ρ.symm i, (hm (tail a) _).1 ?_, (hm (head a) _).1 ?_⟩
    · simpa [tail] using h1
    · simpa [head] using h2
  · rintro ⟨i, h1, h2⟩
    exact ⟨ρ i, (hm (tail a) i).2 h1, (hm (head a) i).2 h2⟩

/-- An arrow of a subdiagram has both ends on one circle exactly if its image has. -/
theorem IsSubdiagram.exists_mem_circle_iff {D D' : GaussDiagramB n}
    {ι : Fin D.arrows → Fin D'.arrows} (h : IsSubdiagram D D' ι) (b : Fin D.arrows) :
    (∃ i, tail (ι b) ∈ D'.circle i ∧ head (ι b) ∈ D'.circle i) ↔
      ∃ i, tail b ∈ D.circle i ∧ head b ∈ D.circle i := by
  simp only [h.mem_circle_iff, tail, head]

/-- The first move keeps the invariant: the two ends of the new arrow lie on one circle. -/
theorem VirtualEquiv.IsOmega1Move.mixedWrithe_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move D D') :
    D'.mixedWrithe = D.mixedWrithe := by
  obtain ⟨a, ι, hι, hadj, hsub⟩ := h
  have h2 : Finset.univ.image ι = Finset.univ.erase a := by
    ext x
    simp [hι x]
  have ha : ∃ i, tail a ∈ D'.circle i ∧ head a ∈ D'.circle i := by
    obtain ⟨i, hi⟩ := D'.exists_mem_circle (tail a)
    exact ⟨i, hi, (hadj.mem_circle_iff i).1 hi⟩
  unfold mixedWrithe
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← h2,
    Finset.sum_image fun x _ y _ hxy => hsub.injective hxy, if_pos ha, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsub.2.2 b]
  exact if_congr (hsub.exists_mem_circle_iff b) rfl rfl

/-- The second move keeps the invariant: the two new arrows join the same circles and have
opposite signs. -/
theorem VirtualEquiv.IsOmega2Move.mixedWrithe_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega2Move D D') :
    D'.mixedWrithe = D.mixedWrithe := by
  obtain ⟨a, b, ι, hab, hι, hs, hT, hH, hsub⟩ := h
  have h2 : Finset.univ.image ι = (Finset.univ.erase a).erase b := by
    ext x
    simp [hι x, and_comm]
  have hiff : (∃ i, tail a ∈ D'.circle i ∧ head a ∈ D'.circle i) ↔
      ∃ i, tail b ∈ D'.circle i ∧ head b ∈ D'.circle i := by
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨i, (hT.mem_circle_iff i).1 h1, (hH.mem_circle_iff i).1 h2⟩
    · rintro ⟨i, h1, h2⟩
      exact ⟨i, (hT.mem_circle_iff i).2 h1, (hH.mem_circle_iff i).2 h2⟩
  have hsum : (if ∃ i, tail a ∈ D'.circle i ∧ head a ∈ D'.circle i then 0 else (D'.sign a : ℤ)) +
      (if ∃ i, tail b ∈ D'.circle i ∧ head b ∈ D'.circle i then 0 else (D'.sign b : ℤ)) = 0 := by
    by_cases hc : ∃ i, tail a ∈ D'.circle i ∧ head a ∈ D'.circle i
    · rw [if_pos hc, if_pos (hiff.1 hc), add_zero]
    · rw [if_neg hc, if_neg fun h => hc (hiff.2 h), units_add_eq_zero hs]
  unfold mixedWrithe
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (show b ∈ Finset.univ.erase a by simp [hab.symm]), ← h2,
    Finset.sum_image fun x _ y _ hxy => hsub.injective hxy, ← add_assoc, hsum, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsub.2.2 b]
  exact if_congr (hsub.exists_mem_circle_iff b) rfl rfl

/-- Exchanging two ends that lie on the same circle does not change the circle of any end. -/
theorem swap_mem_circle_iff (D : GaussDiagramB n) {u v : Fin D.arrows × Bool}
    (huv : ∀ i, u ∈ D.circle i ↔ v ∈ D.circle i) (e : Fin D.arrows × Bool) (i : Fin n) :
    Equiv.swap u v e ∈ D.circle i ↔ e ∈ D.circle i := by
  by_cases h1 : e = u
  · subst h1
    rw [Equiv.swap_apply_left]
    exact (huv i).symm
  · by_cases h2 : e = v
    · subst h2
      rw [Equiv.swap_apply_right]
      exact huv i
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- An end that follows another one is its neighbour. -/
theorem Follows.adjacent {D : GaussDiagramB n} {o : ℤˣ} {x y : Fin D.arrows × Bool}
    (h : D.Follows o x y) : D.Adjacent x y := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- The third move keeps every arrow end on its circle. -/
theorem VirtualEquiv.IsOmega3Move.exists_mem_circle_iff {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') :
    ∃ σ : Fin D.arrows ≃ Fin D'.arrows, (∀ a, D'.sign (σ a) = D.sign a) ∧
      ∀ (e : Fin D.arrows × Bool) (i : Fin n), (σ e.1, e.2) ∈ D'.circle i ↔ e ∈ D.circle i := by
  obtain ⟨a, b, c, o, σ, -, -, -, hT, hM, hB, hc, hs⟩ := h
  refine ⟨σ, hs, fun e i => ?_⟩
  have hswap : ∀ e', triangleSwap a b c e' ∈ D.circle i ↔ e' ∈ D.circle i := by
    intro e'
    unfold triangleSwap
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      D.swap_mem_circle_iff hT.adjacent.mem_circle_iff,
      D.swap_mem_circle_iff hM.adjacent.mem_circle_iff,
      D.swap_mem_circle_iff hB.adjacent.mem_circle_iff]
  rw [hc i, Cycle.mem_map]
  constructor
  · rintro ⟨e', he', h⟩
    have h' : triangleSwap a b c e' = e :=
      Prod.ext (σ.injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
    rw [← h']
    exact (hswap e').2 he'
  · intro he
    refine ⟨(triangleSwap a b c).symm e, ?_, ?_⟩
    · rw [← hswap, Equiv.apply_symm_apply]
      exact he
    · simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rfl

/-- The third move keeps the mixed writhe. -/
theorem VirtualEquiv.IsOmega3Move.mixedWrithe_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') :
    D'.mixedWrithe = D.mixedWrithe := by
  obtain ⟨σ, hs, hm⟩ := h.exists_mem_circle_iff
  refine mixedWrithe_eq_of_equiv σ hs fun a => ?_
  simp only [← hm, tail, head]

/-- The sum of the signs of the arrows between different circles is an invariant of virtual
links. -/
theorem VirtualEquiv.mixedWrithe_eq {D D' : GaussDiagramB n} (h : D.VirtualEquiv D') :
    D.mixedWrithe = D'.mixedWrithe := by
  refine VirtualEquiv.eq_of_forall_step mixedWrithe ?_ h
  rintro D D' (h | h | h | h)
  · exact h.mixedWrithe_eq.symm
  · exact h.mixedWrithe_eq.symm
  · exact h.mixedWrithe_eq.symm
  · exact h.mixedWrithe_eq.symm

/-- Both arrows of the clasp join the two circles. -/
theorem mixedWrithe_claspDiagram : ∀ s t, (claspDiagram s t).mixedWrithe = s + t := by
  decide

/-- The unlink diagram has no arrow. -/
theorem mixedWrithe_unlinkDiagram : unlinkDiagram.mixedWrithe = 0 := by
  decide

/-- On one circle no arrow joins two circles. -/
theorem mixedWrithe_trefoilDiagram : ∀ s, (trefoilDiagram s).mixedWrithe = 0 := by
  decide

/-- The Hopf link diagrams are not virtually equivalent to the diagram of two unlinked circles. -/
theorem not_virtualEquiv_clasp_unlink (s : ℤˣ) :
    ¬ VirtualEquiv (claspDiagram s s) unlinkDiagram := by
  intro h
  have := h.mixedWrithe_eq
  rw [mixedWrithe_claspDiagram, mixedWrithe_unlinkDiagram] at this
  clear h
  revert s
  decide

/-- The two Hopf link diagrams, with positive and with negative crossings, are not virtually
equivalent. -/
theorem not_virtualEquiv_clasp_pos_neg :
    ¬ VirtualEquiv (claspDiagram 1 1) (claspDiagram (-1) (-1)) := by
  intro h
  have := h.mixedWrithe_eq
  rw [mixedWrithe_claspDiagram, mixedWrithe_claspDiagram] at this
  revert this
  decide

/-! ### The third move is symmetric -/

/-- The cyclic permutation of a list, carried along an injective map. -/
theorem formPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (φ : α → β)
    (hφ : Function.Injective φ) (l : List α) (hl : l.Nodup) (x : α) (hx : x ∈ l) :
    (l.map φ).formPerm (φ x) = φ (l.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 := List.formPerm_apply_getElem l hl i hi
  have h2 := List.formPerm_apply_getElem (l.map φ) (hl.map hφ) i (by simpa using hi)
  rw [h1]
  simpa only [List.getElem_map, List.length_map] using h2

/-- The cyclic permutation of a cyclic word, carried along an injective map. -/
theorem cycle_formPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (φ : α → β)
    (hφ : Function.Injective φ) (s : Cycle α) (hs : s.Nodup) (hs' : (s.map φ).Nodup) (x : α)
    (hx : x ∈ s) : (s.map φ).formPerm hs' (φ x) = φ (s.formPerm hs x) := by
  revert hs hs' hx
  refine Quotient.inductionOn' s fun l hs hs' hx => ?_
  exact formPerm_map_apply φ hφ l hs x hx

/-- Renaming the ends along a bijection that carries circles to circles commutes with the step
along the circles. -/
theorem next_map_apply {D D' : GaussDiagramB n} (φ : Fin D.arrows × Bool ≃ Fin D'.arrows × Bool)
    (h : ∀ i, D'.circle i = (D.circle i).map φ) (e : Fin D.arrows × Bool) :
    D'.next (φ e) = φ (D.next e) := by
  obtain ⟨i, hi⟩ := D.exists_mem_circle e
  have hi' : φ e ∈ D'.circle i := by
    rw [h i]
    exact Cycle.mem_map.2 ⟨e, hi, rfl⟩
  rw [D.next_apply_of_mem hi, D'.next_apply_of_mem hi', ← Cycle.formPerm_apply_mem_eq_next,
    ← Cycle.formPerm_apply_mem_eq_next]
  have key : ∀ (s' : Cycle (Fin D'.arrows × Bool)) (hs' : s'.Nodup),
      s' = (D.circle i).map φ →
        s'.formPerm hs' (φ e) = φ ((D.circle i).formPerm (D.nodup i) e) := by
    rintro s' hs' rfl
    exact cycle_formPerm_map_apply φ φ.injective _ _ _ e hi
  exact key _ _ (h i)

/-- The exchange of a triangle move on the six ends of its arrows. -/
theorem triangleSwap_apply {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triangleSwap a b c (tail a) = tail b ∧ triangleSwap a b c (tail b) = tail a ∧
      triangleSwap a b c (head a) = tail c ∧ triangleSwap a b c (tail c) = head a ∧
      triangleSwap a b c (head b) = head c ∧ triangleSwap a b c (head c) = head b := by
  simp [triangleSwap, tail, head, Equiv.swap_apply_def, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

/-- The product of three commuting involutions is an involution. -/
theorem mul_mul_mul_self_of_commute {M : Type*} [Monoid M] {x y z : M} (hxy : Commute x y)
    (hxz : Commute x z) (hyz : Commute y z) (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) :
    x * y * z * (x * y * z) = 1 := by
  calc x * y * z * (x * y * z) = x * (y * (z * (x * (y * z)))) := by simp only [mul_assoc]
    _ = x * (y * (x * (z * (y * z)))) := by rw [hxz.symm.left_comm]
    _ = x * (x * (y * (z * (y * z)))) := by rw [hxy.symm.left_comm]
    _ = x * (x * (y * (y * (z * z)))) := by rw [hyz.symm.left_comm]
    _ = 1 := by rw [hz, mul_one, hy, mul_one, hx]

/-- Exchanging the ends of a triangle twice changes nothing. -/
theorem triangleSwap_mul_self {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : triangleSwap a b c * triangleSwap a b c = 1 :=
  mul_mul_mul_self_of_commute
    (Equiv.Perm.disjoint_swap_swap (by simp [tail, head, hab, hac, hbc])).commute
    (Equiv.Perm.disjoint_swap_swap (by simp [tail, head, hab, hbc])).commute
    (Equiv.Perm.disjoint_swap_swap (by simp [tail, head, hab, hac, hbc])).commute
    (Equiv.swap_mul_self _ _) (Equiv.swap_mul_self _ _) (Equiv.swap_mul_self _ _)

/-- A transposition, carried along a bijection. -/
theorem swap_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (u v x : α) :
    Equiv.swap (e u) (e v) (e x) = e (Equiv.swap u v x) := by
  simp only [Equiv.swap_apply_def, e.injective.eq_iff]
  split_ifs <;> rfl

/-- A bijection that carries circles to circles carries `x` before `y` to the image of `x`
before the image of `y`, read in the opposite direction. -/
theorem Follows.of_map {D D' : GaussDiagramB n} (φ : Fin D.arrows × Bool ≃ Fin D'.arrows × Bool)
    (h : ∀ i, D'.circle i = (D.circle i).map φ) {u : ℤˣ} {x y : Fin D.arrows × Bool}
    (hf : D.Follows u x y) : D'.Follows (-u) (φ y) (φ x) := by
  rcases hf with ⟨hu, hxy⟩ | ⟨hu, hyx⟩
  · right
    exact ⟨by rw [hu], by rw [next_map_apply φ h, hxy]⟩
  · left
    exact ⟨by rw [hu, neg_neg], by rw [next_map_apply φ h, hyx]⟩

/-- The exchange of a triangle move, carried along a renumbering of the arrows. -/
theorem triangleSwap_map_apply {m m' : ℕ} (σ : Fin m ≃ Fin m') (a b c : Fin m)
    (e : Fin m × Bool) :
    triangleSwap (σ a) (σ b) (σ c) (Prod.map σ id e) = Prod.map σ id (triangleSwap a b c e) := by
  have h : ∀ u v x : Fin m × Bool, Equiv.swap (Prod.map σ id u) (Prod.map σ id v)
      (Prod.map σ id x) = Prod.map σ id (Equiv.swap u v x) :=
    fun u v x => swap_map_apply (Equiv.prodCongr σ (Equiv.refl Bool)) u v x
  show Equiv.swap (Prod.map σ id (tail a)) (Prod.map σ id (tail b))
    (Equiv.swap (Prod.map σ id (head a)) (Prod.map σ id (tail c))
      (Equiv.swap (Prod.map σ id (head b)) (Prod.map σ id (head c)) (Prod.map σ id e))) = _
  rw [h, h, h]
  rfl

/-- The third move can be undone by a third move: exchanging the ends again, with all three
orders reversed. -/
theorem VirtualEquiv.IsOmega3Move.symm {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') : VirtualEquiv.IsOmega3Move D' D := by
  obtain ⟨a, b, c, o, σ, hab, hac, hbc, hT, hM, hB, hc, hs⟩ := h
  obtain ⟨φ, hφe⟩ : ∃ φ : Fin D.arrows × Bool ≃ Fin D'.arrows × Bool,
      ∀ e, φ e = Prod.map σ id (triangleSwap a b c e) :=
    ⟨(triangleSwap a b c).trans (Equiv.prodCongr σ (Equiv.refl Bool)), fun _ => rfl⟩
  have hφ : ∀ i, D'.circle i = (D.circle i).map φ := fun i => by
    rw [hc i]
    congr 1
    funext e
    exact (hφe e).symm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := triangleSwap_apply hab hac hbc
  have e1 : φ (tail a) = tail (σ b) := by rw [hφe, h1]; rfl
  have e2 : φ (tail b) = tail (σ a) := by rw [hφe, h2]; rfl
  have e3 : φ (head a) = tail (σ c) := by rw [hφe, h3]; rfl
  have e4 : φ (tail c) = head (σ a) := by rw [hφe, h4]; rfl
  have e5 : φ (head b) = head (σ c) := by rw [hφe, h5]; rfl
  have e6 : φ (head c) = head (σ b) := by rw [hφe, h6]; rfl
  refine ⟨σ a, σ b, σ c, -o, σ.symm, σ.injective.ne hab, σ.injective.ne hac,
    σ.injective.ne hbc, ?_, ?_, ?_, ?_, ?_⟩
  · have := hT.of_map φ hφ
    rw [e1, e2] at this
    rw [hs, hs, neg_mul, neg_mul]
    exact this
  · have := hM.of_map φ hφ
    rw [e3, e4] at this
    rw [hs, hs, neg_mul, neg_mul]
    exact this
  · have := hB.of_map φ hφ
    rw [e5, e6] at this
    exact this
  · intro i
    rw [hφ i, cycle_map_map]
    have hid : ((Prod.map σ.symm id ∘ triangleSwap (σ a) (σ b) (σ c)) ∘ φ :
        Fin D.arrows × Bool → Fin D.arrows × Bool) = id := by
      funext e
      show Prod.map σ.symm id (triangleSwap (σ a) (σ b) (σ c) (φ e)) = e
      rw [hφe, triangleSwap_map_apply]
      rw [← Equiv.Perm.mul_apply, triangleSwap_mul_self hab hac hbc, Equiv.Perm.one_apply]
      exact Prod.ext (σ.symm_apply_apply _) rfl
    rw [hid, cycle_map_id]
  · intro x
    rw [← hs, Equiv.apply_symm_apply]

/-! ### The odd writhe of a virtual knot -/

/-- The odd writhe of a Gauss diagram on one circle: the sum of the signs of the odd arrows.  An
arrow is odd if an odd number of arrow ends lie between its tail and its head, that is, if its
head is reached from its tail in an even number of steps along the circle. -/
def oddWrithe (D : GaussDiagramB 1) : ℤ :=
  ∑ a, if ∃ k : Fin D.arrows, (D.next ^ (2 * k.val)) (tail a) = head a then (D.sign a : ℤ) else 0

/-- A list that represents the circle of a Gauss diagram on one circle has no repetition. -/
theorem nodup_of_circle_eq (D : GaussDiagramB 1) {l : List (Fin D.arrows × Bool)}
    (hl : D.circle 0 = ↑l) : l.Nodup := by
  have h := D.nodup 0
  rw [hl] at h
  exact Cycle.nodup_coe_iff.1 h

/-- A list that represents the circle of a Gauss diagram on one circle contains every end. -/
theorem mem_list_of_circle_eq (D : GaussDiagramB 1) {l : List (Fin D.arrows × Bool)}
    (hl : D.circle 0 = ↑l) (e : Fin D.arrows × Bool) : e ∈ l := by
  have h := D.mem_of_knot e
  rw [hl] at h
  exact Cycle.mem_coe_iff.1 h

/-- A list that represents the circle of a Gauss diagram on one circle has two entries for each
arrow. -/
theorem length_of_circle_eq (D : GaussDiagramB 1) {l : List (Fin D.arrows × Bool)}
    (hl : D.circle 0 = ↑l) : l.length = 2 * D.arrows := by
  have h := D.length_of_knot
  rw [hl] at h
  exact h

/-- On one circle the step along the circle is the cyclic permutation of a list of its ends. -/
theorem next_eq_formPerm (D : GaussDiagramB 1) {l : List (Fin D.arrows × Bool)}
    (hl : D.circle 0 = ↑l) : D.next = l.formPerm := by
  have key : ∀ (s : Cycle (Fin D.arrows × Bool)) (hs : s.Nodup), s = ↑l →
      s.formPerm hs = l.formPerm := by
    rintro s hs rfl
    exact Cycle.formPerm_coe l _
  unfold next
  simp [List.ofFn_succ, key _ (D.nodup 0) hl]

/-- The place, in a list of the circle, of the end reached after `j` steps. -/
theorem idxOf_next_pow (D : GaussDiagramB 1) {l : List (Fin D.arrows × Bool)}
    (hl : D.circle 0 = ↑l) (j : ℕ) (x : Fin D.arrows × Bool) :
    l.idxOf ((D.next ^ j) x) = (l.idxOf x + j) % l.length := by
  have hx := List.idxOf_lt_length_of_mem (D.mem_list_of_circle_eq hl x)
  have h := List.formPerm_pow_apply_getElem l (D.nodup_of_circle_eq hl) j (l.idxOf x) hx
  rw [List.getElem_idxOf hx, ← next_eq_formPerm D hl] at h
  rw [h]
  exact (D.nodup_of_circle_eq hl).idxOf_getElem _ _

/-- One end is reached from another in an even number of steps exactly if their places in a list
of the circle have the same parity. -/
theorem exists_pow_next_iff (D : GaussDiagramB 1) {l : List (Fin D.arrows × Bool)}
    (hl : D.circle 0 = ↑l) (x y : Fin D.arrows × Bool) :
    (∃ k : Fin D.arrows, (D.next ^ (2 * k.val)) x = y) ↔ l.idxOf x % 2 = l.idxOf y % 2 := by
  have hmem := D.mem_list_of_circle_eq hl
  have hlen := D.length_of_circle_eq hl
  have hx := List.idxOf_lt_length_of_mem (hmem x)
  have hy := List.idxOf_lt_length_of_mem (hmem y)
  have hm : 0 < D.arrows := x.1.pos
  constructor
  · rintro ⟨k, rfl⟩
    rw [idxOf_next_pow D hl, hlen, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
    omega
  · intro h
    have hd : (l.idxOf y + 2 * D.arrows - l.idxOf x) % (2 * D.arrows) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
      omega
    have hlt : (l.idxOf y + 2 * D.arrows - l.idxOf x) % (2 * D.arrows) < 2 * D.arrows :=
      Nat.mod_lt _ (by omega)
    refine ⟨⟨(l.idxOf y + 2 * D.arrows - l.idxOf x) % (2 * D.arrows) / 2, by omega⟩, ?_⟩
    rw [← List.idxOf_inj (hmem _), idxOf_next_pow D hl]
    show (l.idxOf x + 2 * ((l.idxOf y + 2 * D.arrows - l.idxOf x) % (2 * D.arrows) / 2)) %
      l.length = l.idxOf y
    rw [show 2 * ((l.idxOf y + 2 * D.arrows - l.idxOf x) % (2 * D.arrows) / 2) =
      (l.idxOf y + 2 * D.arrows - l.idxOf x) % (2 * D.arrows) by omega, hlen, Nat.add_mod_mod,
      show l.idxOf x + (l.idxOf y + 2 * D.arrows - l.idxOf x) = l.idxOf y + 2 * D.arrows by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The odd writhe, computed in a list of the circle: an arrow is odd exactly if its two ends
stand at places of the same parity. -/
theorem oddWrithe_eq_sum (D : GaussDiagramB 1) {l : List (Fin D.arrows × Bool)}
    (hl : D.circle 0 = ↑l) :
    D.oddWrithe =
      ∑ a, if l.idxOf (tail a) % 2 = l.idxOf (head a) % 2 then (D.sign a : ℤ) else 0 :=
  Finset.sum_congr rfl fun _ _ => if_congr (D.exists_pow_next_iff hl _ _) rfl rfl

/-- Both arrows of the virtual trefoil are odd. -/
theorem oddWrithe_crossedDiagram : ∀ s, (crossedDiagram s).oddWrithe = 2 * s := by decide

/-- The diagram without arrows has odd writhe `0`. -/
theorem oddWrithe_unknotDiagram : unknotDiagram.oddWrithe = 0 := by decide

/-- Every arrow of the trefoil diagram is even, as in every diagram of a knot in space. -/
theorem oddWrithe_trefoilDiagram : ∀ s, (trefoilDiagram s).oddWrithe = 0 := by decide

/-- The place of the image of an entry under an injective map. -/
theorem idxOf_map_of_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases h : y = x
    · subst h
      simp
    · have h' : ¬ f y = f x := fun h' => h (hf h')
      have e1 : (y == x) = false := by simpa using h
      have e2 : (f y == f x) = false := by simpa using h'
      rw [e1, e2]

/-- The circle of a Gauss diagram on one circle can be read from any of its ends. -/
theorem exists_circle_eq_cons (D : GaussDiagramB 1) (u : Fin D.arrows × Bool) :
    ∃ t : List (Fin D.arrows × Bool), D.circle 0 = ↑(u :: t) := by
  have h := D.mem_of_knot u
  revert h
  refine Quotient.inductionOn' (D.circle 0) fun l h => ?_
  have hu : u ∈ l := h
  have hi := List.idxOf_lt_length_of_mem hu
  refine ⟨l.drop (l.idxOf u + 1) ++ l.take (l.idxOf u), ?_⟩
  have e : l.rotate (l.idxOf u) = u :: (l.drop (l.idxOf u + 1) ++ l.take (l.idxOf u)) := by
    rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi,
      List.getElem_idxOf hi, List.cons_append]
  rw [← e]
  exact Cycle.coe_eq_coe.2 ⟨_, rfl⟩

/-- If `v` comes right after `u`, the circle can be read as `u`, `v`, and the rest. -/
theorem exists_circle_eq_cons_cons (D : GaussDiagramB 1) {u v : Fin D.arrows × Bool}
    (h : D.next u = v) : ∃ rest : List (Fin D.arrows × Bool), D.circle 0 = ↑(u :: v :: rest) := by
  obtain ⟨t, ht⟩ := D.exists_circle_eq_cons u
  have hlen := D.length_of_circle_eq ht
  have hnd := D.nodup_of_circle_eq ht
  cases t with
  | nil => simp at hlen; omega
  | cons w rest =>
    rw [D.next_eq_formPerm ht, List.formPerm_apply_head _ _ _ hnd] at h
    exact ⟨rest, h ▸ ht⟩

/-- If the circle of `D`, renamed by an injective map, is the cyclic word of `r`, then the circle
of `D` is the cyclic word of a list whose renaming is `r`. -/
theorem exists_circle_eq_of_map_eq {m : ℕ} (D : GaussDiagramB 1)
    (φ : Fin D.arrows × Bool → Fin m × Bool) (r : List (Fin m × Bool))
    (h : (D.circle 0).map φ = ↑r) :
    ∃ l : List (Fin D.arrows × Bool), D.circle 0 = ↑l ∧ l.map φ = r := by
  revert h
  refine Quotient.inductionOn' (D.circle 0) fun l₀ h => ?_
  have h' : ((List.map φ l₀ : List (Fin m × Bool)) : Cycle (Fin m × Bool)) = ↑r := h
  obtain ⟨k, hk⟩ := Cycle.coe_eq_coe.1 h'
  refine ⟨l₀.rotate k, Cycle.coe_eq_coe.2 ⟨k, rfl⟩, ?_⟩
  rw [List.map_rotate, hk]

/-- Every circle is the cyclic word of a list. -/
theorem exists_circle_eq (D : GaussDiagramB n) (i : Fin n) :
    ∃ l : List (Fin D.arrows × Bool), D.circle i = ↑l :=
  Quotient.inductionOn' (D.circle i) fun l => ⟨l, rfl⟩

/-- Neighbours stand at places of different parity. -/
theorem idxOf_mod_two_of_adjacent (D : GaussDiagramB 1) {l : List (Fin D.arrows × Bool)}
    (hl : D.circle 0 = ↑l) {x y : Fin D.arrows × Bool} (h : D.Adjacent x y) :
    l.idxOf y % 2 = (l.idxOf x + 1) % 2 := by
  have hlen := D.length_of_circle_eq hl
  have key : ∀ u : Fin D.arrows × Bool, l.idxOf (D.next u) % 2 = (l.idxOf u + 1) % 2 := by
    intro u
    have := D.idxOf_next_pow hl 1 u
    rw [pow_one] at this
    rw [this, hlen, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
  rcases h with h | h
  · rw [← h, key]
  · have := key y
    rw [h] at this
    omega

/-- Renumbering the arrows keeps the odd writhe. -/
theorem Iso.oddWrithe_eq {D D' : GaussDiagramB 1} (h : D.Iso D') :
    D'.oddWrithe = D.oddWrithe := by
  obtain ⟨ρ, σ, hc, hs⟩ := h
  obtain ⟨l, hl⟩ := D.exists_circle_eq 0
  have hρ : ρ 0 = 0 := Subsingleton.elim _ _
  have hinj : Function.Injective (Prod.map σ id : Fin D.arrows × Bool → Fin D'.arrows × Bool) :=
    Function.Injective.prodMap σ.injective Function.injective_id
  have hl' : D'.circle 0 = ↑(l.map (Prod.map σ id)) := by
    rw [← hρ, ← hc 0, hl]
    rfl
  rw [D.oddWrithe_eq_sum hl, D'.oddWrithe_eq_sum hl', ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hs a, show tail (σ a) = Prod.map σ id (tail a) from rfl,
    show head (σ a) = Prod.map σ id (head a) from rfl, idxOf_map_of_injective hinj,
    idxOf_map_of_injective hinj]

/-- The exchange of a triangle move fixes the ends of all other arrows. -/
theorem triangleSwap_apply_of_ne {m : ℕ} {a b c : Fin m} {e : Fin m × Bool} (ha : e.1 ≠ a)
    (hb : e.1 ≠ b) (hc : e.1 ≠ c) : triangleSwap a b c e = e := by
  have h : ∀ (x : Fin m) (r : Bool), x ≠ e.1 → e ≠ (x, r) := fun x r hx he => hx (by rw [he])
  simp only [triangleSwap, Equiv.Perm.mul_apply, tail, head]
  rw [Equiv.swap_apply_of_ne_of_ne (h b _ hb.symm) (h c _ hc.symm),
    Equiv.swap_apply_of_ne_of_ne (h a _ ha.symm) (h c _ hc.symm),
    Equiv.swap_apply_of_ne_of_ne (h a _ ha.symm) (h b _ hb.symm)]

/-- The third move keeps the odd writhe: it moves both ends of each of its three arrows by one
place and no other end. -/
theorem VirtualEquiv.IsOmega3Move.oddWrithe_eq {D D' : GaussDiagramB 1}
    (h : VirtualEquiv.IsOmega3Move D D') : D'.oddWrithe = D.oddWrithe := by
  obtain ⟨a, b, c, o, σ, hab, hac, hbc, hT, hM, hB, hc, hs⟩ := h
  obtain ⟨l, hl⟩ := D.exists_circle_eq 0
  have hφ : Function.Injective (Prod.map σ id ∘ triangleSwap a b c :
      Fin D.arrows × Bool → Fin D'.arrows × Bool) :=
    (Function.Injective.prodMap σ.injective Function.injective_id).comp
      (triangleSwap a b c).injective
  have hl' : D'.circle 0 = ↑(l.map (Prod.map σ id ∘ triangleSwap a b c)) := by
    rw [hc 0, hl]
    rfl
  have hinv : ∀ e, Prod.map σ id e =
      (Prod.map σ id ∘ triangleSwap a b c) (triangleSwap a b c e) := by
    intro e
    show _ = Prod.map σ id (triangleSwap a b c (triangleSwap a b c e))
    rw [← Equiv.Perm.mul_apply, triangleSwap_mul_self hab hac hbc, Equiv.Perm.one_apply]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := triangleSwap_apply hab hac hbc
  have pT := D.idxOf_mod_two_of_adjacent hl hT.adjacent
  have pM := D.idxOf_mod_two_of_adjacent hl hM.adjacent
  have pB := D.idxOf_mod_two_of_adjacent hl hB.adjacent
  rw [D.oddWrithe_eq_sum hl, D'.oddWrithe_eq_sum hl', ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hs x, show tail (σ x) = Prod.map σ id (tail x) from rfl,
    show head (σ x) = Prod.map σ id (head x) from rfl, hinv, hinv, idxOf_map_of_injective hφ,
    idxOf_map_of_injective hφ]
  refine if_congr ?_ rfl rfl
  by_cases hxa : x = a
  · subst hxa
    rw [h1, h3]
    omega
  by_cases hxb : x = b
  · subst hxb
    rw [h2, h5]
    omega
  by_cases hxc : x = c
  · subst hxc
    rw [h4, h6]
    omega
  rw [triangleSwap_apply_of_ne (e := tail x) hxa hxb hxc,
    triangleSwap_apply_of_ne (e := head x) hxa hxb hxc]

/-- An end of the arrow `a` is its tail or its head. -/
theorem eq_tail_or_eq_head_of_fst_eq {m : ℕ} {e : Fin m × Bool} {a : Fin m} (h : e.1 = a) :
    e = tail a ∨ e = head a := by
  rw [← h]
  exact eq_tail_or_eq_head e

/-- The first move keeps the odd writhe: the two ends of the new arrow are neighbours, so it is
even, and the places of all other ends move by two. -/
theorem VirtualEquiv.IsOmega1Move.oddWrithe_eq {D D' : GaussDiagramB 1}
    (h : VirtualEquiv.IsOmega1Move D D') : D'.oddWrithe = D.oddWrithe := by
  obtain ⟨a, ι, hι, hadj, hinj, hc, hs⟩ := h
  obtain ⟨u, v, huv, hu⟩ : ∃ u v, D'.next u = v ∧
      ((u = tail a ∧ v = head a) ∨ (u = head a ∧ v = tail a)) := by
    rcases hadj with h | h
    · exact ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨rest, hl'⟩ := D'.exists_circle_eq_cons_cons huv
  have hnd := D'.nodup_of_circle_eq hl'
  have hu1 : u.1 = a := by rcases hu with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  have hv1 : v.1 = a := by rcases hu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl
  have huv' : u ≠ v := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [tail, head]
  have hrest : ∀ e ∈ rest, e.1 ≠ a := by
    intro e he hea
    have heuv : e = u ∨ e = v := by
      rcases eq_tail_or_eq_head_of_fst_eq hea with h | h <;>
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h, h1, h2]
    rw [List.nodup_cons, List.nodup_cons] at hnd
    rcases heuv with h | h
    · exact hnd.1 (h ▸ List.mem_cons_of_mem _ he)
    · exact hnd.2.1 (h ▸ he)
  have hp : ∀ e : Fin D'.arrows × Bool, decide (∃ b, ι b = e.1) = true ↔ e.1 ≠ a := fun e => by
    rw [decide_eq_true_iff, hι]
  have hfilter : (u :: v :: rest).filter (fun e => decide (∃ b, ι b = e.1)) = rest := by
    rw [List.filter_cons_of_neg (by rw [hp]; exact not_not.2 hu1),
      List.filter_cons_of_neg (by rw [hp]; exact not_not.2 hv1), List.filter_eq_self]
    exact fun e he => (hp e).2 (hrest e he)
  have hmap : (D.circle 0).map (Prod.map ι id) = ↑rest := by
    rw [hc 0, hl']
    show ((List.filter _ (u :: v :: rest) : List (Fin D'.arrows × Bool)) :
      Cycle (Fin D'.arrows × Bool)) = _
    rw [hfilter]
  obtain ⟨l, hl, hlmap⟩ := D.exists_circle_eq_of_map_eq _ rest hmap
  have hφ : Function.Injective (Prod.map ι id : Fin D.arrows × Bool → Fin D'.arrows × Bool) :=
    hinj.prodMap Function.injective_id
  have hidx : ∀ e : Fin D.arrows × Bool,
      (u :: v :: rest).idxOf (Prod.map ι id e) = l.idxOf e + 2 := by
    intro e
    have h1 : (Prod.map ι id e).1 ≠ a := (hι _).1 ⟨e.1, rfl⟩
    rw [List.idxOf_cons_ne _ (fun h => h1 (by rw [← h]; exact hu1)),
      List.idxOf_cons_ne _ (fun h => h1 (by rw [← h]; exact hv1)), ← hlmap,
      idxOf_map_of_injective hφ]
  have hua : (u :: v :: rest).idxOf u = 0 := List.idxOf_cons_self
  have hva : (u :: v :: rest).idxOf v = 1 := by
    rw [List.idxOf_cons_ne _ huv', List.idxOf_cons_self]
  have himage : Finset.univ.image ι = Finset.univ.erase a := by
    ext x
    simp [hι x]
  have ha0 : (if (u :: v :: rest).idxOf (tail a) % 2 = (u :: v :: rest).idxOf (head a) % 2
      then (D'.sign a : ℤ) else 0) = 0 := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2, hua, hva] <;> simp
  rw [D'.oddWrithe_eq_sum hl', D.oddWrithe_eq_sum hl,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← himage,
    Finset.sum_image fun x _ y _ hxy => hinj hxy, ha0, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show tail (ι b) = Prod.map ι id (tail b) from rfl,
    show head (ι b) = Prod.map ι id (head b) from rfl, hidx, hidx, ← hs b]
  refine if_congr ?_ rfl rfl
  omega

/-- A list in which `y` stands right after `x` is cut into the part before them, the two of
them, and the part after them. -/
theorem eq_take_append_cons_cons_drop {α : Type*} [BEq α] [LawfulBEq α] (R : List α) {x y : α}
    (hx : x ∈ R) (hy : y ∈ R) (h : R.idxOf y = R.idxOf x + 1) :
    R = R.take (R.idxOf x) ++ x :: y :: R.drop (R.idxOf x + 2) := by
  have hi := List.idxOf_lt_length_of_mem hx
  have hi' := List.idxOf_lt_length_of_mem hy
  have e1 : R[R.idxOf x] = x := List.getElem_idxOf hi
  have e2 : R[R.idxOf x + 1]'(by omega) = y := by
    have := List.getElem_idxOf hi'
    simpa only [h] using this
  conv_lhs => rw [← List.take_append_drop (R.idxOf x) R]
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons (by omega), e1, e2]

/-- The second move keeps the odd writhe: the two new arrows are both odd or both even, since
their tails are neighbours and their heads are neighbours, and they have opposite signs; the
places of all other ends move by two or by four. -/
theorem VirtualEquiv.IsOmega2Move.oddWrithe_eq {D D' : GaussDiagramB 1}
    (h : VirtualEquiv.IsOmega2Move D D') : D'.oddWrithe = D.oddWrithe := by
  obtain ⟨a, b, ι, hab, hι, hsign, hT, hH, hinj, hc, hs⟩ := h
  obtain ⟨u, v, huv, hu⟩ : ∃ u v, D'.next u = v ∧
      ((u = tail a ∧ v = tail b) ∨ (u = tail b ∧ v = tail a)) := by
    rcases hT with h | h
    · exact ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨x, y, hxy, hx⟩ : ∃ x y, D'.next x = y ∧
      ((x = head a ∧ y = head b) ∨ (x = head b ∧ y = head a)) := by
    rcases hH with h | h
    · exact ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h, Or.inr ⟨rfl, rfl⟩⟩
  have hta : tail a = u ∨ tail a = v := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  have htb : tail b = u ∨ tail b = v := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr h2.symm
    · exact Or.inl h1.symm
  have hha : head a = x ∨ head a = y := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  have hhb : head b = x ∨ head b = y := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr h2.symm
    · exact Or.inl h1.symm
  obtain ⟨rest, hl'⟩ := D'.exists_circle_eq_cons_cons huv
  have hmem := D'.mem_list_of_circle_eq hl'
  have hu2 : u.2 = false := by rcases hu with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  have hv2 : v.2 = false := by rcases hu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl
  have hx2 : x.2 = true := by rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  have hy2 : y.2 = true := by rcases hx with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl
  have hne : ∀ {e e' : Fin D'.arrows × Bool}, e.2 = false → e'.2 = true → e ≠ e' :=
    fun h1 h2 h => by rw [h, h2] at h1; exact Bool.noConfusion h1
  have hxrest : x ∈ rest := by
    rcases List.mem_cons.1 (hmem x) with h | h
    · exact absurd h.symm (hne hu2 hx2)
    rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm (hne hv2 hx2)
    · exact h
  have hyrest : y ∈ rest := by
    rcases List.mem_cons.1 (hmem y) with h | h
    · exact absurd h.symm (hne hu2 hy2)
    rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm (hne hv2 hy2)
    · exact h
  have hyx : rest.idxOf y = rest.idxOf x + 1 := by
    have hi := List.idxOf_lt_length_of_mem hxrest
    have hi' := List.idxOf_lt_length_of_mem hyrest
    have h1 := D'.idxOf_next_pow hl' 1 x
    rw [pow_one, hxy, List.idxOf_cons_ne _ (hne hu2 hy2), List.idxOf_cons_ne _ (hne hv2 hy2),
      List.idxOf_cons_ne _ (hne hu2 hx2), List.idxOf_cons_ne _ (hne hv2 hx2), List.length_cons,
      List.length_cons] at h1
    rcases Nat.lt_or_ge (rest.idxOf x + 1 + 1 + 1) (rest.length + 1 + 1) with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1
      omega
    · rw [show rest.idxOf x + 1 + 1 + 1 = rest.length + 1 + 1 by omega, Nat.mod_self] at h1
      omega
  obtain ⟨r₁, r₂, hdec⟩ : ∃ r₁ r₂, rest = r₁ ++ x :: y :: r₂ :=
    ⟨_, _, eq_take_append_cons_cons_drop rest hxrest hyrest hyx⟩
  subst hdec
  have hnd := D'.nodup_of_circle_eq hl'
  have hndrest : (r₁ ++ x :: y :: r₂).Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
  have hur : u ∉ r₁ ++ x :: y :: r₂ := fun h =>
    (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ h)
  have hvr : v ∉ r₁ ++ x :: y :: r₂ := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
  have hxr₁ : x ∉ r₁ := fun h => List.disjoint_of_nodup_append hndrest h List.mem_cons_self
  have hyr₁ : y ∉ r₁ := fun h =>
    List.disjoint_of_nodup_append hndrest h (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnd2 : (x :: y :: r₂).Nodup := (List.nodup_append.1 hndrest).2.1
  have hxr₂ : x ∉ r₂ := fun h => (List.nodup_cons.1 hnd2).1 (List.mem_cons_of_mem _ h)
  have hyr₂ : y ∉ r₂ := (List.nodup_cons.1 (List.nodup_cons.1 hnd2).2).1
  have hkeep : ∀ e, e ≠ u → e ≠ v → e ≠ x → e ≠ y → e.1 ≠ a ∧ e.1 ≠ b := by
    intro e heu hev hex hey
    constructor
    · intro hea
      rcases eq_tail_or_eq_head_of_fst_eq hea with h | h
      · rcases hta with h' | h'
        · exact heu (h.trans h')
        · exact hev (h.trans h')
      · rcases hha with h' | h'
        · exact hex (h.trans h')
        · exact hey (h.trans h')
    · intro heb
      rcases eq_tail_or_eq_head_of_fst_eq heb with h | h
      · rcases htb with h' | h'
        · exact heu (h.trans h')
        · exact hev (h.trans h')
      · rcases hhb with h' | h'
        · exact hex (h.trans h')
        · exact hey (h.trans h')
  have hp : ∀ e : Fin D'.arrows × Bool,
      decide (∃ c, ι c = e.1) = true ↔ e.1 ≠ a ∧ e.1 ≠ b := fun e => by
    rw [decide_eq_true_iff, hι]
  have hab1 : ∀ {e : Fin D'.arrows × Bool}, e = u ∨ e = v ∨ e = x ∨ e = y →
      ¬ decide (∃ c, ι c = e.1) = true := by
    intro e he
    rw [hp]
    have key : e.1 = a ∨ e.1 = b := by
      rcases he with h | h | h | h
      · rcases hu with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h, h1] <;> simp [tail]
      · rcases hu with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h, h1] <;> simp [tail]
      · rcases hx with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h, h1] <;> simp [head]
      · rcases hx with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h, h1] <;> simp [head]
    rcases key with h | h
    · exact fun h' => h'.1 h
    · exact fun h' => h'.2 h
  have hp₁ : ∀ e ∈ r₁, decide (∃ c, ι c = e.1) = true := by
    intro e he
    refine (hp e).2 (hkeep e ?_ ?_ ?_ ?_)
    · exact fun h => hur (h ▸ List.mem_append_left _ he)
    · exact fun h => hvr (h ▸ List.mem_append_left _ he)
    · exact fun h => hxr₁ (h ▸ he)
    · exact fun h => hyr₁ (h ▸ he)
  have hp₂ : ∀ e ∈ r₂, decide (∃ c, ι c = e.1) = true := by
    intro e he
    have he' : e ∈ r₁ ++ x :: y :: r₂ :=
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    refine (hp e).2 (hkeep e ?_ ?_ ?_ ?_)
    · exact fun h => hur (h ▸ he')
    · exact fun h => hvr (h ▸ he')
    · exact fun h => hxr₂ (h ▸ he)
    · exact fun h => hyr₂ (h ▸ he)
  have hfilter : (u :: v :: (r₁ ++ x :: y :: r₂)).filter (fun e => decide (∃ c, ι c = e.1)) =
      r₁ ++ r₂ := by
    rw [List.filter_cons_of_neg (by exact hab1 (Or.inl rfl)),
      List.filter_cons_of_neg (by exact hab1 (Or.inr (Or.inl rfl))), List.filter_append,
      List.filter_cons_of_neg (by exact hab1 (Or.inr (Or.inr (Or.inl rfl)))),
      List.filter_cons_of_neg (by exact hab1 (Or.inr (Or.inr (Or.inr rfl)))),
      List.filter_eq_self.2 hp₁, List.filter_eq_self.2 hp₂]
  have hmap : (D.circle 0).map (Prod.map ι id) = ↑(r₁ ++ r₂) := by
    rw [hc 0, hl']
    show ((List.filter _ (u :: v :: (r₁ ++ x :: y :: r₂)) : List (Fin D'.arrows × Bool)) :
      Cycle (Fin D'.arrows × Bool)) = _
    rw [hfilter]
  obtain ⟨l, hl, hlmap⟩ := D.exists_circle_eq_of_map_eq _ _ hmap
  have hφ : Function.Injective (Prod.map ι id : Fin D.arrows × Bool → Fin D'.arrows × Bool) :=
    hinj.prodMap Function.injective_id
  have hidx : ∀ e : Fin D.arrows × Bool,
      (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (Prod.map ι id e) % 2 = l.idxOf e % 2 := by
    intro e
    have h1 : decide (∃ c, ι c = (Prod.map ι id e).1) = true := (hp _).2 ((hι _).1 ⟨e.1, rfl⟩)
    have h2 : ∀ {w : Fin D'.arrows × Bool}, w = u ∨ w = v ∨ w = x ∨ w = y →
        w ≠ Prod.map ι id e := by
      intro w hw h
      rw [← h] at h1
      exact hab1 hw h1
    rw [List.idxOf_cons_ne _ (h2 (Or.inl rfl)), List.idxOf_cons_ne _ (h2 (Or.inr (Or.inl rfl))),
      ← idxOf_map_of_injective hφ l e, hlmap]
    by_cases hmem1 : Prod.map ι id e ∈ r₁
    · rw [List.idxOf_append_of_mem hmem1, List.idxOf_append_of_mem hmem1]
      omega
    · rw [List.idxOf_append_of_notMem hmem1, List.idxOf_append_of_notMem hmem1,
        List.idxOf_cons_ne _ (h2 (Or.inr (Or.inr (Or.inl rfl)))),
        List.idxOf_cons_ne _ (h2 (Or.inr (Or.inr (Or.inr rfl))))]
      omega
  have huL : (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf u = 0 := List.idxOf_cons_self
  have hvL : (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf v = 1 := by
    rw [List.idxOf_cons_ne _ (fun h : u = v =>
      (List.nodup_cons.1 hnd).1 (by rw [h]; exact List.mem_cons_self)), List.idxOf_cons_self]
  have hxL : (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf x = r₁.length + 2 := by
    rw [List.idxOf_cons_ne _ (hne hu2 hx2), List.idxOf_cons_ne _ (hne hv2 hx2),
      List.idxOf_append_of_notMem hxr₁, List.idxOf_cons_self]
  have hyL : (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf y = r₁.length + 3 := by
    rw [List.idxOf_cons_ne _ (hne hu2 hy2), List.idxOf_cons_ne _ (hne hv2 hy2),
      List.idxOf_append_of_notMem hyr₁, List.idxOf_cons_ne _ (fun h : x = y =>
        (List.nodup_cons.1 hnd2).1 (by rw [h]; exact List.mem_cons_self)), List.idxOf_cons_self]
  have hpar : ((u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (tail a) % 2 =
        (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (head a) % 2) ↔
      ((u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (tail b) % 2 =
        (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (head b) % 2) := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [← h1, ← h2, ← h3, ← h4, huL, hvL, hxL, hyL] <;> omega
  have himage : Finset.univ.image ι = (Finset.univ.erase a).erase b := by
    ext z
    simp [hι z, and_comm]
  have hab0 : (if (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (tail a) % 2 =
        (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (head a) % 2 then (D'.sign a : ℤ) else 0) +
      (if (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (tail b) % 2 =
        (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (head b) % 2 then (D'.sign b : ℤ) else 0) = 0 := by
    by_cases hpa : (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (tail a) % 2 =
        (u :: v :: (r₁ ++ x :: y :: r₂)).idxOf (head a) % 2
    · rw [if_pos hpa, if_pos (hpar.1 hpa), units_add_eq_zero hsign]
    · rw [if_neg hpa, if_neg fun h => hpa (hpar.2 h), add_zero]
  rw [D'.oddWrithe_eq_sum hl', D.oddWrithe_eq_sum hl,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (show b ∈ Finset.univ.erase a by simp [hab.symm]), ← himage,
    Finset.sum_image fun z _ w _ hzw => hinj hzw, ← add_assoc, hab0, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show tail (ι c) = Prod.map ι id (tail c) from rfl,
    show head (ι c) = Prod.map ι id (head c) from rfl, hidx, hidx, ← hs c]

/-- The odd writhe is an invariant of virtual knots. -/
theorem VirtualEquiv.oddWrithe_eq {D D' : GaussDiagramB 1} (h : D.VirtualEquiv D') :
    D.oddWrithe = D'.oddWrithe := by
  refine VirtualEquiv.eq_of_forall_step oddWrithe ?_ h
  rintro D D' (h | h | h | h)
  · exact h.oddWrithe_eq.symm
  · exact h.oddWrithe_eq.symm
  · exact h.oddWrithe_eq.symm
  · exact h.oddWrithe_eq.symm

/-- Every arrow of the figure-eight diagram is even. -/
theorem oddWrithe_figureEightDiagram : figureEightDiagram.oddWrithe = 0 := by decide

/-- The virtual trefoil, two crossed arrows of the same sign, is not the unknot: virtual knots
are not all trivial. -/
theorem not_virtualEquiv_crossed_unknot (s : ℤˣ) :
    ¬ VirtualEquiv (crossedDiagram s) unknotDiagram := by
  intro h
  have := h.oddWrithe_eq
  rw [oddWrithe_crossedDiagram, oddWrithe_unknotDiagram] at this
  have key : ∀ s : ℤˣ, 2 * (s : ℤ) ≠ 0 := by decide
  exact key s this

/-- The virtual trefoil is not a trefoil, and the two virtual trefoils differ. -/
theorem not_virtualEquiv_crossed_trefoil (s t : ℤˣ) :
    ¬ VirtualEquiv (crossedDiagram s) (trefoilDiagram t) ∧
      ¬ VirtualEquiv (crossedDiagram 1) (crossedDiagram (-1)) := by
  constructor
  · intro h
    have := h.oddWrithe_eq
    rw [oddWrithe_crossedDiagram, oddWrithe_trefoilDiagram] at this
    have key : ∀ s : ℤˣ, 2 * (s : ℤ) ≠ 0 := by decide
    exact key s this
  · intro h
    have := h.oddWrithe_eq
    rw [oddWrithe_crossedDiagram, oddWrithe_crossedDiagram] at this
    revert this
    decide

/-- Two arrows of sign `s` on one circle, one inside the other: the diagram that two crossed
arrows become when their neighbouring tails are exchanged. -/
abbrev nestedDiagram (s : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[tail (1 : Fin 2), tail 0, head 0, head 1]
  sign := fun _ => s
  nodup := by decide
  mem_iff := by decide

/-- Two nested arrows are removed by two first moves. -/
theorem virtualEquiv_nested_unknot (s : ℤˣ) : VirtualEquiv (nestedDiagram s) unknotDiagram := by
  have h₁ : ∀ s, VirtualEquiv.IsOmega1Move (kinkDiagram s) (nestedDiagram s) := by decide
  exact ((isOmega1Move_unknot_kink s).virtualEquiv.trans (h₁ s).virtualEquiv).symm

/-- Exchanging two neighbouring tails, the forbidden move of virtual knot theory, is not an
equivalence: it turns the virtual trefoil into a diagram of the unknot. -/
theorem not_virtualEquiv_crossed_nested (s : ℤˣ) :
    ¬ VirtualEquiv (crossedDiagram s) (nestedDiagram s) :=
  fun h => not_virtualEquiv_crossed_unknot s (h.trans (virtualEquiv_nested_unknot s))

/-! ### One version of the third move is enough -/

namespace VirtualEquiv

/-- The third Reidemeister move on Gauss diagrams in the versions `V`: a third move on arrows
`a` from the top to the middle strand, `b` from the top to the bottom strand and `c` from the
middle to the bottom strand whose signs satisfy `V`.  The eight versions of the move are the
eight choices of these three signs. -/
def IsOmega3MoveOn (V : ℤˣ → ℤˣ → ℤˣ → Prop) (D D' : GaussDiagramB n) : Prop :=
  ∃ (a b c : Fin D.arrows) (o : ℤˣ) (σ : Fin D.arrows ≃ Fin D'.arrows),
    V (D.sign a) (D.sign b) (D.sign c) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      D.Follows (o * D.sign a * D.sign c) (tail a) (tail b) ∧
      D.Follows (o * D.sign a * D.sign b) (head a) (tail c) ∧
      D.Follows o (head b) (head c) ∧
      (∀ i, D'.circle i = (D.circle i).map (Prod.map σ id ∘ triangleSwap a b c)) ∧
      ∀ x, D'.sign (σ x) = D.sign x

instance (V : ℤˣ → ℤˣ → ℤˣ → Prop) [∀ x y z, Decidable (V x y z)] (D D' : GaussDiagramB n) :
    Decidable (IsOmega3MoveOn V D D') := by
  unfold IsOmega3MoveOn; infer_instance

/-- One step between Gauss diagrams, the third move being taken in the versions `V` only. -/
def StepOn (V : ℤˣ → ℤˣ → ℤˣ → Prop) (D D' : GaussDiagramB n) : Prop :=
  D.Iso D' ∨ IsOmega1Move D D' ∨ IsOmega2Move D D' ∨ IsOmega3MoveOn V D D'

instance (V : ℤˣ → ℤˣ → ℤˣ → Prop) [∀ x y z, Decidable (V x y z)] (D D' : GaussDiagramB n) :
    Decidable (StepOn V D D') := by
  unfold StepOn; infer_instance

/-- The third move is the third move in all its versions. -/
theorem isOmega3Move_iff_isOmega3MoveOn {D D' : GaussDiagramB n} :
    IsOmega3Move D D' ↔ IsOmega3MoveOn (fun _ _ _ => True) D D' := by
  constructor
  · rintro ⟨a, b, c, o, σ, h⟩
    exact ⟨a, b, c, o, σ, trivial, h⟩
  · rintro ⟨a, b, c, o, σ, -, h⟩
    exact ⟨a, b, c, o, σ, h⟩

/-- A third move in the versions `V` is a third move in every larger set of versions. -/
theorem IsOmega3MoveOn.mono {V W : ℤˣ → ℤˣ → ℤˣ → Prop} (hVW : ∀ x y z, V x y z → W x y z)
    {D D' : GaussDiagramB n} (h : IsOmega3MoveOn V D D') : IsOmega3MoveOn W D D' := by
  obtain ⟨a, b, c, o, σ, hV, h⟩ := h
  exact ⟨a, b, c, o, σ, hVW _ _ _ hV, h⟩

/-- A third move in given versions is a third move. -/
theorem IsOmega3MoveOn.isOmega3Move {V : ℤˣ → ℤˣ → ℤˣ → Prop} {D D' : GaussDiagramB n}
    (h : IsOmega3MoveOn V D D') : IsOmega3Move D D' :=
  isOmega3Move_iff_isOmega3MoveOn.2 (h.mono fun _ _ _ _ => trivial)

/-- A third move in the versions `V` is a third move of one version in `V`, that of the signs of
its three arrows. -/
theorem IsOmega3MoveOn.exists_eq {V : ℤˣ → ℤˣ → ℤˣ → Prop} {D D' : GaussDiagramB n}
    (h : IsOmega3MoveOn V D D') :
    ∃ sa sb sc, V sa sb sc ∧ IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = sc) D D' := by
  obtain ⟨a, b, c, o, σ, hV, h⟩ := h
  exact ⟨_, _, _, hV, a, b, c, o, σ, ⟨rfl, rfl, rfl⟩, h⟩

/-- A step with the third move in given versions is a step. -/
theorem StepOn.step {V : ℤˣ → ℤˣ → ℤˣ → Prop} {D D' : GaussDiagramB n} (h : StepOn V D D') :
    Step D D' := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h.isOmega3Move))

/-- A third move is a combination of second moves and a third move in which the sign of the
arrow between the middle and the bottom strand is the opposite one. -/
theorem IsOmega3MoveOn.eqvGen_stepOn_neg_c {sa sb sc : ℤˣ} {D D' : GaussDiagramB n}
    (h : IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = sc) D D') :
    Relation.EqvGen (StepOn fun x y z => x = sa ∧ y = sb ∧ z = -sc) D D' := by
  obtain ⟨a, b, c, o, σ, ⟨rfl, rfl, rfl⟩, hab, hac, hbc, hT, hM, hB, hcirc, hsign⟩ := h
  have hι : Function.Injective (Fin.castAdd 2 : Fin D.arrows → Fin (D.arrows + 2)) :=
    Fin.castAdd_injective _ _
  have hπ := (isTripleSwap_triangleSwap hab hac hbc).rotate
  have hπ₁ := (isTripleSwap_triangleSwap (a := Fin.castAdd 2 a) (b := Fin.castAdd 2 b)
    (c := Fin.natAdd D.arrows 0) (fun h => hab (hι h)) (castAdd_two_ne_natAdd _ _)
    (castAdd_two_ne_natAdd _ _)).rotate
  refine eqvGen_of_addPair (fun _ _ h => Or.inl h) (fun _ _ h => Or.inr (Or.inr (Or.inl h))) c
    (β₁ := true) (β₂ := true) (o * D.sign a * D.sign b) o hab (Ne.symm hac) (Ne.symm hbc) hπ₁ hπ
    hM hB (Or.inr (Or.inr (Or.inr ?_))) (iso_swapEnds _ σ hcirc hsign)
  have e1 : -o * D.addPairSign c (Fin.castAdd 2 a) * D.addPairSign c (Fin.natAdd D.arrows 0) =
      o * D.sign a * D.sign c := by
    rw [addPairSign_castAdd, addPairSign_zero]
    simp
  have e2 : -o * D.addPairSign c (Fin.castAdd 2 a) * D.addPairSign c (Fin.castAdd 2 b) =
      -(o * D.sign a * D.sign b) := by
    rw [addPairSign_castAdd, addPairSign_castAdd]
    simp
  refine ⟨Fin.castAdd 2 a, Fin.castAdd 2 b, Fin.natAdd D.arrows 0, -o, Equiv.refl _,
    ⟨D.addPairSign_castAdd c a, D.addPairSign_castAdd c b, D.addPairSign_zero c⟩,
    fun h => hab (hι h), castAdd_two_ne_natAdd _ _, castAdd_two_ne_natAdd _ _, ?_, ?_, ?_,
    fun i => D.addPairSwap_circle c true true _ o hab _ i, fun x => rfl⟩
  · show (D.addPair c true true (o * D.sign a * D.sign b) o hab).Follows
      (-o * D.addPairSign c (Fin.castAdd 2 a) * D.addPairSign c (Fin.natAdd D.arrows 0))
      (Fin.castAdd 2 a, false) (Fin.castAdd 2 b, false)
    rw [e1]
    exact D.addPair_follows_of_follows c _ o hab (u := (a, false)) (v := (b, false))
      (fun h => hab (congrArg Prod.fst h)) (by simp) (fun h => hab (congrArg Prod.fst h))
      (fun h => hab (congrArg Prod.fst h).symm) (by simp) hT
  · show (D.addPair c true true (o * D.sign a * D.sign b) o hab).Follows
      (-o * D.addPairSign c (Fin.castAdd 2 a) * D.addPairSign c (Fin.castAdd 2 b))
      (Fin.castAdd 2 a, true) (Fin.natAdd D.arrows 0, false)
    rw [e2]
    exact D.addPair_follows_left c true true _ o hab
  · exact D.addPair_follows_right c true true _ o hab

/-- A third move is a combination of second moves and a third move in which the sign of the
arrow between the top and the middle strand is the opposite one. -/
theorem IsOmega3MoveOn.eqvGen_stepOn_neg_a {sa sb sc : ℤˣ} {D D' : GaussDiagramB n}
    (h : IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = sc) D D') :
    Relation.EqvGen (StepOn fun x y z => x = -sa ∧ y = sb ∧ z = sc) D D' := by
  obtain ⟨a, b, c, o, σ, ⟨rfl, rfl, rfl⟩, hab, hac, hbc, hT, hM, hB, hcirc, hsign⟩ := h
  have hι : Function.Injective (Fin.castAdd 2 : Fin D.arrows → Fin (D.arrows + 2)) :=
    Fin.castAdd_injective _ _
  have hπ := (isTripleSwap_triangleSwap hab hac hbc).swap₁.swap₂
  have hπ₁ := (isTripleSwap_triangleSwap (a := Fin.natAdd D.arrows 0) (b := Fin.castAdd 2 b)
    (c := Fin.castAdd 2 c) (castAdd_two_ne_natAdd _ _).symm (castAdd_two_ne_natAdd _ _).symm
    (fun h => hbc (hι h))).swap₁.swap₂
  refine eqvGen_of_addPair (fun _ _ h => Or.inl h) (fun _ _ h => Or.inr (Or.inr (Or.inl h))) a
    (β₁ := false) (β₂ := false) (-(o * D.sign a * D.sign c)) (-(o * D.sign a * D.sign b)) hbc hab
    hac hπ₁ hπ hT.neg_symm hM.neg_symm (Or.inr (Or.inr (Or.inr ?_)))
    (iso_swapEnds _ σ hcirc hsign)
  have e1 : o * D.addPairSign a (Fin.natAdd D.arrows 0) * D.addPairSign a (Fin.castAdd 2 c) =
      -(-(-(o * D.sign a * D.sign c))) := by
    rw [addPairSign_castAdd, addPairSign_zero]
    simp
  have e2 : o * D.addPairSign a (Fin.natAdd D.arrows 0) * D.addPairSign a (Fin.castAdd 2 b) =
      -(-(-(o * D.sign a * D.sign b))) := by
    rw [addPairSign_castAdd, addPairSign_zero]
    simp
  refine ⟨Fin.natAdd D.arrows 0, Fin.castAdd 2 b, Fin.castAdd 2 c, o, Equiv.refl _,
    ⟨D.addPairSign_zero a, D.addPairSign_castAdd a b, D.addPairSign_castAdd a c⟩,
    (castAdd_two_ne_natAdd _ _).symm, (castAdd_two_ne_natAdd _ _).symm, fun h => hbc (hι h),
    ?_, ?_, ?_,
    fun i => D.addPairSwap_circle a false false _ _ hbc _ i, fun x => rfl⟩
  · show (D.addPair a false false (-(o * D.sign a * D.sign c)) (-(o * D.sign a * D.sign b))
        hbc).Follows
      (o * D.addPairSign a (Fin.natAdd D.arrows 0) * D.addPairSign a (Fin.castAdd 2 c))
      (Fin.natAdd D.arrows 0, false) (Fin.castAdd 2 b, false)
    rw [e1]
    exact (D.addPair_follows_left a false false _ _ hbc).neg_symm
  · show (D.addPair a false false (-(o * D.sign a * D.sign c)) (-(o * D.sign a * D.sign b))
        hbc).Follows
      (o * D.addPairSign a (Fin.natAdd D.arrows 0) * D.addPairSign a (Fin.castAdd 2 b))
      (Fin.natAdd D.arrows 0, true) (Fin.castAdd 2 c, false)
    rw [e2]
    exact (D.addPair_follows_right a false false _ _ hbc).neg_symm
  · exact D.addPair_follows_of_follows a _ _ hbc (u := (b, true)) (v := (c, true))
      (fun h => hbc (congrArg Prod.fst h)) (by simp) (fun h => hbc (congrArg Prod.fst h))
      (fun h => hbc (congrArg Prod.fst h).symm) (by simp) hB

/-- A third move is a combination of second moves and a third move in which the sign of the
arrow between the top and the bottom strand is the opposite one. -/
theorem IsOmega3MoveOn.eqvGen_stepOn_neg_b {sa sb sc : ℤˣ} {D D' : GaussDiagramB n}
    (h : IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = sc) D D') :
    Relation.EqvGen (StepOn fun x y z => x = sa ∧ y = -sb ∧ z = sc) D D' := by
  obtain ⟨a, b, c, o, σ, ⟨rfl, rfl, rfl⟩, hab, hac, hbc, hT, hM, hB, hcirc, hsign⟩ := h
  have hι : Function.Injective (Fin.castAdd 2 : Fin D.arrows → Fin (D.arrows + 2)) :=
    Fin.castAdd_injective _ _
  have hπ := (isTripleSwap_triangleSwap hab hac hbc).swap₂₃.swap₂
  have hπ₁ := (isTripleSwap_triangleSwap (a := Fin.castAdd 2 a) (b := Fin.natAdd D.arrows 0)
    (c := Fin.castAdd 2 c) (castAdd_two_ne_natAdd _ _) (fun h => hac (hι h))
    (castAdd_two_ne_natAdd _ _).symm).swap₂₃.swap₂
  refine eqvGen_of_addPair (fun _ _ h => Or.inl h) (fun _ _ h => Or.inr (Or.inr (Or.inl h))) b
    (β₁ := false) (β₂ := true) (o * D.sign a * D.sign c) (-o) hac (Ne.symm hab) hbc hπ₁ hπ hT
    hB.neg_symm (Or.inr (Or.inr (Or.inr ?_))) (iso_swapEnds _ σ hcirc hsign)
  have e1 : -o * D.addPairSign b (Fin.castAdd 2 a) * D.addPairSign b (Fin.castAdd 2 c) =
      -(o * D.sign a * D.sign c) := by
    rw [addPairSign_castAdd, addPairSign_castAdd]
    simp
  have e2 : -o * D.addPairSign b (Fin.castAdd 2 a) * D.addPairSign b (Fin.natAdd D.arrows 0) =
      o * D.sign a * D.sign b := by
    rw [addPairSign_castAdd, addPairSign_zero]
    simp
  refine ⟨Fin.castAdd 2 a, Fin.natAdd D.arrows 0, Fin.castAdd 2 c, -o, Equiv.refl _,
    ⟨D.addPairSign_castAdd b a, D.addPairSign_zero b, D.addPairSign_castAdd b c⟩,
    castAdd_two_ne_natAdd _ _, fun h => hac (hι h), (castAdd_two_ne_natAdd _ _).symm, ?_, ?_, ?_,
    fun i => D.addPairSwap_circle b false true _ _ hac _ i, fun x => rfl⟩
  · show (D.addPair b false true (o * D.sign a * D.sign c) (-o) hac).Follows
      (-o * D.addPairSign b (Fin.castAdd 2 a) * D.addPairSign b (Fin.castAdd 2 c))
      (Fin.castAdd 2 a, false) (Fin.natAdd D.arrows 0, false)
    rw [e1]
    exact D.addPair_follows_left b false true _ _ hac
  · show (D.addPair b false true (o * D.sign a * D.sign c) (-o) hac).Follows
      (-o * D.addPairSign b (Fin.castAdd 2 a) * D.addPairSign b (Fin.natAdd D.arrows 0))
      (Fin.castAdd 2 a, true) (Fin.castAdd 2 c, false)
    rw [e2]
    exact D.addPair_follows_of_follows b _ _ hac (u := (a, true)) (v := (c, false))
      (by simp) (by simp) (fun h => hac (congrArg Prod.fst h))
      (fun h => hac (congrArg Prod.fst h).symm) (by simp) hM
  · have h := (D.addPair_follows_right b false true (o * D.sign a * D.sign c) (-o) hac).neg_symm
    rw [neg_neg] at h
    exact h

/-- **One version of the third move is enough** (Östlund).  Renumberings, first moves, second
moves and the third moves of the versions in any nonempty set `V` generate virtual equivalence:
each of the eight versions of the third move is a combination of second moves and third moves of
any other version.  In particular the two versions that the source draws generate the same
equivalence as all eight. -/
theorem eqvGen_stepOn_iff {V : ℤˣ → ℤˣ → ℤˣ → Prop} (hV : ∃ sa sb sc, V sa sb sc)
    (D D' : GaussDiagramB n) : Relation.EqvGen (StepOn V) D D' ↔ D.VirtualEquiv D' := by
  constructor
  · intro h
    induction h with
    | rel X Y hXY => exact Relation.EqvGen.rel _ _ hXY.step
    | refl X => exact Relation.EqvGen.refl X
    | symm X Y _ ih' => exact Relation.EqvGen.symm _ _ ih'
    | trans X Y Z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · obtain ⟨ta, tb, tc, ht⟩ := hV
    -- if the third moves of one version lie in the generated equivalence, so do the chains of
    -- steps with that version
    have hmono : ∀ sa sb sc : ℤˣ,
        (∀ A B : GaussDiagramB n, IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = sc) A B →
          Relation.EqvGen (StepOn V) A B) →
        ∀ A B : GaussDiagramB n,
          Relation.EqvGen (StepOn fun x y z => x = sa ∧ y = sb ∧ z = sc) A B →
            Relation.EqvGen (StepOn V) A B := by
      intro sa sb sc ih A B h
      induction h with
      | rel X Y hXY =>
        rcases hXY with h | h | h | h
        · exact Relation.EqvGen.rel _ _ (Or.inl h)
        · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))
        · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl h)))
        · exact ih X Y h
      | refl X => exact Relation.EqvGen.refl X
      | symm X Y _ ih' => exact Relation.EqvGen.symm _ _ ih'
      | trans X Y Z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    have hneg : ∀ u v : ℤˣ, v = u ∨ v = -u := by decide
    have h0 : ∀ A B : GaussDiagramB n,
        IsOmega3MoveOn (fun x y z => x = ta ∧ y = tb ∧ z = tc) A B →
          Relation.EqvGen (StepOn V) A B := fun A B h =>
      Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr
        (h.mono (by rintro x y z ⟨rfl, rfl, rfl⟩; exact ht)))))
    -- from the version `(ta, tb, tc)` to any version, one sign at a time
    have hall : ∀ sa sb sc : ℤˣ, ∀ A B : GaussDiagramB n,
        IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = sc) A B →
          Relation.EqvGen (StepOn V) A B := by
      intro sa sb sc
      have h1 : ∀ A B : GaussDiagramB n,
          IsOmega3MoveOn (fun x y z => x = sa ∧ y = tb ∧ z = tc) A B →
            Relation.EqvGen (StepOn V) A B := by
        rcases hneg ta sa with rfl | rfl
        · exact h0
        · intro A B h
          have h' := h.eqvGen_stepOn_neg_a
          rw [neg_neg] at h'
          exact hmono ta tb tc h0 A B h'
      have h2 : ∀ A B : GaussDiagramB n,
          IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = tc) A B →
            Relation.EqvGen (StepOn V) A B := by
        rcases hneg tb sb with rfl | rfl
        · exact h1
        · intro A B h
          have h' := h.eqvGen_stepOn_neg_b
          rw [neg_neg] at h'
          exact hmono sa tb tc h1 A B h'
      rcases hneg tc sc with rfl | rfl
      · exact h2
      · intro A B h
        have h' := h.eqvGen_stepOn_neg_c
        rw [neg_neg] at h'
        exact hmono sa sb tc h2 A B h'
    intro h
    induction h with
    | rel X Y hXY =>
      rcases hXY with h | h | h | h
      · exact Relation.EqvGen.rel _ _ (Or.inl h)
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl h)))
      · obtain ⟨sa, sb, sc, -, h'⟩ := (isOmega3Move_iff_isOmega3MoveOn.1 h).exists_eq
        exact hall sa sb sc X Y h'
    | refl X => exact Relation.EqvGen.refl X
    | symm X Y _ ih' => exact Relation.EqvGen.symm _ _ ih'
    | trans X Y Z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end VirtualEquiv

/-- The third move is the union of its eight versions, one for each choice of the signs of the
arrow from the top to the middle strand, of the arrow from the top to the bottom strand and of
the arrow from the middle to the bottom strand. -/
theorem isOmega3Move_iff_exists_isOmega3MoveOn {D D' : GaussDiagramB n} :
    VirtualEquiv.IsOmega3Move D D' ↔
      ∃ sa sb sc, VirtualEquiv.IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = sc) D D' := by
  constructor
  · intro h
    obtain ⟨sa, sb, sc, -, h'⟩ := (VirtualEquiv.isOmega3Move_iff_isOmega3MoveOn.1 h).exists_eq
    exact ⟨sa, sb, sc, h'⟩
  · rintro ⟨sa, sb, sc, h⟩
    exact h.isOmega3Move

/-- A step is a step with the third move in all its versions. -/
theorem step_iff_stepOn {D D' : GaussDiagramB n} :
    VirtualEquiv.Step D D' ↔ VirtualEquiv.StepOn (fun _ _ _ => True) D D' := by
  unfold VirtualEquiv.Step VirtualEquiv.StepOn
  rw [VirtualEquiv.isOmega3Move_iff_isOmega3MoveOn]

/-- The versions are told apart.  The third move on the central triangle of the trefoil diagram
with one crossing changed is a move of one version only, that of the signs of its three arrows,
which is one of the two versions with a cyclically oriented triangle. -/
theorem isOmega3MoveOn_changedTrefoil_iff :
    ∀ s₀ s₁ s₂ sa sb sc, VirtualEquiv.IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = sc)
        (changedTrefoilDiagram ![s₀, s₁, s₂]) (threeKinksDiagram ![s₀, s₁, s₂]) ↔
      (s₀ = s₂ ∧ s₁ = -s₀) ∧ sa = s₀ ∧ sb = s₁ ∧ sc = s₂ := by
  decide

/-- The braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` between the closures of positive braids is a third
move of the version with three positive arrows, and of no other version. -/
theorem isOmega3MoveOn_braid_iff :
    ∀ sa sb sc, VirtualEquiv.IsOmega3MoveOn (fun x y z => x = sa ∧ y = sb ∧ z = sc)
        (braidDiagram 1 1 1 ![1, 1, 1, 1]) (braidDiagram' 1 1 1 ![1, 1, 1, 1]) ↔
      sa = 1 ∧ sb = 1 ∧ sc = 1 := by
  decide

/-- An instance: the third move on the central triangle of the trefoil diagram with one crossing
changed, a move with a cyclically oriented triangle, is not a step when the third move is taken
only in the version of the positive braid relation, but it is a chain of such steps. -/
theorem eqvGen_stepOn_changedTrefoil_threeKinks :
    ∀ s : ℤˣ,
      ¬ VirtualEquiv.StepOn (fun x y z => x = 1 ∧ y = 1 ∧ z = 1)
          (changedTrefoilDiagram ![s, -s, s]) (threeKinksDiagram ![s, -s, s]) ∧
        Relation.EqvGen (VirtualEquiv.StepOn fun x y z => x = 1 ∧ y = 1 ∧ z = 1)
          (changedTrefoilDiagram ![s, -s, s]) (threeKinksDiagram ![s, -s, s]) := by
  have hnot : ∀ s : ℤˣ, ¬ VirtualEquiv.StepOn (fun x y z => x = 1 ∧ y = 1 ∧ z = 1)
      (changedTrefoilDiagram ![s, -s, s]) (threeKinksDiagram ![s, -s, s]) := by
    decide
  have hmove : ∀ s : ℤˣ, VirtualEquiv.IsOmega3Move (changedTrefoilDiagram ![s, -s, s])
      (threeKinksDiagram ![s, -s, s]) := fun s =>
    (isOmega3Move_changedTrefoil_iff s (-s) s).2 ⟨rfl, rfl⟩
  exact fun s => ⟨hnot s,
    (VirtualEquiv.eqvGen_stepOn_iff ⟨1, 1, 1, rfl, rfl, rfl⟩ _ _).2 (hmove s).virtualEquiv⟩

/-! ### One version of the third move is enough: the moves on two closed braids -/

/-- The word of the closure of the braid `σ₂⁻¹ σ₂ σ₁ σ₂ σ₁⁻¹ σ₁` on three strands: the closure of
`σ₁ σ₂ σ₁⁻¹ σ₁` with its crossings numbered `0` to `3` as in `braidWord 1 1 (-1)`, and with the
crossings `4`, `5` of `σ₂⁻¹ σ₂` put in front. -/
abbrev braidSixWord : List (Fin 6 × Bool) :=
  [head 0, head 1, head 4, head 5, tail 1, head 2, head 3, tail 4, tail 5, tail 0, tail 2, tail 3]

/-- The word of the closure of the braid `σ₂⁻¹ σ₁ σ₂ σ₁ σ₁⁻¹ σ₁` on three strands, which comes
from `braidSixWord` by the braid relation `σ₂ σ₁ σ₂ = σ₁ σ₂ σ₁` on the crossings `5`, `0`, `1`. -/
abbrev braidSixWord' : List (Fin 6 × Bool) :=
  [head 1, head 0, head 4, tail 1, head 5, head 2, head 3, tail 4, tail 0, tail 5, tail 2, tail 3]

/-- The Gauss diagram of the closure of the braid `σ₂⁻¹ σ₂ σ₁ σ₂ σ₁⁻¹ σ₁`. -/
abbrev braidSixDiagram : GaussDiagramB 1 where
  arrows := 6
  circle := fun _ => ↑braidSixWord
  sign := ![1, 1, -1, 1, -1, 1]
  nodup := by decide
  mem_iff := by decide

/-- The Gauss diagram of the closure of the braid `σ₂⁻¹ σ₁ σ₂ σ₁ σ₁⁻¹ σ₁`. -/
abbrev braidSixDiagram' : GaussDiagramB 1 where
  arrows := 6
  circle := fun _ => ↑braidSixWord'
  sign := ![1, 1, -1, 1, -1, 1]
  nodup := by decide
  mem_iff := by decide

/-- The third move between the closures of `σ₁ σ₂ σ₁⁻¹ σ₁` and `σ₂⁻¹ σ₁ σ₂ σ₁` has a negative
arrow, the one from the top strand to the middle strand. -/
theorem isOmega3MoveOn_braid :
    VirtualEquiv.IsOmega3MoveOn (fun x y z => x = -1 ∧ y = 1 ∧ z = 1)
      (braidDiagram 1 1 (-1) ![1, 1, -1, 1]) (braidDiagram' 1 1 (-1) ![1, 1, -1, 1]) :=
  ⟨2, 0, 1, 1, Equiv.refl _, by decide⟩

/-- The closures of `σ₁ σ₂ σ₁⁻¹ σ₁` and `σ₂⁻¹ σ₁ σ₂ σ₁` are not one step apart when the third
move is allowed on three positive arrows only. -/
theorem not_stepOn_braid :
    ¬ VirtualEquiv.StepOn (fun x y z => x = 1 ∧ y = 1 ∧ z = 1)
      (braidDiagram 1 1 (-1) ![1, 1, -1, 1]) (braidDiagram' 1 1 (-1) ![1, 1, -1, 1]) := by
  rintro (h | h | h | h)
  · exact absurd h (by decide)
  · exact absurd h.arrows_eq (by decide)
  · exact absurd h.arrows_eq (by decide)
  · exact absurd h (by decide)

/-- Putting `σ₂⁻¹ σ₂` in front of the braid `σ₁ σ₂ σ₁⁻¹ σ₁` is a second move on the closures. -/
theorem isOmega2Move_braid_braidSix :
    VirtualEquiv.IsOmega2Move (braidDiagram 1 1 (-1) ![1, 1, -1, 1]) braidSixDiagram :=
  ⟨4, 5, Fin.castLE (by decide), by decide⟩

/-- The braid relation `σ₂ σ₁ σ₂ = σ₁ σ₂ σ₁` inside `σ₂⁻¹ σ₂ σ₁ σ₂ σ₁⁻¹ σ₁` is a third move on
three positive arrows. -/
theorem isOmega3MoveOn_braidSix :
    VirtualEquiv.IsOmega3MoveOn (fun x y z => x = 1 ∧ y = 1 ∧ z = 1) braidSixDiagram
      braidSixDiagram' :=
  ⟨5, 0, 1, 1, Equiv.refl _, by decide⟩

/-- Putting `σ₁ σ₁⁻¹` before the last letter of the braid `σ₂⁻¹ σ₁ σ₂ σ₁` is a second move on the
closures. -/
theorem isOmega2Move_braid'_braidSix' :
    VirtualEquiv.IsOmega2Move (braidDiagram' 1 1 (-1) ![1, 1, -1, 1]) braidSixDiagram' :=
  ⟨5, 2, ![0, 1, 4, 3], by decide⟩

/-- One version of the third move gives another, on an example: the closures of `σ₁ σ₂ σ₁⁻¹ σ₁`
and of `σ₂⁻¹ σ₁ σ₂ σ₁`, which differ by a third move with a negative arrow, are joined by three
steps whose only third move is on three positive arrows, following
`σ₁ σ₂ σ₁⁻¹ = σ₂⁻¹ (σ₂ σ₁ σ₂) σ₁⁻¹ = σ₂⁻¹ (σ₁ σ₂ σ₁) σ₁⁻¹ = σ₂⁻¹ σ₁ σ₂`: a second move, the
third move, and a second move backwards. -/
theorem eqvGen_stepOn_braid :
    Relation.EqvGen (VirtualEquiv.StepOn fun x y z => x = 1 ∧ y = 1 ∧ z = 1)
      (braidDiagram 1 1 (-1) ![1, 1, -1, 1]) (braidDiagram' 1 1 (-1) ![1, 1, -1, 1]) :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl isOmega2Move_braid_braidSix))))
    (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr isOmega3MoveOn_braidSix))))
      (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl isOmega2Move_braid'_braidSix'))))))

end GaussDiagramB
