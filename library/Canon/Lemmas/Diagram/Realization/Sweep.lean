/-
Taking a code apart from the outside: the sweep of a code with face potentials.
-/
import Mathlib.Data.List.Cycle
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The sweep of a planar code

The arcs of a code with `n` crossings are a pairing `edge` of the darts `Fin n × ZMod 4`.  This
file takes such a code apart from the outside, when its integer flows have face potentials, as
they do when the code satisfies Euler's formula for the sphere.

A state `(A, L)` of the sweep is a horizontal line drawn across the picture: `A` is the set of
the crossings below the line and `L` lists, from left to right, the darts whose ends lie above
the line and whose arcs are cut by it.  The picture below the line becomes a picture on the
sphere when the line is contracted to one further crossing, around which the darts of `L` stand
counterclockwise, and `HasPotentials` says that the flows of this picture have face potentials.

* `Diagram.Realization.IsState`, `Diagram.Realization.HasPotentials`: states and their
  potentials.
* `Diagram.Realization.Sweepable`: the states that can be built up from the empty state by three
  moves: a cup (two new neighbours on the line, joined by an arc), a crossing set on three
  neighbours of the line, its fourth dart going up, and a crossing set on a line of four darts.
* `Diagram.Realization.exists_adjacent_arc`: a pairing of a line all of whose flows have
  potentials joins two neighbours.
* `Diagram.Realization.sweepable_of_hasPotentials`: every state with potentials is sweepable.
* `Diagram.Realization.sweepable_univ`: so is the whole code, with an empty line above it.
-/

namespace Diagram.Realization

variable {n : ℕ}

/-- A dart is active in the state `(A, L)` when its crossing belongs to `A` or the dart occurs in
the list `L`. -/
def Active (A : Finset (Fin n)) (L : List (Fin n × ZMod 4)) (d : Fin n × ZMod 4) : Prop :=
  d.1 ∈ A ∨ d ∈ L

/-- The pair `(A, L)` is a state of the sweep of the arcs `edge`: a line across the picture, with
the crossings of `A` below it, which cuts the arcs at the darts of `L`, listed from left to right.
These darts belong to crossings above the line, and the active darts, those of the crossings of
`A` and those of `L`, are joined among themselves. -/
structure IsState (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (A : Finset (Fin n))
    (L : List (Fin n × ZMod 4)) : Prop where
  /-- No dart occurs twice on the line. -/
  nodup : L.Nodup
  /-- The darts on the line are not darts of the crossings below it. -/
  notMem : ∀ d ∈ L, d.1 ∉ A
  /-- The arcs join active darts to active darts. -/
  active_edge : ∀ d, Active A L d → Active A L (edge d)

/-- The flows of the state `(A, L)` have face potentials.  A flow `z` changes sign along the arcs
and sums to zero around the crossings of `A`.  A potential `g` of `z` takes at each dart the value
of the face on one side of it: at the next dart counterclockwise around a crossing of `A`, and at
the next dart of the line, which closes up to a circle, it takes the value that it has at the
other end of the arc, and `z` is the difference of `g` along the arc. -/
def HasPotentials (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (A : Finset (Fin n))
    (L : List (Fin n × ZMod 4)) : Prop :=
  ∀ z : Fin n × ZMod 4 → ℤ, (∀ d, Active A L d → z (edge d) = -z d) →
    (∀ c ∈ A, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : Fin n × ZMod 4 → ℚ, (∀ d, d.1 ∈ A → g (d.1, d.2 + 1) = g (edge d)) ∧
        Cycle.Chain (fun d d' => g d' = g (edge d)) (L : Cycle (Fin n × ZMod 4)) ∧
        ∀ d, Active A L d → (z d : ℚ) = g d - g (edge d)

/-- The states that can be built up from the empty state.  Read from the larger state to the
smaller one, the three moves are: `root`, when the line is empty, moves a crossing to the line,
where its four darts stand in their order; `cross` moves a crossing joined to the line by the
dart `p` to the line, where its other three darts take the place of `p`; `cup` removes two
neighbours on the line that are joined by an arc. -/
inductive Sweepable (edge : Fin n × ZMod 4 → Fin n × ZMod 4) :
    Finset (Fin n) → List (Fin n × ZMod 4) → Prop
  | nil : Sweepable edge ∅ []
  | root {A : Finset (Fin n)} (c : Fin n) (hc : c ∈ A)
      (h : Sweepable edge (A.erase c) [(c, 0), (c, 1), (c, 2), (c, 3)]) : Sweepable edge A []
  | cross {A : Finset (Fin n)} (L₁ L₂ : List (Fin n × ZMod 4)) (p : Fin n × ZMod 4) (c : Fin n)
      (i : ZMod 4) (hc : c ∈ A) (hp : edge p = (c, i))
      (h : Sweepable edge (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂)) :
      Sweepable edge A (L₁ ++ p :: L₂)
  | cup {A : Finset (Fin n)} (L₁ L₂ : List (Fin n × ZMod 4)) (p q : Fin n × ZMod 4)
      (hpq : edge p = q) (h : Sweepable edge A (L₁ ++ L₂)) :
      Sweepable edge A (L₁ ++ p :: q :: L₂)

/-- The residues modulo four. -/
theorem zmod4_eq (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j; decide

/-- A residue modulo four other than `i` is `i + 1`, `i + 2` or `i + 3`. -/
theorem zmod4_ne {i j : ZMod 4} (h : j ≠ i) : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
  revert i j; decide

/-- The residues `i`, `i + 1`, `i + 2`, `i + 3` modulo four are different. -/
theorem zmod4_add_ne (i : ZMod 4) :
    i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 3 ≠ i ∧ i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 2 ≠ i + 3 := by
  revert i; decide

/-- Four steps around a crossing lead back. -/
theorem zmod4_add_three_add_one (i : ZMod 4) : i + 3 + 1 = i := by
  revert i; decide

/-- The sum over the four residues. -/
theorem sum_zmod4 {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) (i : ZMod 4) :
    ∑ j : ZMod 4, f j = f i + f (i + 1) + f (i + 2) + f (i + 3) := by
  have h : ∀ i : ZMod 4, (Finset.univ : Finset (ZMod 4)) = {i, i + 1, i + 2, i + 3} := by decide
  rw [h i, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [add_assoc]
  all_goals revert i; decide

section Sums

variable {edge : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- A function that changes sign along the arcs of a state without line sums to zero over the
crossings. -/
theorem sum_eq_zero_of_isState {A : Finset (Fin n)} (hs : IsState edge A [])
    (hee : ∀ d, edge (edge d) = d) (z : Fin n × ZMod 4 → ℤ)
    (hz : ∀ d, Active A [] d → z (edge d) = -z d) :
    ∑ c ∈ A, ∑ i : ZMod 4, z (c, i) = 0 := by
  have hmem : ∀ d ∈ A ×ˢ (Finset.univ : Finset (ZMod 4)), edge d ∈ A ×ˢ Finset.univ := by
    intro d hd
    rw [Finset.mem_product] at hd ⊢
    rcases hs.active_edge d (Or.inl hd.1) with h | h
    · exact ⟨h, Finset.mem_univ _⟩
    · simp at h
  have h1 : ∑ d ∈ A ×ˢ (Finset.univ : Finset (ZMod 4)), z d =
      ∑ d ∈ A ×ˢ (Finset.univ : Finset (ZMod 4)), z (edge d) :=
    Finset.sum_nbij' edge edge hmem hmem (fun d _ => hee d) (fun d _ => hee d)
      (fun d _ => by rw [hee])
  have h2 : ∑ d ∈ A ×ˢ (Finset.univ : Finset (ZMod 4)), z (edge d) =
      -∑ d ∈ A ×ˢ (Finset.univ : Finset (ZMod 4)), z d := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => hz d (Or.inl (Finset.mem_product.1 hd).1)
  rw [← Finset.sum_product (s := A) (t := Finset.univ) (f := fun d => z d)]
  omega

end Sums

/-! ### Removing a root crossing -/

section Root

variable {edge : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- The four darts of a crossing are the darts whose first component is this crossing. -/
theorem mem_darts_iff (c : Fin n) (d : Fin n × ZMod 4) :
    d ∈ [(c, (0 : ZMod 4)), (c, 1), (c, 2), (c, 3)] ↔ d.1 = c := by
  obtain ⟨c', j⟩ := d
  constructor
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> exact h.1
  · rintro rfl
    rcases zmod4_eq j with rfl | rfl | rfl | rfl <;> simp

/-- The four darts of a crossing form a list without repetition. -/
theorem nodup_darts (c : Fin n) :
    ([(c, (0 : ZMod 4)), (c, 1), (c, 2), (c, 3)] : List (Fin n × ZMod 4)).Nodup := by
  have h : ([0, 1, 2, 3] : List (ZMod 4)).Nodup := by decide
  exact (h.map (f := fun j : ZMod 4 => (c, j)) fun a b hab => (Prod.mk.inj hab).2)

/-- Moving a crossing from below the line to the line does not change the active darts. -/
theorem active_root {A : Finset (Fin n)} {c : Fin n} (hc : c ∈ A) (d : Fin n × ZMod 4) :
    Active (A.erase c) [(c, 0), (c, 1), (c, 2), (c, 3)] d ↔ Active A [] d := by
  unfold Active
  rw [mem_darts_iff, Finset.mem_erase]
  by_cases h : d.1 = c
  · simp [h, hc]
  · simp [h]

/-- The state in which a crossing of a state without line has been moved to the line. -/
theorem IsState.root {A : Finset (Fin n)} (hs : IsState edge A []) {c : Fin n} (hc : c ∈ A) :
    IsState edge (A.erase c) [(c, 0), (c, 1), (c, 2), (c, 3)] where
  nodup := nodup_darts c
  notMem := fun d hd => by
    rw [mem_darts_iff] at hd
    simp [hd]
  active_edge := fun d hd => (active_root hc _).2 (hs.active_edge d ((active_root hc d).1 hd))

/-- Potentials survive when a crossing of a state without line is moved to the line. -/
theorem HasPotentials.root {A : Finset (Fin n)} (hs : IsState edge A [])
    (hee : ∀ d, edge (edge d) = d) (hp : HasPotentials edge A []) {c : Fin n} (hc : c ∈ A) :
    HasPotentials edge (A.erase c) [(c, 0), (c, 1), (c, 2), (c, 3)] := by
  intro z hz hk
  have hz' : ∀ d, Active A [] d → z (edge d) = -z d := fun d hd => hz d ((active_root hc d).2 hd)
  have hsum := sum_eq_zero_of_isState hs hee z hz'
  have hk' : ∀ c' ∈ A, ∑ i : ZMod 4, z (c', i) = 0 := by
    intro c' hc'
    by_cases h : c' = c
    · subst h
      rw [← Finset.add_sum_erase A _ hc', Finset.sum_eq_zero (fun x hx => hk x hx),
        add_zero] at hsum
      exact hsum
    · exact hk c' (Finset.mem_erase.2 ⟨h, hc'⟩)
  obtain ⟨g, hg1, -, hg3⟩ := hp z hz' hk'
  refine ⟨g, fun d hd => hg1 d (Finset.mem_of_mem_erase hd), ?_,
    fun d hd => hg3 d ((active_root hc d).1 hd)⟩
  rw [Cycle.chain_coe_cons]
  have h0 := hg1 (c, 0) hc
  have h1 := hg1 (c, 1) hc
  have h2 := hg1 (c, 2) hc
  have h3 := hg1 (c, 3) hc
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
    and_true]
  exact ⟨h0, h1, h2, h3⟩

end Root

/-! ### Removing a crossing joined to the line -/

section Cross

variable {edge : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- In a chain the first and the last member may be replaced by members that stand in the same
relations to their neighbours. -/
theorem isChain_cons_append_singleton_of {α : Type*} {R : α → α → Prop} {a a' b b' : α}
    (T : List α) (h : List.IsChain R (a :: (T ++ [b]))) (ha : ∀ d, R a d → R a' d)
    (hb : ∀ d, R d b → R d b') (hab : R a b → R a' b') : List.IsChain R (a' :: (T ++ [b'])) := by
  induction T generalizing a a' with
  | nil =>
    simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at h ⊢
    exact hab h
  | cons t T ih =>
    rw [List.cons_append, List.isChain_cons_cons] at h ⊢
    exact ⟨ha t h.1, ih h.2 (fun d hd => hd) (fun hd => hb _ hd)⟩

/-- The active darts after a crossing joined to the line by the dart `p` has been moved to the
line: the two ends of the arc at `p` are no longer active. -/
theorem active_cross {A : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)} {p : Fin n × ZMod 4}
    {c : Fin n} {i : ZMod 4} (hs : IsState edge A (L₁ ++ p :: L₂)) (hc : c ∈ A)
    (d : Fin n × ZMod 4) :
    Active (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂) d ↔
      Active A (L₁ ++ p :: L₂) d ∧ d ≠ p ∧ d ≠ (c, i) := by
  have hpA : p.1 ∉ A := hs.notMem p (by simp)
  have hnd := hs.nodup
  rw [List.nodup_middle, List.nodup_cons, List.mem_append] at hnd
  have hL1 : ∀ d ∈ L₁, d.1 ∉ A := fun d hd => hs.notMem d (by simp [hd])
  have hL2 : ∀ d ∈ L₂, d.1 ∉ A := fun d hd => hs.notMem d (by simp [hd])
  obtain ⟨hi1, hi2, hi3, -, -, -⟩ := zmod4_add_ne i
  unfold Active
  simp only [Finset.mem_erase, List.mem_append, List.mem_cons]
  constructor
  · rintro (⟨h1, h2⟩ | h | rfl | rfl | rfl | h)
    · exact ⟨Or.inl h2, fun h => hpA (h ▸ h2), fun h => h1 (by rw [h])⟩
    · exact ⟨Or.inr (Or.inl h), fun e => hnd.1 (Or.inl (e ▸ h)),
        fun e => hL1 d h (by rw [e]; exact hc)⟩
    · exact ⟨Or.inl hc, fun e => hpA (e ▸ hc), fun e => hi1 (Prod.mk.inj e).2⟩
    · exact ⟨Or.inl hc, fun e => hpA (e ▸ hc), fun e => hi2 (Prod.mk.inj e).2⟩
    · exact ⟨Or.inl hc, fun e => hpA (e ▸ hc), fun e => hi3 (Prod.mk.inj e).2⟩
    · exact ⟨Or.inr (Or.inr (Or.inr h)), fun e => hnd.1 (Or.inr (e ▸ h)),
        fun e => hL2 d h (by rw [e]; exact hc)⟩
  · rintro ⟨h | h | rfl | h, h2, h3⟩
    · by_cases hdc : d.1 = c
      · obtain ⟨c', j⟩ := d
        obtain rfl : c' = c := hdc
        have hj : j ≠ i := fun e => h3 (by rw [e])
        rcases zmod4_ne hj with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl ⟨hdc, h⟩
    · exact Or.inr (Or.inl h)
    · exact absurd rfl h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- The state in which a crossing joined to the line by the dart `p` has been moved to the line:
its other three darts take the place of `p`. -/
theorem IsState.cross {A : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)} {p : Fin n × ZMod 4}
    {c : Fin n} {i : ZMod 4} (hs : IsState edge A (L₁ ++ p :: L₂))
    (hee : ∀ d, edge (edge d) = d) (hc : c ∈ A) (hpe : edge p = (c, i)) :
    IsState edge (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂) := by
  have hcp : edge (c, i) = p := by rw [← hpe, hee]
  have hL : ∀ d ∈ L₁ ++ L₂, d.1 ∉ A := fun d hd => hs.notMem d (by
    rw [List.mem_append] at hd ⊢
    exact hd.imp_right (List.mem_cons_of_mem _))
  have hnd := hs.nodup
  rw [List.nodup_middle, List.nodup_cons] at hnd
  have hmem : ∀ j : ZMod 4, (c, j) ∉ L₁ ++ L₂ := fun j h => hL _ h hc
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_middle, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · rw [List.mem_append, List.mem_cons, List.mem_cons]
      rintro (h | h | h | h)
      · exact hmem _ (List.mem_append_left _ h)
      · exact (zmod4_add_ne i).2.2.2.1 (Prod.mk.inj h).2
      · exact (zmod4_add_ne i).2.2.2.2.1 (Prod.mk.inj h).2
      · exact hmem _ (List.mem_append_right _ h)
    rw [List.nodup_middle, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · rw [List.mem_append, List.mem_cons]
      rintro (h | h | h)
      · exact hmem _ (List.mem_append_left _ h)
      · exact (zmod4_add_ne i).2.2.2.2.2 (Prod.mk.inj h).2
      · exact hmem _ (List.mem_append_right _ h)
    rw [List.nodup_middle, List.nodup_cons]
    exact ⟨hmem _, hnd.2⟩
  · intro d hd
    rw [List.mem_append, List.mem_cons, List.mem_cons, List.mem_cons] at hd
    rcases hd with h | rfl | rfl | rfl | h
    · exact fun h' => hL d (List.mem_append_left _ h) (Finset.mem_of_mem_erase h')
    · exact Finset.notMem_erase _ _
    · exact Finset.notMem_erase _ _
    · exact Finset.notMem_erase _ _
    · exact fun h' => hL d (List.mem_append_right _ h) (Finset.mem_of_mem_erase h')
  · intro d hd
    obtain ⟨h1, h2, h3⟩ := (active_cross hs hc d).1 hd
    refine (active_cross hs hc _).2 ⟨hs.active_edge d h1, fun h => h3 ?_, fun h => h2 ?_⟩
    · rw [← hee d, h, hpe]
    · rw [← hee d, h, hcp]

/-- Potentials survive when a crossing joined to the line is moved to the line. -/
theorem HasPotentials.cross {A : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)}
    {p : Fin n × ZMod 4} {c : Fin n} {i : ZMod 4} (hs : IsState edge A (L₁ ++ p :: L₂))
    (hee : ∀ d, edge (edge d) = d) (hp : HasPotentials edge A (L₁ ++ p :: L₂)) (hc : c ∈ A)
    (hpe : edge p = (c, i)) :
    HasPotentials edge (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂) := by
  intro z' hz' hk'
  have hpA : p.1 ∉ A := hs.notMem p (by simp)
  have hcp : edge (c, i) = p := by rw [← hpe, hee]
  have hAp : ∀ (c' : Fin n) (j : ZMod 4), c' ∈ A → (c', j) ≠ p := fun c' j h e => hpA (e ▸ h)
  obtain ⟨s, hs'⟩ : ∃ s : ℤ, s = -(z' (c, i + 1) + z' (c, i + 2) + z' (c, i + 3)) := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : Fin n × ZMod 4 → ℤ,
      z = fun d => if d = (c, i) then s else if d = p then -s else z' d := ⟨_, rfl⟩
  have hzc : z (c, i) = s := by rw [hzdef]; exact if_pos rfl
  have hzp : z p = -s := by
    rw [hzdef]
    exact (if_neg (fun e => hAp c i hc e.symm)).trans (if_pos rfl)
  have hzo : ∀ d, d ≠ p → d ≠ (c, i) → z d = z' d := fun d h1 h2 => by
    rw [hzdef]
    exact (if_neg h2).trans (if_neg h1)
  have hz : ∀ d, Active A (L₁ ++ p :: L₂) d → z (edge d) = -z d := by
    intro d hd
    by_cases h1 : d = p
    · subst h1
      rw [hpe, hzc, hzp, neg_neg]
    by_cases h2 : d = (c, i)
    · subst h2
      rw [hcp, hzc, hzp]
    have h3 : edge d ≠ p := fun h => h2 (by rw [← hee d, h, hpe])
    have h4 : edge d ≠ (c, i) := fun h => h1 (by rw [← hee d, h, hcp])
    rw [hzo _ h3 h4, hzo _ h1 h2]
    exact hz' d ((active_cross hs hc d).2 ⟨hd, h1, h2⟩)
  have hk : ∀ c' ∈ A, ∑ j : ZMod 4, z (c', j) = 0 := by
    intro c' hc'
    by_cases h : c' = c
    · subst h
      have e1 : (c', i + 1) ≠ (c', i) := fun e => (zmod4_add_ne i).1 (Prod.mk.inj e).2
      have e2 : (c', i + 2) ≠ (c', i) := fun e => (zmod4_add_ne i).2.1 (Prod.mk.inj e).2
      have e3 : (c', i + 3) ≠ (c', i) := fun e => (zmod4_add_ne i).2.2.1 (Prod.mk.inj e).2
      rw [sum_zmod4 _ i, hzc, hzo _ (hAp _ _ hc') e1, hzo _ (hAp _ _ hc') e2,
        hzo _ (hAp _ _ hc') e3, hs']
      ring
    · rw [← hk' c' (Finset.mem_erase.2 ⟨h, hc'⟩)]
      exact Finset.sum_congr rfl fun j _ =>
        hzo _ (hAp _ _ hc') fun e => h (Prod.mk.inj e).1
  obtain ⟨g, hg1, hg2, hg3⟩ := hp z hz hk
  refine ⟨g, fun d hd => hg1 d (Finset.mem_of_mem_erase hd), ?_, ?_⟩
  · have e1 : g (c, i + 1) = g p := by
      have := hg1 (c, i) hc
      rwa [hcp] at this
    have e2 : g (c, i + 2) = g (edge (c, i + 1)) := by
      have := hg1 (c, i + 1) hc
      rwa [show i + 1 + 1 = i + 2 by ring] at this
    have e3 : g (c, i + 3) = g (edge (c, i + 2)) := by
      have := hg1 (c, i + 2) hc
      rwa [show i + 2 + 1 = i + 3 by ring] at this
    have e4 : g (c, i) = g (edge (c, i + 3)) := by
      have := hg1 (c, i + 3) hc
      rwa [zmod4_add_three_add_one] at this
    have r1 : ((L₁ ++ p :: L₂ : List (Fin n × ZMod 4)) : Cycle (Fin n × ZMod 4)) =
        ((p :: (L₂ ++ L₁) : List (Fin n × ZMod 4)) : Cycle (Fin n × ZMod 4)) :=
      Cycle.coe_eq_coe.2 List.isRotated_append
    have r2 : ((L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂ : List (Fin n × ZMod 4)) :
        Cycle (Fin n × ZMod 4)) =
        (((c, i + 1) :: (c, i + 2) :: (c, i + 3) :: (L₂ ++ L₁) : List (Fin n × ZMod 4)) :
          Cycle (Fin n × ZMod 4)) :=
      Cycle.coe_eq_coe.2 List.isRotated_append
    rw [r1, Cycle.chain_coe_cons] at hg2
    rw [r2, Cycle.chain_coe_cons]
    simp only [List.cons_append, List.isChain_cons_cons]
    refine ⟨e2, e3, ?_⟩
    refine isChain_cons_append_singleton_of _ hg2 (fun d hd => ?_) (fun d hd => ?_) (fun h => ?_)
    · rw [hd, hpe, e4]
    · rw [e1, hd]
    · rw [e1, h, hpe, e4]
  · intro d hd
    obtain ⟨h1, h2, h3⟩ := (active_cross hs hc d).1 hd
    rw [← hzo d h2 h3]
    exact hg3 d h1

end Cross

/-! ### Removing an arc between neighbours on the line -/

section Cup

variable {edge : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- The active darts after two neighbours on the line have been removed. -/
theorem active_cup {A : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)} {p q : Fin n × ZMod 4}
    (hs : IsState edge A (L₁ ++ p :: q :: L₂)) (d : Fin n × ZMod 4) :
    Active A (L₁ ++ L₂) d ↔ Active A (L₁ ++ p :: q :: L₂) d ∧ d ≠ p ∧ d ≠ q := by
  have hpA : p.1 ∉ A := hs.notMem p (by simp)
  have hqA : q.1 ∉ A := hs.notMem q (by simp)
  have hnd := hs.nodup
  rw [List.nodup_middle, List.nodup_cons, List.nodup_middle, List.nodup_cons] at hnd
  obtain ⟨hp, hq, -⟩ := hnd
  have hp' : p ∉ L₁ ++ L₂ := fun h => hp (by
    rw [List.mem_append] at h ⊢
    exact h.imp_right (List.mem_cons_of_mem _))
  unfold Active
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (h | h | h)
    · exact ⟨Or.inl h, fun e => hpA (e ▸ h), fun e => hqA (e ▸ h)⟩
    · exact ⟨Or.inr (Or.inl h), fun e => hp' (List.mem_append_left _ (e ▸ h)),
        fun e => hq (List.mem_append_left _ (e ▸ h))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h))), fun e => hp' (List.mem_append_right _ (e ▸ h)),
        fun e => hq (List.mem_append_right _ (e ▸ h))⟩
  · rintro ⟨h | h | rfl | rfl | h, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact Or.inr (Or.inr h)

/-- The state in which two neighbours on the line, joined by an arc, have been removed. -/
theorem IsState.cup {A : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)} {p q : Fin n × ZMod 4}
    (hs : IsState edge A (L₁ ++ p :: q :: L₂)) (hee : ∀ d, edge (edge d) = d)
    (hpq : edge p = q) : IsState edge A (L₁ ++ L₂) := by
  have hqp : edge q = p := by rw [← hpq, hee]
  refine ⟨hs.nodup.sublist ?_, fun d hd => hs.notMem d ?_, fun d hd => ?_⟩
  · exact List.Sublist.append (List.Sublist.refl _)
      ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))
  · rw [List.mem_append] at hd ⊢
    exact hd.imp_right fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  · obtain ⟨h1, h2, h3⟩ := (active_cup hs d).1 hd
    refine (active_cup hs _).2 ⟨hs.active_edge d h1, fun h => h3 ?_, fun h => h2 ?_⟩
    · rw [← hee d, h, hpq]
    · rw [← hee d, h, hqp]

/-- Potentials survive when two neighbours on the line, joined by an arc, are removed. -/
theorem HasPotentials.cup {A : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)}
    {p q : Fin n × ZMod 4} (hs : IsState edge A (L₁ ++ p :: q :: L₂))
    (hee : ∀ d, edge (edge d) = d) (hp : HasPotentials edge A (L₁ ++ p :: q :: L₂))
    (hpq : edge p = q) : HasPotentials edge A (L₁ ++ L₂) := by
  intro z' hz' hk'
  have hpA : p.1 ∉ A := hs.notMem p (by simp)
  have hqA : q.1 ∉ A := hs.notMem q (by simp)
  have hqp : edge q = p := by rw [← hpq, hee]
  obtain ⟨z, hzdef⟩ : ∃ z : Fin n × ZMod 4 → ℤ,
      z = fun d => if d = p then 0 else if d = q then 0 else z' d := ⟨_, rfl⟩
  have hzp : z p = 0 := by rw [hzdef]; exact if_pos rfl
  have hzq : z q = 0 := by
    rw [hzdef]
    by_cases h : q = p
    · exact if_pos h
    · exact (if_neg h).trans (if_pos rfl)
  have hzo : ∀ d, d ≠ p → d ≠ q → z d = z' d := fun d h1 h2 => by
    rw [hzdef]
    exact (if_neg h1).trans (if_neg h2)
  have hz : ∀ d, Active A (L₁ ++ p :: q :: L₂) d → z (edge d) = -z d := by
    intro d hd
    by_cases h1 : d = p
    · subst h1
      rw [hpq, hzq, hzp, neg_zero]
    by_cases h2 : d = q
    · subst h2
      rw [hqp, hzq, hzp, neg_zero]
    have h3 : edge d ≠ p := fun h => h2 (by rw [← hee d, h, hpq])
    have h4 : edge d ≠ q := fun h => h1 (by rw [← hee d, h, hqp])
    rw [hzo _ h3 h4, hzo _ h1 h2]
    exact hz' d ((active_cup hs d).2 ⟨hd, h1, h2⟩)
  have hk : ∀ c' ∈ A, ∑ j : ZMod 4, z (c', j) = 0 := by
    intro c' hc'
    rw [← hk' c' hc']
    exact Finset.sum_congr rfl fun j _ =>
      hzo _ (fun e => hpA (e ▸ hc')) (fun e => hqA (e ▸ hc'))
  obtain ⟨g, hg1, hg2, hg3⟩ := hp z hz hk
  refine ⟨g, hg1, ?_, ?_⟩
  · have gpq : g p = g q := by
      have h := hg3 p (Or.inr (by simp))
      rw [hzp, hpq, Int.cast_zero] at h
      exact sub_eq_zero.1 h.symm
    have r1 : ((L₁ ++ p :: q :: L₂ : List (Fin n × ZMod 4)) : Cycle (Fin n × ZMod 4)) =
        ((p :: q :: (L₂ ++ L₁) : List (Fin n × ZMod 4)) : Cycle (Fin n × ZMod 4)) :=
      Cycle.coe_eq_coe.2 List.isRotated_append
    have r2 : ((L₁ ++ L₂ : List (Fin n × ZMod 4)) : Cycle (Fin n × ZMod 4)) =
        ((L₂ ++ L₁ : List (Fin n × ZMod 4)) : Cycle (Fin n × ZMod 4)) :=
      Cycle.coe_eq_coe.2 List.isRotated_append
    rw [r1, Cycle.chain_coe_cons, List.cons_append, List.isChain_cons_cons] at hg2
    rw [r2]
    generalize L₂ ++ L₁ = T' at hg2 ⊢
    rcases T' with - | ⟨t, T⟩
    · exact Cycle.Chain.nil _
    · rw [Cycle.chain_coe_cons]
      rw [List.cons_append, List.isChain_cons_cons] at hg2
      obtain ⟨-, hqt, hch⟩ := hg2
      have gtp : g t = g p := by rw [hqt, hqp]
      exact isChain_cons_append_singleton_of _ hch (fun d hd => hd)
        (fun d hd => by rw [gtp, hd]) (fun h => by rw [gtp, h])
  · intro d hd
    obtain ⟨h1, h2, h3⟩ := (active_cup hs d).1 hd
    rw [← hzo d h2 h3]
    exact hg3 d h1

end Cup

/-! ### An arc between neighbours -/

/-- Let the members `f 0, …, f (m - 1)` of a line be paired by an involution `e` without fixed
points, and let every function that changes sign under `e` be the difference of a function `g`
along `e`, where `g` takes at each member of the line the value that it takes at the partner of
the member before.  Then two neighbours on the line are partners. -/
theorem exists_adjacent_arc {α : Type*} [DecidableEq α] (e : α → α) (hee : ∀ d, e (e d) = d)
    (hne : ∀ d, e d ≠ d) (m : ℕ) (f : ℕ → α) (hm : 0 < m)
    (hinj : ∀ s < m, ∀ t < m, f s = f t → s = t) (hmem : ∀ s < m, ∃ t < m, e (f s) = f t)
    (hpot : ∀ z : α → ℤ, (∀ d, z (e d) = -z d) → (∀ d, (∀ t < m, d ≠ f t) → z d = 0) →
      ∃ g : α → ℚ, (∀ t, t + 1 < m → g (f (t + 1)) = g (e (f t))) ∧
        ∀ t < m, (z (f t) : ℚ) = g (f t) - g (e (f t))) :
    ∃ k, k + 1 < m ∧ e (f k) = f (k + 1) := by
  classical
  have hex : ∃ len k l, k < l ∧ l < m ∧ e (f k) = f l ∧ l - k = len := by
    obtain ⟨t, ht, h0⟩ := hmem 0 hm
    have ht0 : t ≠ 0 := fun h => hne (f 0) (by rw [h0, h])
    exact ⟨t - 0, 0, t, Nat.pos_of_ne_zero ht0, ht, h0, rfl⟩
  obtain ⟨k, l, hkl, hl, hkl', hlen⟩ := Nat.find_spec hex
  have hmin : ∀ k' l', k' < l' → l' < m → e (f k') = f l' → l - k ≤ l' - k' := by
    intro k' l' h1 h2 h3
    rw [hlen]
    exact Nat.find_min' hex ⟨k', l', h1, h2, h3, rfl⟩
  have hlk : e (f l) = f k := by rw [← hkl', hee]
  by_cases hadj : l = k + 1
  · exact ⟨k, hadj ▸ hl, hadj ▸ hkl'⟩
  exfalso
  have hs : k + 1 < l := by omega
  obtain ⟨s', hs', hss'⟩ := hmem (k + 1) (by omega)
  have h1 : s' ≠ k + 1 := fun h => hne (f (k + 1)) (by rw [hss', h])
  have h2 : s' ≠ k := by
    intro h
    rw [h] at hss'
    have : f (k + 1) = f l := by rw [← hkl', ← hss', hee]
    have := hinj _ (by omega) _ hl this
    omega
  have h3 : s' ≠ l := by
    intro h
    rw [h] at hss'
    have : f (k + 1) = f k := by rw [← hee (f (k + 1)), hss', hlk]
    have := hinj _ (by omega) _ (by omega) this
    omega
  by_cases hin : k + 1 < s' ∧ s' < l
  · have := hmin (k + 1) s' hin.1 hs' hss'
    omega
  obtain ⟨z, hzdef⟩ : ∃ z : α → ℤ, z = fun d => if d = f k then 1 else if d = f l then -1 else 0 :=
    ⟨_, rfl⟩
  have hfkl : f k ≠ f l := fun h => by
    have := hinj k (by omega) l hl h
    omega
  have hzk : z (f k) = 1 := by rw [hzdef]; exact if_pos rfl
  have hzl : z (f l) = -1 := by
    rw [hzdef]
    exact (if_neg (Ne.symm hfkl)).trans (if_pos rfl)
  have hzo : ∀ d, d ≠ f k → d ≠ f l → z d = 0 := fun d h1 h2 => by
    rw [hzdef]
    exact (if_neg h1).trans (if_neg h2)
  have hzt : ∀ t < m, t ≠ k → t ≠ l → z (f t) = 0 := fun t ht h1 h2 =>
    hzo _ (fun h => h1 (hinj t ht k (by omega) h)) (fun h => h2 (hinj t ht l hl h))
  have hz : ∀ d, z (e d) = -z d := by
    intro d
    by_cases h1 : d = f k
    · rw [h1, hkl', hzl, hzk]
    by_cases h2 : d = f l
    · rw [h2, hlk, hzl, hzk, neg_neg]
    have h3 : e d ≠ f k := fun h => h2 (by rw [← hee d, h, hkl'])
    have h4 : e d ≠ f l := fun h => h1 (by rw [← hee d, h, hlk])
    rw [hzo _ h3 h4, hzo _ h1 h2, neg_zero]
  obtain ⟨g, hg1, hg2⟩ := hpot z hz fun d hd => hzo d (hd k (by omega)) (hd l hl)
  have hstep : ∀ t, t + 1 < m → g (f (t + 1)) = g (f t) - z (f t) := by
    intro t ht
    rw [hg1 t ht, hg2 t (by omega)]
    exact eq_sub_iff_add_eq.2 (add_sub_cancel _ _)
  have hB1 : ∀ j, j ≤ k → g (f (k - j)) = g (f k) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have h := hstep (k - (j + 1)) (by omega)
      rw [show k - (j + 1) + 1 = k - j by omega, ih (by omega),
        hzt (k - (j + 1)) (by omega) (by omega) (by omega)] at h
      rw [h]
      simp
  have hA : ∀ t, k + 1 ≤ t → t ≤ l → g (f t) = g (f k) - 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      rw [hstep k (by omega), hzk]
      simp
    | succ t ht ih =>
      intro htl
      rw [hstep t (by omega), ih (by omega), hzt t (by omega) (by omega) (by omega)]
      simp
  have hB2 : ∀ t, l + 1 ≤ t → t < m → g (f t) = g (f k) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro h
      rw [hstep l h, hA l (by omega) le_rfl, hzl]
      simp
    | succ t ht ih =>
      intro htm
      rw [hstep t htm, ih (by omega), hzt t (by omega) (by omega) (by omega)]
      simp
  have hzs : (z (f (k + 1)) : ℚ) = 0 := by
    rw [hzt (k + 1) (by omega) (by omega) (by omega)]
    simp
  have hG := hg2 (k + 1) (by omega)
  rw [hzs, hss', hA (k + 1) le_rfl (by omega)] at hG
  have hs'' : g (f s') = g (f k) := by
    by_cases hlt : s' < k
    · have := hB1 (k - s') (by omega)
      rwa [show k - (k - s') = s' by omega] at this
    · exact hB2 s' (by omega) hs'
  rw [hs''] at hG
  linarith

/-! ### The sweep -/

section Main

variable {edge : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- In a state with potentials in which no dart of the line is joined to a crossing below, two
neighbours on the line are joined by an arc. -/
theorem exists_cup {A : Finset (Fin n)} {L : List (Fin n × ZMod 4)} (hs : IsState edge A L)
    (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d) (hp : HasPotentials edge A L)
    (hL : L ≠ []) (hA : ∀ p ∈ L, (edge p).1 ∉ A) :
    ∃ (L₁ L₂ : List (Fin n × ZMod 4)) (p q : Fin n × ZMod 4),
      L = L₁ ++ p :: q :: L₂ ∧ edge p = q := by
  have hm : 0 < L.length := List.length_pos_of_ne_nil hL
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fin n × ZMod 4, f = fun t => L.getD t (L.head hL) := ⟨_, rfl⟩
  have hft : ∀ t (ht : t < L.length), f t = L[t] := fun t ht => by
    rw [hf]
    exact List.getD_eq_getElem _ _ ht
  have hedge : ∀ p ∈ L, edge p ∈ L := fun p hp' =>
    (hs.active_edge p (Or.inr hp')).resolve_left (hA p hp')
  obtain ⟨k, hk, hkk⟩ := exists_adjacent_arc edge hee hne L.length f hm
    (fun s hs' t ht h => by
      rw [hft s hs', hft t ht] at h
      exact hs.nodup.getElem_inj_iff.1 h)
    (fun s hs' => by
      obtain ⟨t, ht, h⟩ := List.getElem_of_mem (hedge _ (List.getElem_mem hs'))
      exact ⟨t, ht, by rw [hft s hs', hft t ht, h]⟩)
    (fun z hz hz0 => by
      have hk : ∀ c ∈ A, ∑ i : ZMod 4, z (c, i) = 0 := fun c hc =>
        Finset.sum_eq_zero fun i _ => hz0 _ fun t ht h => hs.notMem (c, i) (by
          rw [h, hft t ht]
          exact List.getElem_mem ht) hc
      obtain ⟨g, -, hg2, hg3⟩ := hp z (fun d _ => hz d) hk
      refine ⟨g, fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hL
        rw [Cycle.chain_coe_cons, ← List.cons_append] at hg2
        have h := hg2.left_of_append.getElem t ht
        rw [hft t (by omega), hft (t + 1) ht]
        exact h
      · rw [hft t ht]
        exact hg3 _ (Or.inr (List.getElem_mem ht)))
  refine ⟨L.take k, L.drop (k + 2), L[k], L[k + 1], ?_, ?_⟩
  · rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]
  · rw [← hft k (by omega), ← hft (k + 1) hk]
    exact hkk

/-- A state with potentials can be taken apart: by removing a crossing when the line is empty, a
crossing joined to the line, or an arc between two neighbours on the line. -/
theorem sweepable_of_hasPotentials (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    (N : ℕ) : ∀ (A : Finset (Fin n)) (L : List (Fin n × ZMod 4)), 5 * A.card + L.length ≤ N →
      IsState edge A L → HasPotentials edge A L → Sweepable edge A L := by
  induction N with
  | zero =>
    intro A L hN hs hp
    have hA : A = ∅ := Finset.card_eq_zero.1 (by omega)
    have hL : L = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hA, hL]
    exact Sweepable.nil
  | succ N ih =>
    intro A L hN hs hp
    by_cases hL : L = []
    · subst hL
      by_cases hA : A = ∅
      · rw [hA]
        exact Sweepable.nil
      · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hA
        have hcard := Finset.card_erase_of_mem hc
        have hpos := Finset.card_pos.2 ⟨c, hc⟩
        refine Sweepable.root c hc (ih _ _ ?_ (hs.root hc) (hp.root hs hee hc))
        simp only [List.length_cons, List.length_nil] at hN ⊢
        omega
    · by_cases hjoin : ∃ p ∈ L, (edge p).1 ∈ A
      · obtain ⟨p, hpL, hpA⟩ := hjoin
        obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hpL
        have hpe : edge p = ((edge p).1, (edge p).2) := rfl
        have hcard := Finset.card_erase_of_mem hpA
        have hpos := Finset.card_pos.2 ⟨_, hpA⟩
        refine Sweepable.cross L₁ L₂ p _ _ hpA hpe
          (ih _ _ ?_ (hs.cross hee hpA hpe) (hp.cross hs hee hpA hpe))
        simp only [List.length_append, List.length_cons] at hN ⊢
        omega
      · have hA : ∀ p ∈ L, (edge p).1 ∉ A := fun p hp' h => hjoin ⟨p, hp', h⟩
        obtain ⟨L₁, L₂, p, q, rfl, hpq⟩ := exists_cup hs hee hne hp hL hA
        refine Sweepable.cup L₁ L₂ p q hpq (ih _ _ ?_ (hs.cup hee hpq) (hp.cup hs hee hpq))
        simp only [List.length_append, List.length_cons] at hN ⊢
        omega

/-- The state in which all crossings lie below an empty line. -/
theorem isState_univ (edge : Fin n × ZMod 4 → Fin n × ZMod 4) : IsState edge Finset.univ [] :=
  ⟨List.nodup_nil, fun _ hd => absurd hd List.not_mem_nil,
    fun _ _ => Or.inl (Finset.mem_univ _)⟩

/-- If every integer flow on the arcs is the coboundary of a rational function on faces, the
crossings can be taken apart one after the other from the outside. -/
theorem sweepable_univ (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    (hpot : ∀ z : Fin n × ZMod 4 → ℤ, (∀ d, z (edge d) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
        ∃ g : Fin n × ZMod 4 → ℚ, (∀ d, g ((edge d).1, (edge d).2 + 1) = g d) ∧
          ∀ d, (z d : ℚ) = g d - g (edge d)) :
    Sweepable edge Finset.univ [] := by
  refine sweepable_of_hasPotentials hee hne _ _ _ le_rfl (isState_univ edge) ?_
  intro z hz hk
  obtain ⟨g, hg1, hg2⟩ := hpot z (fun d => hz d (Or.inl (Finset.mem_univ _)))
    fun c => hk c (Finset.mem_univ _)
  refine ⟨g, fun d _ => ?_, Cycle.Chain.nil _, fun d _ => hg2 d⟩
  have h := hg1 (edge d)
  rwa [hee] at h

end Main

end Diagram.Realization
