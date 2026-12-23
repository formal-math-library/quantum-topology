/-
The Seifert circles of a closed braid diagram.
-/
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The Seifert circles of a closed braid diagram

The oriented smoothing of the closure diagram of a braid word on `n` strands, directed along the
braid, smooths every crossing so that the strands go straight down: it gives the `A`-smoothing to
the crossings of generators and the `B`-smoothing to the crossings of their inverses.  Its
circles, the Seifert circles of the diagram, run along the `n` strand positions, so there are `n`
of them.  For a positive word this is the state without `B`-smoothings.

* `Diagram.numCycles_eq_card_range`: counting the cycles of a permutation by an invariant;
* `Braid.smooth_closureDiagram_not`: the oriented smoothing of a closed braid diagram;
* `Braid.numCycles_smoothPerm_closureDiagram`: its cycles of darts, two for each strand position
  at which a letter crosses;
* `Braid.numCircles_closureDiagram_not`: a closed braid diagram on `n` strands has `n` Seifert
  circles;
* `Braid.numCircles_closureDiagram_of_forall_eq_true`: the case of a positive word.
-/

namespace Diagram

/-- A permutation of a finite type has as many cycles as a function has values, when the function
is constant along the permutation and two points with the same value lie on one cycle. -/
theorem numCycles_eq_card_range {α β : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (f : α → β) (hf : ∀ x, f (σ x) = f x) (hsep : ∀ x y, f x = f y → σ.SameCycle x y) :
    numCycles σ = Nat.card (Set.range f) := by
  rw [numCycles_eq_natCard]
  have hinv : ∀ x, f (σ⁻¹ x) = f x := fun x => by
    rw [← hf (σ⁻¹ x)]
    simp
  have hpow : ∀ (i : ℤ) (x : α), f ((σ ^ i) x) = f x := by
    intro i
    induction i using Int.induction_on with
    | zero => intro x; simp
    | succ i ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
    | pred i ih => intro x; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]
  have hconst : ∀ x y, σ.SameCycle x y → f x = f y := by
    rintro x y ⟨i, rfl⟩
    exact (hpow i x).symm
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (s := Equiv.Perm.SameCycle.setoid σ) (fun x => (⟨f x, x, rfl⟩ : Set.range f))
      fun x y h => Subtype.ext (hconst x y h)) ⟨?_, ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound (hsep x y (congrArg Subtype.val h))
  · rintro ⟨_, x, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩

end Diagram

namespace Braid

variable {n : ℕ}

/-- The oriented smoothing of a closed braid diagram, which gives the `B`-smoothing exactly to the
crossings of the inverses of generators, joins at every crossing the two darts on the right and
the two darts on the left: the strands go straight down. -/
theorem smooth_closureDiagram_not (w : List (Fin (n - 1) × Bool)) (j : Fin w.length)
    (i : ZMod 4) :
    (closureDiagram w).smooth (fun j => !(w.get j).2) (j, i) =
      (j, if i = 0 ∨ i = 2 then i + 1 else i - 1) := by
  have key : ∀ (b : Bool) (i : ZMod 4), ((decide (i = 1 ∨ i = 3) == b) = !b) ↔ (i = 0 ∨ i = 2) := by
    decide
  by_cases hi : i = 0 ∨ i = 2
  · rw [if_pos hi]
    exact if_pos ((key _ i).2 hi)
  · rw [if_neg hi]
    exact if_neg fun h => hi ((key _ i).1 h)

/-- The oriented smoothing joins the dart above a crossing at a strand position to the dart
below the crossing at the same position. -/
theorem smooth_closureDiagram_not_dartAt (w : List (Fin (n - 1) × Bool)) (j : Fin w.length)
    (p : ℕ) (b : Bool) :
    (closureDiagram w).smooth (fun j => !(w.get j).2) (j, dartAt w j p b) =
      (j, dartAt w j p !b) := by
  rw [smooth_closureDiagram_not]
  refine congrArg (Prod.mk j) ?_
  unfold dartAt
  by_cases hp : p = (w.get j).1.val
  · simp only [if_pos hp]
    cases b <;> decide
  · simp only [if_neg hp]
    cases b <;> decide

/-- Any two members of a list without repetitions lie on one cycle of the cyclic permutation of
the list. -/
theorem sameCycle_formPerm {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) : l.formPerm.SameCycle a b := by
  by_cases hn : 2 ≤ l.length
  · exact (List.isCycle_formPerm hl hn).sameCycle
      ((List.formPerm_apply_mem_ne_self_iff l hl a ha).2 hn)
      ((List.formPerm_apply_mem_ne_self_iff l hl b hb).2 hn)
  · obtain ⟨c, rfl⟩ : ∃ c, l = [c] := by
      match l, ha, hn with
      | [c], _, _ => exact ⟨c, rfl⟩
      | _ :: _ :: _, _, hn => exact absurd (by simp) hn
    rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]

/-- In the oriented smoothing of a closed braid diagram, an arc followed by a smoothing arc leads
from the dart below a crossing at a strand position to the dart below the next crossing at that
position. -/
theorem smooth_edge_closureDiagram_below {w : List (Fin (n - 1) × Bool)} {p : ℕ}
    {j : Fin w.length} (hj : Touches w p j) :
    (closureDiagram w).smooth (fun j => !(w.get j).2)
        ((closureDiagram w).edge (j, dartAt w j p true)) =
      (nextLetterAt w p j, dartAt w (nextLetterAt w p j) p true) := by
  have h1 : (closureDiagram w).edge (j, dartAt w j p true) =
      (nextLetterAt w p j, dartAt w (nextLetterAt w p j) p false) :=
    closureEdge_below hj (isCyclicNext_nextLetterAt w hj)
  rw [h1]
  exact smooth_closureDiagram_not_dartAt w _ p false

/-- In the oriented smoothing of a closed braid diagram, an arc followed by a smoothing arc leads
from the dart above a crossing at a strand position to the dart above the previous crossing at
that position. -/
theorem smooth_edge_closureDiagram_above {w : List (Fin (n - 1) × Bool)} {p : ℕ}
    {j : Fin w.length} (hj : Touches w p j) :
    (closureDiagram w).smooth (fun j => !(w.get j).2)
        ((closureDiagram w).edge (j, dartAt w j p false)) =
      ((nextLetterAt w p).symm j, dartAt w ((nextLetterAt w p).symm j) p false) := by
  have hmem : (nextLetterAt w p).symm j ∈ lettersAt w p := by
    apply List.formPerm_mem_iff_mem.1
    change nextLetterAt w p ((nextLetterAt w p).symm j) ∈ _
    rw [Equiv.apply_symm_apply]
    exact (mem_lettersAt w p j).2 hj
  have htouch := (mem_lettersAt w p _).1 hmem
  have hnext := isCyclicNext_nextLetterAt w htouch
  rw [Equiv.apply_symm_apply] at hnext
  have h1 : (closureDiagram w).edge (j, dartAt w j p false) =
      ((nextLetterAt w p).symm j, dartAt w ((nextLetterAt w p).symm j) p true) :=
    closureEdge_above htouch hnext
  rw [h1]
  exact smooth_closureDiagram_not_dartAt w _ p true

/-- The circles of the oriented smoothing of a closed braid diagram run along the strand
positions at which a letter crosses, one circle for each such position: followed along arcs and
smoothing arcs the darts fall into two cycles for each such position, one through the darts below
the crossings and one through the darts above them. -/
theorem numCycles_smoothPerm_closureDiagram (w : List (Fin (n - 1) × Bool)) :
    Diagram.numCycles ((closureDiagram w).smoothPerm (fun j => !(w.get j).2) *
        (closureDiagram w).edgePerm) =
      2 * (Finset.univ.filter fun p : Fin n => ∃ j, Touches w p j).card := by
  classical
  set φ : Equiv.Perm (closureDiagram w).Dart :=
    (closureDiagram w).smoothPerm (fun j => !(w.get j).2) * (closureDiagram w).edgePerm with hφ
  -- the darts, and the permutation of the letters at a position followed by the darts below or
  -- above
  let mk : Fin w.length → ZMod 4 → (closureDiagram w).Dart := fun j i => (j, i)
  let τ : ℕ → Bool → Equiv.Perm (Fin w.length) := fun p b =>
    if b then nextLetterAt w p else (nextLetterAt w p)⁻¹
  have hτmem : ∀ (p : ℕ) (b : Bool) (j : Fin w.length), j ∈ lettersAt w p →
      τ p b j ∈ lettersAt w p := by
    intro p b j hj
    cases b
    · apply List.formPerm_mem_iff_mem.1
      change nextLetterAt w p ((nextLetterAt w p).symm j) ∈ _
      rw [Equiv.apply_symm_apply]
      exact hj
    · exact List.formPerm_mem_iff_mem.2 hj
  have hstep : ∀ (p : ℕ) (b : Bool) (j : Fin w.length), Touches w p j →
      φ (mk j (dartAt w j p b)) = mk (τ p b j) (dartAt w (τ p b j) p b) := by
    intro p b j hj
    cases b
    · exact smooth_edge_closureDiagram_above hj
    · exact smooth_edge_closureDiagram_below hj
  have hpow : ∀ (p : ℕ) (b : Bool) (k : ℕ) (j : Fin w.length), Touches w p j →
      (φ ^ k) (mk j (dartAt w j p b)) = mk ((τ p b ^ k) j) (dartAt w ((τ p b ^ k) j) p b) ∧
        Touches w p ((τ p b ^ k) j) := by
    intro p b k
    induction k with
    | zero => exact fun j hj => ⟨rfl, hj⟩
    | succ k ih =>
      intro j hj
      obtain ⟨h1, h2⟩ := ih j hj
      have e : (τ p b ^ (k + 1)) j = τ p b ((τ p b ^ k) j) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [pow_succ', Equiv.Perm.mul_apply, h1, hstep p b _ h2, e]
      exact ⟨rfl, (mem_lettersAt w p _).1 (hτmem p b _ ((mem_lettersAt w p _).2 h2))⟩
  have hτsame : ∀ (p : ℕ) (b : Bool) (j j' : Fin w.length), j ∈ lettersAt w p →
      j' ∈ lettersAt w p → (τ p b).SameCycle j j' := by
    intro p b j j' hj hj'
    have h := sameCycle_formPerm ((pairwise_lettersAt w p).imp ne_of_lt) hj hj'
    cases b
    · exact Equiv.Perm.sameCycle_inv.2 h
    · exact h
  -- the position and the side of a dart
  let f : (closureDiagram w).Dart → Fin n × Bool := fun d =>
    (⟨dartPosition w d, dartPosition_lt w d⟩, decide (d.2 = 0 ∨ d.2 = 3))
  have hdart : ∀ d : (closureDiagram w).Dart,
      d = mk d.1 (dartAt w d.1 (dartPosition w d) (decide (d.2 = 0 ∨ d.2 = 3))) := fun d =>
    Prod.ext rfl (dartAt_dartPosition w d).symm
  have hfdart : ∀ (p : ℕ) (b : Bool) (j : Fin w.length) (hj : Touches w p j),
      f (mk j (dartAt w j p b)) = (⟨p, lt_of_touches hj⟩, b) := by
    intro p b j hj
    refine Prod.ext (Fin.ext (dartPosition_dartAt w ((mem_lettersAt w p j).2 hj) b)) ?_
    have h := dartAt_below_iff w j p b
    change decide (dartAt w j p b = 0 ∨ dartAt w j p b = 3) = b
    cases b
    · exact decide_eq_false fun h' => Bool.false_ne_true (h.1 h')
    · exact decide_eq_true (h.2 rfl)
  have htouch : ∀ d : (closureDiagram w).Dart, Touches w (dartPosition w d) d.1 := fun d =>
    (mem_lettersAt w _ _).1 (mem_lettersAt_dartPosition w d)
  have hf : ∀ d, f (φ d) = f d := by
    intro d
    have h1 : f (φ d) = f d := by
      rw [hdart d, hstep _ _ _ (htouch d), hfdart _ _ _ (htouch d), hfdart]
      exact (mem_lettersAt w _ _).1 (hτmem _ _ _ (mem_lettersAt_dartPosition w d))
    exact h1
  have hsep : ∀ d d', f d = f d' → φ.SameCycle d d' := by
    intro d d' h
    have hp : dartPosition w d = dartPosition w d' := congrArg (fun x => (x.1 : ℕ)) h
    have hb : decide (d.2 = 0 ∨ d.2 = 3) = decide (d'.2 = 0 ∨ d'.2 = 3) := congrArg Prod.snd h
    have hj' : d'.1 ∈ lettersAt w (dartPosition w d) := by
      rw [hp]
      exact mem_lettersAt_dartPosition w d'
    obtain ⟨k, hk⟩ := (hτsame _ (decide (d.2 = 0 ∨ d.2 = 3)) _ _
      (mem_lettersAt_dartPosition w d) hj').exists_nat_pow_eq
    refine ⟨k, ?_⟩
    have h2 := (hpow _ (decide (d.2 = 0 ∨ d.2 = 3)) k _ (htouch d)).1
    rw [hk, hp, hb, ← hdart d'] at h2
    rw [zpow_natCast]
    exact (congrArg (φ ^ k) (hdart d)).trans (by rw [hp, hb]; exact h2)
  rw [Diagram.numCycles_eq_card_range φ f hf hsep, Nat.card_coe_set_eq]
  have hrange : Set.range f =
      ↑((Finset.univ.filter fun p : Fin n => ∃ j, Touches w p j) ×ˢ
        (Finset.univ : Finset Bool)) := by
    ext ⟨q, b⟩
    simp only [Set.mem_range, Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
      Finset.coe_univ, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    constructor
    · rintro ⟨d, hd⟩
      have hq : dartPosition w d = q := congrArg (fun x => (x.1 : ℕ)) hd
      exact ⟨d.1, hq ▸ htouch d⟩
    · rintro ⟨j, hj⟩
      exact ⟨mk j (dartAt w j q b), hfdart _ _ _ hj⟩
  rw [hrange, Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    mul_comm]

/-- **The Seifert circles of a closed braid diagram are its strands.**  The oriented smoothing of
the closure diagram of a braid word on `n` strands, which gives the `B`-smoothing exactly to the
crossings of the inverses of generators, has `n` circles. -/
theorem numCircles_closureDiagram_not (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).numCircles (fun j => !(w.get j).2) = n := by
  classical
  unfold Diagram.PD.numCircles
  rw [numCycles_smoothPerm_closureDiagram, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hloops : (closureDiagram w).loops =
      (Finset.univ.filter fun p : Fin n => ¬ ∃ j, Touches w p j).card := by
    change (Finset.univ.filter fun p : Fin n =>
      ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card = _
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    constructor
    · intro h j hj
      have h' := h _ (List.get_mem w j)
      rcases hj with hj | hj
      · exact h'.1 hj
      · exact h'.2 hj
    · intro h a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
      exact ⟨fun h1 => h j (Or.inl h1), fun h2 => h j (Or.inr h2)⟩
  rw [hloops, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- The state without `B`-smoothings of the closure diagram of a positive braid word on `n`
strands has `n` circles. -/
theorem numCircles_closureDiagram_of_forall_eq_true {w : List (Fin (n - 1) × Bool)}
    (hw : ∀ a ∈ w, a.2 = true) : (closureDiagram w).numCircles (fun _ => false) = n := by
  have h : (fun j : Fin w.length => !(w.get j).2) = fun _ => false := by
    funext j
    rw [hw _ (List.get_mem w j)]
    rfl
  exact (congrArg (closureDiagram w).numCircles h.symm).trans (numCircles_closureDiagram_not w)

end Braid
