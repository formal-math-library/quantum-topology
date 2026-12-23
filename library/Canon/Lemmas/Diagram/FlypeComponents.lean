/-
Flypes keep the number of components of a diagram.
-/
import Canon.Diagram.Flype
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.FlypeLabels
import Canon.Lemmas.Diagram.FlypePieces
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Perm.FirstReturn

/-!
# Flypes keep the number of components of a diagram

A flype of a diagram on the sphere does not change the number of components of the link that the
diagram draws.

## Main results

* `Diagram.numCycles_eq_of_first_return`: a permutation has as many cycles as a first-return map
  of it to a set that meets all of its cycles.
* `Diagram.PD.IsFlypeVia.numComponents_eq`, `Diagram.PD.IsFlypeAcross.numComponents_eq`,
  `Diagram.PD.IsFlypeAcrossLoop.numComponents_eq`: the flyped diagram has as many components as
  the diagram.

## The proof

The components that pass a crossing are the cycles of the strand permutation, which follows an arc
and then goes straight across the crossing at its end; each component is followed in its two
directions.  Put the new crossing of the flype on the two points where the curve crosses the
diagram, and keep the old crossing `c`.  In this picture with one crossing more, the strands are
the strands of the diagram, which run straight across the new crossing; and they are the strands
of the flyped diagram, which run straight across the old crossing.  In both cases the strand
permutation of the smaller diagram is the first-return map of the strand permutation of the
picture.  Turning the second tangle over renames the darts and does not change the strands.

Every strand of the picture passes a dart of the flyped diagram, unless all arcs of the picture from
`c` lead back to `c`.  An arc that joins two opposite darts of `c` would be a strand of the picture
through darts of `c` only; a checkerboard colouring of the faces shows that a diagram on the sphere
has no such arc.  If the curve crosses the piece of `c`, it leaves the corner of `c` across an arc,
and so some arc leads from `c` to another place.  If the curve meets that piece in `c` only and the
piece has no other crossing, its strand is lost: it is the new component without crossings of the
flyped diagram.  In the same way the component without crossings on which a new crossing is put
becomes a strand of the picture.
-/

namespace Diagram

open Equiv

/-- If `f` is a first-return map of `g` along the injection `Ψ`, then `g` has the cycles of `f` and
besides them those that do not meet the image of `Ψ`. -/
theorem numCycles_eq_add_of_first_return {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
    [DecidableEq X] (f : Perm G) (g : Perm X) (Ψ : G → X) (hΨ : Function.Injective Ψ)
    (hfr : ∀ x, ∃ n : ℕ, 0 < n ∧ (g ^ n) (Ψ x) = Ψ (f x) ∧
      ∀ i : ℕ, 0 < i → i < n → (g ^ i) (Ψ x) ∉ Set.range Ψ) :
    numCycles g = numCycles f + Nat.card
      {q : Quotient (Perm.SameCycle.setoid g) // ∀ y, q ≠ Quotient.mk _ (Ψ y)} := by
  rw [numCycles_eq_natCard_sameCycle, numCycles_eq_natCard_sameCycle]
  have hstep : ∀ x : G, g.SameCycle (Ψ x) (Ψ (f x)) := by
    intro x
    obtain ⟨n, -, hn, -⟩ := hfr x
    exact ⟨n, by rw [zpow_natCast, hn]⟩
  have hpow : ∀ (k : ℕ) (x : G), g.SameCycle (Ψ x) (Ψ ((f ^ k) x)) := by
    intro k
    induction k with
    | zero => intro x; exact Perm.SameCycle.refl _ _
    | succ k ih =>
      intro x
      rw [pow_succ', Perm.mul_apply]
      exact (ih x).trans (hstep _)
  have h : ∀ a b : G, (Perm.SameCycle.setoid f) a b ↔ (Perm.SameCycle.setoid g) (Ψ a) (Ψ b) := by
    intro a b
    constructor
    · intro hab
      obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq hab
      rw [← hk]
      exact hpow k a
    · exact Perm.sameCycle_of_first_return f g Ψ hΨ hfr a b
  exact Setoid.card_quotient_eq_add_card_not_range _ _ Ψ h

/-- If `f` is a first-return map of `g` along the injection `Ψ`, and every cycle of `g` meets the
image of `Ψ`, then `g` and `f` have the same number of cycles. -/
theorem numCycles_eq_of_first_return {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
    [DecidableEq X] (f : Perm G) (g : Perm X) (Ψ : G → X) (hΨ : Function.Injective Ψ)
    (hfr : ∀ x, ∃ n : ℕ, 0 < n ∧ (g ^ n) (Ψ x) = Ψ (f x) ∧
      ∀ i : ℕ, 0 < i → i < n → (g ^ i) (Ψ x) ∉ Set.range Ψ)
    (hall : ∀ u : X, ∃ x : G, g.SameCycle u (Ψ x)) : numCycles g = numCycles f := by
  rw [numCycles_eq_add_of_first_return f g Ψ hΨ hfr]
  have hempty :
      IsEmpty {q : Quotient (Perm.SameCycle.setoid g) // ∀ y, q ≠ Quotient.mk _ (Ψ y)} := by
    refine ⟨fun ⟨q, hq⟩ => ?_⟩
    induction q using Quotient.inductionOn with
    | _ u =>
      obtain ⟨x, hx⟩ := hall u
      exact hq x (Quotient.sound hx)
  rw [@Nat.card_of_isEmpty _ hempty, add_zero]

/-- If `f` is a first-return map of `g` along the injection `Ψ`, and the only points of `X` that lie
on no cycle of `g` through the image of `Ψ` are four points `Φ a`, where `g` takes `Φ a` to
`Φ (s - a)` for an odd `s`, then `g` has two cycles more than `f`. -/
theorem numCycles_eq_add_two_of_first_return {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
    [DecidableEq X] (f : Perm G) (g : Perm X) (Ψ : G → X) (hΨ : Function.Injective Ψ)
    (hfr : ∀ x, ∃ n : ℕ, 0 < n ∧ (g ^ n) (Ψ x) = Ψ (f x) ∧
      ∀ i : ℕ, 0 < i → i < n → (g ^ i) (Ψ x) ∉ Set.range Ψ)
    (Φ : ZMod 4 → X) (hΦ : Function.Injective Φ) {s : ZMod 4} (hs : s = 1 ∨ s = 3)
    (hg : ∀ a, g (Φ a) = Φ (s - a)) (hmiss : ∀ a y, Φ a ≠ Ψ y)
    (hall : ∀ u : X, (∃ a, u = Φ a) ∨ ∃ x : G, g.SameCycle u (Ψ x)) :
    numCycles g = numCycles f + 2 := by
  rw [numCycles_eq_add_of_first_return f g Ψ hΨ hfr]
  congr 1
  have hpow : ∀ (n : ℕ) (a : ZMod 4), (g ^ n) (Φ a) = Φ a ∨ (g ^ n) (Φ a) = Φ (s - a) := by
    intro n a
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h, hg])
      · exact Or.inl (by rw [h, hg, sub_sub_cancel])
  have hcyc : ∀ (a : ZMod 4) (u : X), g.SameCycle (Φ a) u → u = Φ a ∨ u = Φ (s - a) := by
    intro a u h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact hpow n a
  have hout : ∀ a, ∀ y, (Quotient.mk (Perm.SameCycle.setoid g) (Φ a)) ≠ Quotient.mk _ (Ψ y) := by
    intro a y h
    rcases hcyc a _ (Quotient.exact h) with h | h
    · exact hmiss _ _ h.symm
    · exact hmiss _ _ h.symm
  refine Nat.card_eq_two_iff.2 ⟨⟨_, hout 0⟩, ⟨_, hout 2⟩, fun h => ?_, ?_⟩
  · have k : ∀ s : ZMod 4, (s = 1 ∨ s = 3) → (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ s - 0 := by decide
    rcases hcyc 0 _ (Quotient.exact (congrArg Subtype.val h)) with h | h
    · exact (k s hs).1 (hΦ h)
    · exact (k s hs).2 (hΦ h)
  · refine Set.eq_univ_of_forall fun ⟨q, hq⟩ => ?_
    induction q using Quotient.inductionOn with
    | _ u =>
      rcases hall u with ⟨a, rfl⟩ | ⟨x, hx⟩
      · have k : ∀ s a : ZMod 4, (s = 1 ∨ s = 3) → a = 0 ∨ a = s - 0 ∨ a = 2 ∨ a = s - 2 := by
          decide
        have hstep : ∀ b : ZMod 4, g.SameCycle (Φ (s - b)) (Φ b) := fun b =>
          ⟨1, by rw [zpow_one, hg, sub_sub_cancel]⟩
        rcases k s a hs with h | h | h | h
        · exact Or.inl (Subtype.ext (congrArg (fun b => Quotient.mk _ (Φ b)) h))
        · exact Or.inl (Subtype.ext (Quotient.sound (by rw [h]; exact hstep 0)))
        · exact Or.inr (Subtype.ext (congrArg (fun b => Quotient.mk _ (Φ b)) h))
        · exact Or.inr (Subtype.ext (Quotient.sound (by rw [h]; exact hstep 2)))
      · exact absurd (Quotient.sound hx) (hq x)

namespace PD

section

variable (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) (b : Bool)

private theorem zmod4_cases (j a : ZMod 4) : a = j ∨ a = j + 1 ∨ a = j + 2 ∨ a = j + 3 := by
  revert j a; decide

private theorem zmod4_facts (j : ZMod 4) : j + 3 ≠ j ∧ j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 3 ≠ j + 1 ∧
    j + 3 ≠ j + 2 ∧ j + 2 ≠ j + 1 ∧ j + 3 + 2 = j + 1 ∧ j + 1 + 2 = j + 3 ∧ j + 2 + 2 = j := by
  revert j; decide

private theorem edge_ne_edge {d x : D.Dart} (h : d ≠ x) : D.edge d ≠ D.edge x := fun h' =>
  h (D.edge_edge d ▸ D.edge_edge x ▸ congrArg D.edge h')

private theorem edge_ne_of_ne_edge {d x : D.Dart} (h : d ≠ D.edge x) : D.edge d ≠ x := fun h' =>
  h (by rw [← h', D.edge_edge])

/-- Passing straight across a crossing, on the darts of the diagram and of the new crossing. -/
private def tokOpp : D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4
  | Sum.inl d => Sum.inl (D.opp d)
  | Sum.inr a => Sum.inr (a + 2)

private theorem tokOpp_involutive : Function.Involutive (tokOpp D) := by
  have k : ∀ a : ZMod 4, a + 2 + 2 = a := by decide
  rintro (d | a)
  · simp [tokOpp, D.opp_opp]
  · simp [tokOpp, k]

/-- The strands of a picture with one crossing more, whose arcs are given by the involution `ins`:
along an arc, then straight across the crossing. -/
private def tokStrand {ins : D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4} (inv : Function.Involutive ins) :
    Perm (D.Dart ⊕ ZMod 4) :=
  (tokOpp_involutive D).toPerm * inv.toPerm

/-- The strands of the diagram with the new crossing put on the two points. -/
private abbrev insStrand (h : y₂ ≠ y₁) : Perm (D.Dart ⊕ ZMod 4) :=
  tokStrand D (D.flypeInsert_flypeInsert j h b)

/-- Followed from a dart of the diagram, the strands of the diagram with the new crossing put in
come back to the darts of the diagram as the strands of the diagram do. -/
private theorem tokStrand_first_return_inl (h : y₂ ≠ y₁) (d : D.Dart) :
    ∃ n : ℕ, 0 < n ∧ (insStrand D j y₁ y₂ b h ^ n) (Sum.inl d) =
        Sum.inl ((D.oppPerm * D.edgePerm) d) ∧
      ∀ i : ℕ, 0 < i → i < n →
        (insStrand D j y₁ y₂ b h ^ i) (Sum.inl d) ∉
          Set.range (Sum.inl : D.Dart → D.Dart ⊕ ZMod 4) := by
  have e1 : D.edge y₁ ≠ y₁ := D.edge_ne y₁
  have e2 : D.edge y₂ ≠ y₂ := D.edge_ne y₂
  have hee : D.edge y₂ ≠ D.edge y₁ := edge_ne_edge D h
  obtain ⟨k1, k2, k3, k4, k5, k6, z1, z2, z3⟩ := zmod4_facts j
  have hf : (D.oppPerm * D.edgePerm) d = D.opp (D.edge d) := rfl
  rw [hf]
  have p2 : ∀ t, (insStrand D j y₁ y₂ b h ^ 2) t =
      tokOpp D (D.flypeInsert j y₁ y₂ b (tokOpp D (D.flypeInsert j y₁ y₂ b t))) := fun t => rfl
  have p3 : ∀ t, (insStrand D j y₁ y₂ b h ^ 3) t =
      tokOpp D (D.flypeInsert j y₁ y₂ b (tokOpp D (D.flypeInsert j y₁ y₂ b
        (tokOpp D (D.flypeInsert j y₁ y₂ b t))))) := fun t => rfl
  have p1 : ∀ t, (insStrand D j y₁ y₂ b h ^ 1) t = tokOpp D (D.flypeInsert j y₁ y₂ b t) :=
    fun t => rfl
  by_cases hs : y₂ = D.edge y₁
  · subst hs
    by_cases h1 : d = y₁
    · subst h1
      refine ⟨3, by norm_num, ?_, ?_⟩
      · rw [p3]
        cases b <;> simp [flypeInsert, tokOpp, k1.symm, k2, k2.symm, k3.symm, k4.symm, k6.symm, z1,
          z3]
      · intro i hi hi3
        interval_cases i
        · rw [p1]
          cases b <;> simp [flypeInsert, tokOpp]
        · rw [p2]
          cases b <;> simp [flypeInsert, tokOpp, k2, k2.symm, k3.symm, k4.symm, z1, z3]
    · by_cases h2 : d = D.edge y₁
      · subst h2
        refine ⟨3, by norm_num, ?_, ?_⟩
        · rw [p3]
          cases b <;> simp [flypeInsert, tokOpp, k1, k3, k4, k5, k5.symm, k6, z2, e1, D.edge_edge]
        · intro i hi hi3
          interval_cases i
          · rw [p1]
            cases b <;> simp [flypeInsert, tokOpp, e1]
          · rw [p2]
            cases b <;> simp [flypeInsert, tokOpp, k1, k3, k4, k5, k5.symm, k6, z2, e1]
      · refine ⟨1, by norm_num, ?_, fun i hi hi1 => by omega⟩
        rw [p1]
        simp [flypeInsert, tokOpp, h1, h2]
  · have hs' : D.edge y₂ ≠ y₁ := edge_ne_of_ne_edge D hs
    by_cases h1 : d = y₁
    · subst h1
      refine ⟨2, by norm_num, ?_, ?_⟩
      · rw [p2]
        simp [flypeInsert, tokOpp, hs, k4.symm, z1]
      · intro i hi hi2
        interval_cases i
        rw [p1]
        simp [flypeInsert, tokOpp, hs]
    · by_cases h2 : d = D.edge y₁
      · subst h2
        refine ⟨2, by norm_num, ?_, ?_⟩
        · rw [p2]
          simp [flypeInsert, tokOpp, hs, e1, z2, D.edge_edge]
        · intro i hi hi2
          interval_cases i
          rw [p1]
          simp [flypeInsert, tokOpp, hs, e1]
      · by_cases h3 : d = y₂
        · subst h3
          refine ⟨2, by norm_num, ?_, ?_⟩
          · rw [p2]
            simp [flypeInsert, tokOpp, hs, h, k3, k5.symm, k6]
          · intro i hi hi2
            interval_cases i
            rw [p1]
            simp [flypeInsert, tokOpp, hs, h]
        · by_cases h4 : d = D.edge y₂
          · subst h4
            refine ⟨2, by norm_num, ?_, ?_⟩
            · rw [p2]
              simp [flypeInsert, tokOpp, hs, hs', hee, e2, z3, k1.symm, k2.symm, D.edge_edge]
            · intro i hi hi2
              interval_cases i
              rw [p1]
              simp [flypeInsert, tokOpp, hs, hs', hee, e2]
          · refine ⟨1, by norm_num, ?_, fun i hi hi1 => by omega⟩
            rw [p1]
            simp [flypeInsert, tokOpp, hs, h1, h2, h3, h4]

/-- Every strand of the diagram with the new crossing put in passes a dart of the diagram. -/
private theorem tokStrand_sameCycle_inl (h : y₂ ≠ y₁) (t : D.Dart ⊕ ZMod 4) :
    ∃ d : D.Dart, (insStrand D j y₁ y₂ b h).SameCycle t (Sum.inl d) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, z1, z2, z3⟩ := zmod4_facts j
  have e1 : D.edge y₁ ≠ y₁ := D.edge_ne y₁
  have p2 : ∀ t, (insStrand D j y₁ y₂ b h ^ 2) t =
      tokOpp D (D.flypeInsert j y₁ y₂ b (tokOpp D (D.flypeInsert j y₁ y₂ b t))) := fun t => rfl
  have p1 : ∀ t, (insStrand D j y₁ y₂ b h ^ 1) t = tokOpp D (D.flypeInsert j y₁ y₂ b t) :=
    fun t => rfl
  have key : ∀ (n : ℕ) (d : D.Dart), (insStrand D j y₁ y₂ b h ^ n) t = Sum.inl d →
      ∃ d : D.Dart, (insStrand D j y₁ y₂ b h).SameCycle t (Sum.inl d) := fun n d hn =>
    ⟨d, n, by rw [zpow_natCast, hn]⟩
  rcases t with d | a
  · exact ⟨d, Perm.SameCycle.refl _ _⟩
  · by_cases hs : y₂ = D.edge y₁
    · subst hs
      rcases zmod4_cases j a with rfl | rfl | rfl | rfl
      · cases b
        · exact key 2 _ (by
            rw [p2]
            simp [flypeInsert, tokOpp, k2.symm, k3.symm, k6.symm, z1]; rfl)
        · exact key 1 _ (by rw [p1]; simp [flypeInsert, tokOpp, k1.symm]; rfl)
      · cases b
        · exact key 1 _ (by rw [p1]; simp [flypeInsert, tokOpp, k6.symm]; rfl)
        · exact key 2 _ (by
            rw [p2]
            simp [flypeInsert, tokOpp, k1.symm, k2, k4.symm, z3]; rfl)
      · cases b
        · exact key 1 _ (by rw [p1]; simp [flypeInsert, tokOpp]; rfl)
        · exact key 2 _ (by
            rw [p2]
            simp [flypeInsert, tokOpp, k3, k5.symm, k6, z2]; rfl)
      · cases b
        · exact key 2 _ (by
            rw [p2]
            simp [flypeInsert, tokOpp, k1, k4, k5]; rfl)
        · exact key 1 _ (by rw [p1]; simp [flypeInsert, tokOpp]; rfl)
    · have hinl : ∃ d, D.flypeInsert j y₁ y₂ b (Sum.inr a) = Sum.inl d := by
        simp only [flypeInsert, hs, if_false]
        split_ifs <;> exact ⟨_, rfl⟩
      obtain ⟨d, hd⟩ := hinl
      exact key 1 (D.opp d) (by rw [p1, hd]; rfl)

/-- Putting the new crossing on the two points does not change the number of strands. -/
private theorem numCycles_tokStrand (h : y₂ ≠ y₁) :
    numCycles (insStrand D j y₁ y₂ b h) = numCycles (D.oppPerm * D.edgePerm) :=
  numCycles_eq_of_first_return _ _ Sum.inl Sum.inl_injective
    (tokStrand_first_return_inl D j y₁ y₂ b h) (tokStrand_sameCycle_inl D j y₁ y₂ b h)

/-- The name of a dart of the flyped diagram among the darts of the diagram and of the new
crossing: the new crossing takes the name `c`. -/
private def tokName (d : D.Dart) : D.Dart ⊕ ZMod 4 :=
  if d.1 = c then Sum.inr d.2 else Sum.inl d

/-- A dart of the crossing `c` of the diagram, which the flype takes out. -/
private def IsOld (t : D.Dart ⊕ ZMod 4) : Prop := ∃ x : D.Dart, x.1 = c ∧ t = Sum.inl x

private theorem tokName_injective : Function.Injective (tokName D c) := by
  intro d d' h
  unfold tokName at h
  by_cases h1 : d.1 = c <;> by_cases h2 : d'.1 = c
  · rw [if_pos h1, if_pos h2] at h
    exact Prod.ext (h1.trans h2.symm) (Sum.inr_injective h)
  · rw [if_pos h1, if_neg h2] at h
    exact absurd h Sum.inr_ne_inl
  · rw [if_neg h1, if_pos h2] at h
    exact absurd h Sum.inl_ne_inr
  · rw [if_neg h1, if_neg h2] at h
    exact Sum.inl_injective h

private theorem mem_range_tokName (t : D.Dart ⊕ ZMod 4) :
    t ∈ Set.range (tokName D c) ↔ ¬ IsOld D c t := by
  constructor
  · rintro ⟨d, rfl⟩ ⟨x, hx, h⟩
    unfold tokName at h
    by_cases h1 : d.1 = c
    · rw [if_pos h1] at h
      exact Sum.inr_ne_inl h
    · rw [if_neg h1] at h
      exact h1 (Sum.inl_injective h ▸ hx)
  · intro h
    rcases t with x | a
    · refine ⟨x, ?_⟩
      have hx : x.1 ≠ c := fun hx => h ⟨x, hx, rfl⟩
      simp [tokName, hx]
    · exact ⟨(c, a), by simp [tokName]⟩

private theorem tokName_opp (d : D.Dart) : tokName D c (D.opp d) = tokOpp D (tokName D c d) := by
  obtain ⟨x, i⟩ := d
  by_cases hx : x = c
  · simp [tokName, tokOpp, opp, hx]
  · simp [tokName, tokOpp, opp, hx]

private theorem tokName_elim {t : D.Dart ⊕ ZMod 4} (ht : ¬ IsOld D c t) :
    tokName D c (Sum.elim id (fun a => (c, a)) t) = t := by
  rcases t with x | a
  · have hx : x.1 ≠ c := fun hx => ht ⟨x, hx, rfl⟩
    simp [tokName, hx]
  · simp [tokName]

private theorem isOld_tokOpp (t : D.Dart ⊕ ZMod 4) : IsOld D c (tokOpp D t) ↔ IsOld D c t := by
  rcases t with x | a
  · constructor
    · rintro ⟨x', hx', h⟩
      exact ⟨x, by rw [← hx', ← Sum.inl_injective h]; rfl, rfl⟩
    · rintro ⟨x', hx', h⟩
      exact ⟨D.opp x, by rw [← hx', Sum.inl_injective h]; rfl, rfl⟩
  · constructor <;> rintro ⟨x', -, h⟩ <;> exact absurd h Sum.inr_ne_inl

private theorem isOld_inl_opp {x : D.Dart} (hx : x.1 = c) : IsOld D c (Sum.inl (D.opp x)) :=
  ⟨D.opp x, hx, rfl⟩

private theorem not_mem_range_of_isOld {t : D.Dart ⊕ ZMod 4} (ht : IsOld D c t) :
    t ∉ Set.range (tokName D c) := fun h => (mem_range_tokName D c t).1 h ht

/-- In a picture with the arcs `ins`, a path that arrives at a dart of the crossing `c` goes
straight across `c` and on along the arc that leaves there. -/
private def tokThrough (ins : D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4) :
    D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4
  | Sum.inl d => if d.1 = c then ins (Sum.inl (D.opp d)) else Sum.inl d
  | Sum.inr a => Sum.inr a

/-- The arcs that are left of the picture with the arcs `ins` when the crossing `c` is removed, its
two strands running straight across, and the new crossing takes the name `c`. -/
private def tokEdge (ins : D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4) (d : D.Dart) : D.Dart :=
  Sum.elim id (fun a => (c, a))
    (tokThrough D c ins (tokThrough D c ins (ins (tokName D c d))))

section

variable {ins : D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4}

private theorem tokThrough_of_not_isOld {t : D.Dart ⊕ ZMod 4} (ht : ¬ IsOld D c t) :
    tokThrough D c ins t = t := by
  rcases t with x | a
  · have hx : x.1 ≠ c := fun hx => ht ⟨x, hx, rfl⟩
    simp [tokThrough, hx]
  · rfl

private theorem tokThrough_inl_of_eq {x : D.Dart} (hx : x.1 = c) :
    tokThrough D c ins (Sum.inl x) = ins (Sum.inl (D.opp x)) := by
  simp [tokThrough, hx]

/-- A path that comes to the crossing `c`, goes straight across it and comes back to it, and
goes straight across it again, then leaves it. -/
private theorem not_isOld_third (inv : Function.Involutive ins)
    (hne : ∀ d, ins (Sum.inl d) ≠ Sum.inl d) {d x₀ x₁ : D.Dart} (hx₀ : x₀.1 = c)
    (hx₁ : x₁.1 = c) (h0 : ins (tokName D c d) = Sum.inl x₀)
    (h1 : ins (Sum.inl (D.opp x₀)) = Sum.inl x₁) :
    ¬ IsOld D c (ins (Sum.inl (D.opp x₁))) := by
  rintro ⟨x₂, hx₂, h2⟩
  have i0 : ins (Sum.inl x₀) = tokName D c d := by rw [← h0, inv]
  have i1 : ins (Sum.inl x₁) = Sum.inl (D.opp x₀) := by rw [← h1, inv]
  have i2 : ins (Sum.inl x₂) = Sum.inl (D.opp x₁) := by rw [← h2, inv]
  have n0 : ¬ IsOld D c (ins (Sum.inl x₀)) := by
    rw [i0, ← mem_range_tokName]
    exact ⟨d, rfl⟩
  obtain ⟨c₀, a₀⟩ := x₀
  obtain ⟨c₁, a₁⟩ := x₁
  obtain ⟨c₂, a₂⟩ := x₂
  obtain rfl : c = c₀ := hx₀.symm
  obtain rfl : c = c₁ := hx₁.symm
  obtain rfl : c = c₂ := hx₂.symm
  have hA : a₁ ≠ a₀ := by
    rintro rfl
    exact n0 (i1 ▸ ⟨D.opp (c, a₁), rfl, rfl⟩)
  have hB : a₁ ≠ a₀ + 2 := by
    rintro rfl
    exact hne _ h1
  have hcases : ∀ a₀ a₁ a₂ : ZMod 4, a₁ ≠ a₀ → a₁ ≠ a₀ + 2 →
      a₂ = a₀ ∨ a₂ = a₀ + 2 ∨ a₂ = a₁ ∨ a₂ = a₁ + 2 := by decide
  have h2ne : ∀ a : ZMod 4, a + 2 ≠ a := by decide
  rcases hcases a₀ a₁ a₂ hA hB with rfl | rfl | rfl | rfl
  · exact n0 (i2 ▸ ⟨D.opp (c, a₁), rfl, rfl⟩)
  · have := h1.symm.trans i2
    exact h2ne a₁ (congrArg Prod.snd (Sum.inl_injective this)).symm
  · have := i1.symm.trans i2
    have h3 : a₀ + 2 = a₂ + 2 := congrArg Prod.snd (Sum.inl_injective this)
    exact hA (add_right_cancel h3).symm
  · exact hne _ h2

/-- Followed from a dart of the flyped diagram, the strands of the picture come back to the darts
of the flyped diagram as the strands of the flyped diagram do. -/
private theorem tokStrand_first_return_tokName (inv : Function.Involutive ins)
    (hne : ∀ d, ins (Sum.inl d) ≠ Sum.inl d) (d : D.Dart) :
    ∃ n : ℕ, 0 < n ∧ (tokStrand D inv ^ n) (tokName D c d) =
        tokName D c (D.opp (tokEdge D c ins d)) ∧
      ∀ i : ℕ, 0 < i → i < n → (tokStrand D inv ^ i) (tokName D c d) ∉ Set.range (tokName D c) := by
  have p1 : ∀ t, (tokStrand D inv ^ 1) t = tokOpp D (ins t) := fun t => rfl
  have p2 : ∀ t, (tokStrand D inv ^ 2) t = tokOpp D (ins (tokOpp D (ins t))) := fun t => rfl
  have p3 : ∀ t, (tokStrand D inv ^ 3) t =
      tokOpp D (ins (tokOpp D (ins (tokOpp D (ins t))))) := fun t => rfl
  rw [tokEdge, tokName_opp]
  by_cases h0 : IsOld D c (ins (tokName D c d))
  · obtain ⟨x₀, hx₀, e0⟩ := h0
    by_cases h1 : IsOld D c (ins (Sum.inl (D.opp x₀)))
    · obtain ⟨x₁, hx₁, e1⟩ := h1
      have h2 := not_isOld_third D c inv hne hx₀ hx₁ e0 e1
      refine ⟨3, by norm_num, ?_, ?_⟩
      · rw [p3, e0, tokThrough_inl_of_eq D c hx₀, e1, tokThrough_inl_of_eq D c hx₁,
          tokName_elim D c h2]
        change tokOpp D (ins (tokOpp D (ins (Sum.inl (D.opp x₀))))) = _
        rw [e1]
        rfl
      · intro i hi hi3
        interval_cases i
        · rw [p1, e0]
          exact not_mem_range_of_isOld D c (isOld_inl_opp D c hx₀)
        · rw [p2, e0]
          change tokOpp D (ins (Sum.inl (D.opp x₀))) ∉ _
          rw [e1]
          exact not_mem_range_of_isOld D c (isOld_inl_opp D c hx₁)
    · refine ⟨2, by norm_num, ?_, ?_⟩
      · rw [p2, e0, tokThrough_inl_of_eq D c hx₀, tokThrough_of_not_isOld D c h1,
          tokName_elim D c h1]
        rfl
      · intro i hi hi2
        interval_cases i
        rw [p1, e0]
        exact not_mem_range_of_isOld D c (isOld_inl_opp D c hx₀)
  · refine ⟨1, by norm_num, ?_, fun i hi hi1 => by omega⟩
    rw [p1, tokThrough_of_not_isOld D c h0, tokThrough_of_not_isOld D c h0, tokName_elim D c h0]

/-- The arcs that join the darts of `c` to each other, when they join all four of them and no two
opposite ones. -/
private theorem exists_ins_eq_sub (inv : Function.Involutive ins)
    (hne : ∀ d, ins (Sum.inl d) ≠ Sum.inl d)
    (hopp : ∀ a, ins (Sum.inl (c, a)) ≠ Sum.inl (c, a + 2))
    (hc : ∀ a : ZMod 4, ∃ x : D.Dart, x.1 = c ∧ ins (Sum.inl (c, a)) = Sum.inl x) :
    ∃ t : ZMod 4, (t = 1 ∨ t = 3) ∧ ∀ a, ins (Sum.inl (c, a)) = Sum.inl (c, t - a) := by
  have hc' : ∀ a : ZMod 4, ∃ a', ins (Sum.inl (c, a)) = Sum.inl (c, a') := fun a => by
    obtain ⟨⟨x, a'⟩, hx, h⟩ := hc a
    exact ⟨a', by rw [h]; exact congrArg Sum.inl (Prod.ext hx rfl)⟩
  choose π hπ using hc'
  have h1 : ∀ a, π a ≠ a := fun a h => hne (c, a) (by rw [hπ, h])
  have h2 : ∀ a, π a ≠ a + 2 := fun a h => hopp a (by rw [hπ, h])
  have h3 : ∀ a, π (π a) = a := fun a => by
    have := inv (Sum.inl (c, a))
    rw [hπ, hπ] at this
    exact congrArg Prod.snd (Sum.inl_injective this)
  have key : ∀ p : ZMod 4 → ZMod 4, (∀ a, p a ≠ a) → (∀ a, p a ≠ a + 2) → (∀ a, p (p a) = a) →
      ∃ t : ZMod 4, (t = 1 ∨ t = 3) ∧ ∀ a, p a = t - a := by decide +kernel
  obtain ⟨t, ht, h⟩ := key π h1 h2 h3
  exact ⟨t, ht, fun a => by rw [hπ, h]⟩

/-- If the arcs join the four darts of `c` to each other, the picture has two strands more than the
flyped diagram: the closed strand through `c` in its two directions. -/
private theorem numCycles_tokStrand_of_closed (inv : Function.Involutive ins)
    (hne : ∀ d, ins (Sum.inl d) ≠ Sum.inl d)
    (hopp : ∀ a, ins (Sum.inl (c, a)) ≠ Sum.inl (c, a + 2))
    (hc : ∀ a : ZMod 4, ∃ x : D.Dart, x.1 = c ∧ ins (Sum.inl (c, a)) = Sum.inl x) (σ : Perm D.Dart)
    (hσ : ∀ d, σ d = D.opp (tokEdge D c ins d)) :
    numCycles (tokStrand D inv) = numCycles σ + 2 := by
  obtain ⟨t, ht, h⟩ := exists_ins_eq_sub D c inv hne hopp hc
  have k : ∀ t : ZMod 4, (t = 1 ∨ t = 3) → t + 2 = 1 ∨ t + 2 = 3 := by decide
  refine numCycles_eq_add_two_of_first_return σ _ (tokName D c) (tokName_injective D c)
    (fun d => ?_) (fun a => Sum.inl (c, a)) (fun a a' h => by simpa using h) (k t ht) (fun a => ?_)
    (fun a y h => ?_) fun u => ?_
  · rw [hσ]
    exact tokStrand_first_return_tokName D c inv hne d
  · change tokOpp D (ins (Sum.inl (c, a))) = _
    rw [h]
    exact congrArg Sum.inl (Prod.ext rfl (by change t - a + 2 = t + 2 - a; ring))
  · exact (mem_range_tokName D c _).1 ⟨y, rfl⟩ (h ▸ ⟨(c, a), rfl, rfl⟩)
  · by_cases hu : IsOld D c u
    · obtain ⟨⟨x, a⟩, rfl, rfl⟩ := hu
      exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨_, by rw [tokName_elim D c hu]⟩

/-- Every strand of the picture passes a dart of the flyped diagram, if some arc leads from `c` to
another place: then no strand runs through darts of the crossing `c` only. -/
private theorem tokStrand_sameCycle_tokName (inv : Function.Involutive ins)
    (hne : ∀ d, ins (Sum.inl d) ≠ Sum.inl d)
    (hopp : ∀ a, ins (Sum.inl (c, a)) ≠ Sum.inl (c, a + 2))
    (hc : ¬ ∀ a : ZMod 4, ∃ x : D.Dart, x.1 = c ∧ ins (Sum.inl (c, a)) = Sum.inl x)
    (t : D.Dart ⊕ ZMod 4) : ∃ d : D.Dart, (tokStrand D inv).SameCycle t (tokName D c d) := by
  have key : ∀ (n : ℕ), ¬ IsOld D c ((tokStrand D inv ^ n) t) →
      ∃ d : D.Dart, (tokStrand D inv).SameCycle t (tokName D c d) := fun n hn =>
    ⟨_, n, by rw [zpow_natCast, tokName_elim D c hn]⟩
  by_cases ht : IsOld D c t
  · obtain ⟨x, hx, rfl⟩ := ht
    by_cases h0 : IsOld D c (ins (Sum.inl x))
    · obtain ⟨x₁, hx₁, e0⟩ := h0
      by_cases h1 : IsOld D c (ins (Sum.inl (D.opp x₁)))
      · refine absurd ?_ hc
        obtain ⟨x₂, hx₂, e1⟩ := h1
        -- all four darts of `c` are joined to darts of `c`
        have i0 : ins (Sum.inl x₁) = Sum.inl x := by rw [← e0, inv]
        have i1 : ins (Sum.inl x₂) = Sum.inl (D.opp x₁) := by rw [← e1, inv]
        obtain ⟨c₀, a₀⟩ := x
        obtain ⟨c₁, a₁⟩ := x₁
        obtain ⟨c₂, a₂⟩ := x₂
        obtain rfl : c = c₀ := hx.symm
        obtain rfl : c = c₁ := hx₁.symm
        obtain rfl : c = c₂ := hx₂.symm
        have hA : a₁ ≠ a₀ := fun h => hne _ (h ▸ e0)
        have hB : a₁ ≠ a₀ + 2 := fun h => hopp _ (h ▸ e0)
        have hC : a₂ ≠ a₁ + 2 := fun h => hne _ (e1.trans (h ▸ rfl))
        have hD : a₂ ≠ a₁ := by
          rintro rfl
          have h4 := congrArg Prod.snd (Sum.inl_injective (i0.symm.trans i1))
          have h2ne : ∀ a a' : ZMod 4, a' ≠ a + 2 → a ≠ a' + 2 := by decide
          exact h2ne _ _ hB h4
        have hE : a₂ ≠ a₀ := by
          rintro rfl
          have h4 := congrArg Prod.snd (Sum.inl_injective (e0.symm.trans i1))
          have h2ne : ∀ a : ZMod 4, a ≠ a + 2 := by decide
          exact h2ne _ h4
        have hcases : ∀ a₀ a₁ a₂ : ZMod 4, a₁ ≠ a₀ → a₁ ≠ a₀ + 2 → a₂ ≠ a₁ + 2 → a₂ ≠ a₁ →
            a₂ ≠ a₀ → ∀ a, a = a₀ ∨ a = a₁ ∨ a = a₁ + 2 ∨ a = a₂ := by decide
        intro a
        rcases hcases a₀ a₁ a₂ hA hB hC hD hE a with rfl | rfl | rfl | rfl
        · exact ⟨_, rfl, e0⟩
        · exact ⟨_, rfl, i0⟩
        · exact ⟨_, rfl, e1⟩
        · exact ⟨_, rfl, i1⟩
      · refine key 2 ?_
        change ¬ IsOld D c (tokOpp D (ins (tokOpp D (ins (Sum.inl x)))))
        rw [e0, isOld_tokOpp]
        exact h1
    · refine key 1 ?_
      change ¬ IsOld D c (tokOpp D (ins (Sum.inl x)))
      rw [isOld_tokOpp]
      exact h0
  · exact key 0 ht

/-- If some arc leads from `c` to another place, the picture has as many strands as the flyped
diagram. -/
private theorem numCycles_tokStrand_of_leave (inv : Function.Involutive ins)
    (hne : ∀ d, ins (Sum.inl d) ≠ Sum.inl d)
    (hopp : ∀ a, ins (Sum.inl (c, a)) ≠ Sum.inl (c, a + 2))
    (hc : ¬ ∀ a : ZMod 4, ∃ x : D.Dart, x.1 = c ∧ ins (Sum.inl (c, a)) = Sum.inl x)
    (σ : Perm D.Dart) (hσ : ∀ d, σ d = D.opp (tokEdge D c ins d)) :
    numCycles (tokStrand D inv) = numCycles σ :=
  numCycles_eq_of_first_return σ _ (tokName D c) (tokName_injective D c) (fun d => by
    rw [hσ]
    exact tokStrand_first_return_tokName D c inv hne d)
    (tokStrand_sameCycle_tokName D c inv hne hopp hc)

end

private theorem tokThrough_flypeInsert (t : D.Dart ⊕ ZMod 4) :
    tokThrough D c (D.flypeInsert j y₁ y₂ b) t = D.flypeThrough c j y₁ y₂ b t := by
  rcases t with d | a <;> rfl

private theorem tokEdge_flypeInsert (d : D.Dart) :
    tokEdge D c (D.flypeInsert j y₁ y₂ b) d = D.flypeEdge c j y₁ y₂ b d := by
  unfold tokEdge flypeEdge
  rw [tokThrough_flypeInsert, tokThrough_flypeInsert]
  rfl

/-- If the arcs that the curve does not cross join all darts of `c` to darts of `c`, the face of the
corner of `c` runs through darts of `c` only, and the curve does not leave it. -/
private theorem not_forall_flypeInsert (hc : (D.rotPerm * D.edgePerm).SameCycle (c, j + 1) y₁) :
    ¬ ∀ a : ZMod 4, ∃ x : D.Dart, x.1 = c ∧
      D.flypeInsert j y₁ y₂ b (Sum.inl (c, a)) = Sum.inl x := by
  intro hP
  have hface : ∀ (n : ℕ) (a : ZMod 4), (((D.rotPerm * D.edgePerm) ^ n) (c, a)).1 = c := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      obtain ⟨x', hx', e'⟩ := hP a
      have g' := (D.flypeInsert_inl_eq_inl j e').2.2.2.2
      rw [pow_succ, Perm.mul_apply]
      have h6 : (D.rotPerm * D.edgePerm) (c, a) = (c, x'.2 + 1) := by
        change D.rot (D.edge (c, a)) = _
        rw [← g']
        exact Prod.ext hx' rfl
      rw [h6]
      exact ih _
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  have hy : y₁.1 = c := by rw [← hn]; exact hface n _
  obtain ⟨a, ha⟩ := D.flypeInsert_inl_of_mem j b (Or.inl rfl : y₁ = y₁ ∨ _)
  obtain ⟨x', -, e'⟩ := hP y₁.2
  have hy' : (c, y₁.2) = y₁ := Prod.ext hy.symm rfl
  rw [hy', ha] at e'
  exact Sum.inr_ne_inl e'

/-- The strands of the flyped diagram, before the second tangle is turned over, are as many as
the strands of the diagram. -/
private theorem numCycles_flypeEdge (h : y₂ ≠ y₁) (hopp : ∀ d, D.edge d ≠ D.opp d)
    (hc : (D.rotPerm * D.edgePerm).SameCycle (c, j + 1) y₁) (σ : Perm D.Dart)
    (hσ : ∀ d, σ d = D.opp (D.flypeEdge c j y₁ y₂ b d)) :
    numCycles σ = numCycles (D.oppPerm * D.edgePerm) := by
  rw [← numCycles_tokStrand D j y₁ y₂ b h]
  exact (numCycles_tokStrand_of_leave D c _ (fun d => D.flypeInsert_ne j y₁ y₂ b _)
    (fun a ha => hopp (c, a) (D.flypeInsert_inl_eq_inl j ha).2.2.2.2.symm)
    (not_forall_flypeInsert D c j y₁ y₂ b hc) σ fun d => by rw [hσ, tokEdge_flypeInsert]).symm

end

/-- The strands of the flyped diagram, followed in the diagram before the second tangle is turned
over: turning it over does not change the strands. -/
private theorem IsFlypeResult.exists_perm {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {S : Finset D.Crossing} {f : D.Dart → D.Dart} {n : ℕ} (h : D.IsFlypeResult D' e S f n) :
    ∃ σ : Perm D.Dart, (∀ d, σ d = D.opp (f d)) ∧
      numCycles σ = numCycles (D'.oppPerm * D'.edgePerm) := by
  obtain ⟨R, hR, hRopp⟩ : ∃ R : D.Dart ≃ D'.Dart,
      (∀ d, R d = (e (D.flypeReflect S d).1, (D.flypeReflect S d).2)) ∧
        ∀ d, D'.opp (R d) = R (D.opp d) :=
    ⟨flypeDartEquiv e S, fun _ => rfl, opp_flypeDartEquiv e S⟩
  refine ⟨(R.trans (D'.oppPerm * D'.edgePerm)).trans R.symm, fun d => ?_,
    numCycles_eq_of_conj R _ _ fun d => ?_⟩
  · change R.symm (D'.opp (D'.edge (R d))) = _
    rw [hR, h.2.1, ← hR, hRopp, Equiv.symm_apply_apply]
  · exact (R.apply_symm_apply _).symm

/-- **A flype keeps the number of components**: the diagram that a flype of a diagram on the
sphere gives has as many components as the diagram. -/
theorem IsFlypeVia.numComponents_eq {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing}
    (h : D.IsFlypeVia D' e c j y₁ y₂ S) : D'.numComponentsB = D.numComponentsB := by
  obtain ⟨σ, hσ, hn⟩ := h.2.2.exists_perm
  unfold numComponentsB
  rw [← hn, numCycles_flypeEdge D c j y₁ y₂ _ h.1.1 D.edge_ne_opp h.1.2.1 σ hσ, h.2.2.2.2]

/-! ### Flypes that carry the crossing to another piece -/

/-- The strands of a picture in which the arcs at the crossing `c` are those of the diagram, counted
in the flyped diagram: two of them are lost when all arcs from `c` lead back to `c`. -/
private theorem numCycles_tokStrand_eq_add (D : PD) (c : D.Crossing)
    {ins : D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4} (inv : Function.Involutive ins)
    (hne : ∀ d, ins (Sum.inl d) ≠ Sum.inl d)
    (hins : ∀ a, ins (Sum.inl (c, a)) = Sum.inl (D.edge (c, a))) (σ : Perm D.Dart)
    (hσ : ∀ d, σ d = D.opp (tokEdge D c ins d)) :
    numCycles (tokStrand D inv) = numCycles σ + 2 * D.closedStrands [c] := by
  have hopp : ∀ a, ins (Sum.inl (c, a)) ≠ Sum.inl (c, a + 2) := fun a h =>
    D.edge_ne_opp (c, a) (Sum.inl_injective ((hins a).symm.trans h))
  have hc : (∀ a : ZMod 4, ∃ x : D.Dart, x.1 = c ∧ ins (Sum.inl (c, a)) = Sum.inl x) ↔
      ∀ i, (D.edge (c, i)).1 = c :=
    forall_congr' fun a => ⟨fun ⟨x, hx, h⟩ => by
      rw [hins] at h
      rw [Sum.inl_injective h]
      exact hx, fun h => ⟨_, h, hins a⟩⟩
  rw [D.closedStrands_singleton_eq_ite]
  split_ifs with h
  · exact numCycles_tokStrand_of_closed D c inv hne hopp (hc.2 h) σ hσ
  · exact numCycles_tokStrand_of_leave D c inv hne hopp (mt hc.1 h) σ hσ

/-- A flype along a curve that crosses another piece keeps the number of components. -/
theorem IsFlypeAcross.numComponents_eq {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing}
    (h : D.IsFlypeAcross D' e c j y₁ y₂ S) : D'.numComponentsB = D.numComponentsB := by
  obtain ⟨σ, hσ, hn⟩ := h.2.2.exists_perm
  have hins : ∀ a, D.flypeInsert j y₁ y₂ (D.flypeSide c j S y₁) (Sum.inl (c, a)) =
      Sum.inl (D.edge (c, a)) := by
    intro a
    have hx : ∀ x : D.Dart, x.1 = c → ¬ (x = y₁ ∨ x = D.edge y₁ ∨ x = y₂ ∨ x = D.edge y₂) :=
      fun x hx hx' => h.not_reflTransGen_adj hx' (hx ▸ Relation.ReflTransGen.refl)
    have hx := hx (c, a) rfl
    simp only [not_or] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    simp only [flypeInsert, h1, h2, h3, h4, if_false, ite_self]
  have h1 := numCycles_tokStrand_eq_add D c (D.flypeInsert_flypeInsert j h.1.1 _)
    (fun d => D.flypeInsert_ne j y₁ y₂ _ _) hins σ fun d => by rw [hσ, tokEdge_flypeInsert]
  have h2 := numCycles_tokStrand D j y₁ y₂ (D.flypeSide c j S y₁) h.1.1
  rw [h1, hn] at h2
  have hl : D'.loops = D.loops + D.closedStrands [c] := h.2.2.2.2
  unfold numComponentsB
  omega

/-- The arcs of the picture in which a new crossing has been put on a component without
crossings. -/
private def loopInsert (D : PD) (j : ZMod 4) : D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4 :=
  Sum.map D.edge fun a => 2 * j + 3 - a

private theorem loopInsert_involutive (D : PD) (j : ZMod 4) :
    Function.Involutive (loopInsert D j) := by
  rintro (d | a)
  · simp [loopInsert, D.edge_edge]
  · simp [loopInsert]

private theorem tokEdge_loopInsert (D : PD) (c : D.Crossing) (j : ZMod 4) (d : D.Dart) :
    tokEdge D c (loopInsert D j) d = D.flypeEdgeLoop c j d := by
  have hthr : ∀ x : D.Dart,
      tokThrough D c (loopInsert D j) (Sum.inl x) = Sum.inl (D.goStraight c x) := by
    intro x
    by_cases hx : x.1 = c
    · simp [tokThrough, goStraight, hx, loopInsert]
    · simp [tokThrough, goStraight, hx]
  unfold tokEdge tokName
  by_cases hd : d.1 = c
  · rw [flypeEdgeLoop, if_pos hd, if_pos hd]
    rfl
  · rw [D.flypeEdgeLoop_of_ne j hd, if_neg hd]
    change Sum.elim id _ (tokThrough D c _ (tokThrough D c _ (Sum.inl (D.edge d)))) = _
    rw [hthr, hthr]
    rfl

/-- The new crossing on a component without crossings makes that component a strand of the picture,
followed in its two directions. -/
private theorem numCycles_tokStrand_loopInsert (D : PD) (j : ZMod 4) :
    numCycles (tokStrand D (loopInsert_involutive D j)) =
      numCycles (D.oppPerm * D.edgePerm) + 2 := by
  have k : ∀ j : ZMod 4, 2 * j + 3 + 2 = 1 ∨ 2 * j + 3 + 2 = 3 := by decide
  refine numCycles_eq_add_two_of_first_return _ _ Sum.inl Sum.inl_injective (fun d => ?_) Sum.inr
    Sum.inr_injective (k j) (fun a => ?_) (fun a d => Sum.inr_ne_inl) fun u => ?_
  · exact ⟨1, by norm_num, rfl, fun i hi hi1 => by omega⟩
  · exact congrArg Sum.inr (by change 2 * j + 3 - a + 2 = 2 * j + 3 + 2 - a; ring)
  · rcases u with d | a
    · exact Or.inr ⟨d, Perm.SameCycle.refl _ _⟩
    · exact Or.inl ⟨a, rfl⟩

/-- A flype along a curve that crosses a component without crossings keeps the number of
components. -/
theorem IsFlypeAcrossLoop.numComponents_eq {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {c : D.Crossing} {j : ZMod 4} {S : Finset D.Crossing} (h : D.IsFlypeAcrossLoop D' e c j S) :
    D'.numComponentsB = D.numComponentsB := by
  obtain ⟨σ, hσ, hn⟩ := h.2.2.exists_perm
  have h1 := numCycles_tokStrand_loopInsert D j
  rw [numCycles_tokStrand_eq_add D c _
    (fun d h => D.edge_ne d (Sum.inl_injective h)) (fun a => rfl) σ
    fun d => by rw [hσ, tokEdge_loopInsert], hn] at h1
  have hl : D'.loops = D.loops - 1 + D.closedStrands [c] := h.2.2.2.2
  have h0 := h.1.1
  unfold numComponentsB
  omega

end PD

end Diagram
