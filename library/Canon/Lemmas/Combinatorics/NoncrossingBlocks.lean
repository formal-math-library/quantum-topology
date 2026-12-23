/-
Removing a point and splitting the blocks of a noncrossing partition.
-/
import Canon.Lemmas.Combinatorics.NoncrossingRank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Blocks of noncrossing partitions

The partitions in which a point `i` is alone are those of the other points. Below a partition `b`
a partition is the pair of its parts on a union `S` of blocks of `b` and on the rest. Both
correspondences keep the order, and the rank is kept or adds up.

## Main definitions

* `NoncrossingPartition.removePoint`, `NoncrossingPartition.addPoint`: forget a point, add one
  alone.
* `NoncrossingPartition.keep`, `NoncrossingPartition.glueParts`: the part on a set, and the
  partition with two given parts.

## Main results

* `NoncrossingPartition.rank_addPoint`, `NoncrossingPartition.rank_keep_add_rank_keep`.
* `NoncrossingPartition.le_iff_keep_le`: the order is that of the two parts.
-/

namespace NoncrossingPartition

variable {n : ℕ}

/-- The partition of the other points after forgetting the point `i`. -/
def removePoint (i : Fin (n + 1)) (z : NoncrossingPartition (n + 1)) : NoncrossingPartition n :=
  ⟨z.1.comap i.succAbove, fun _ _ _ _ hab hbc hcd h1 h2 =>
    z.2 _ _ _ _ (Fin.strictMono_succAbove i hab) (Fin.strictMono_succAbove i hbc)
      (Fin.strictMono_succAbove i hcd) h1 h2⟩

/-- The partition with the point `i` alone beside a partition of the others. -/
def addPoint (i : Fin (n + 1)) (p : NoncrossingPartition n) : NoncrossingPartition (n + 1) :=
  ⟨Setoid.ker fun a => ((finSuccEquiv' i) a).map (Quotient.mk p.1),
    fun a b c d hab hbc hcd h1 h2 => by
      simp only [Setoid.ker_def] at h1 h2 ⊢
      have hne : ∀ u v, u < v → ((finSuccEquiv' i) u).map (Quotient.mk p.1) =
          ((finSuccEquiv' i) v).map (Quotient.mk p.1) → u ≠ i ∧ v ≠ i := fun u v huv e => by
        constructor <;> intro h
        · obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq (show v ≠ i by rw [← h]; exact huv.ne')
          rw [h] at e
          simp at e
        · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq (show u ≠ i by rw [← h]; exact huv.ne)
          rw [h] at e
          simp at e
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (hne a c (hab.trans hbc) h1).1
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (hne b d (hbc.trans hcd) h2).1
      obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq (hne _ c (hab.trans hbc) h1).2
      obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq (hne _ d (hbc.trans hcd) h2).2
      simp only [finSuccEquiv'_succAbove, Option.map_some, Option.some.injEq,
        Quotient.eq] at h1 h2 ⊢
      exact p.2 a' b' c' d' ((Fin.strictMono_succAbove i).lt_iff_lt.1 hab)
        ((Fin.strictMono_succAbove i).lt_iff_lt.1 hbc)
        ((Fin.strictMono_succAbove i).lt_iff_lt.1 hcd) h1 h2⟩

theorem addPoint_rel_succAbove (i : Fin (n + 1)) (p : NoncrossingPartition n) (x y : Fin n) :
    (addPoint i p).1 (i.succAbove x) (i.succAbove y) ↔ p.1 x y := by
  change ((finSuccEquiv' i) _).map (Quotient.mk p.1) =
    ((finSuccEquiv' i) _).map (Quotient.mk p.1) ↔ _
  simp [Quotient.eq]

theorem eq_of_addPoint_rel (i : Fin (n + 1)) (p : NoncrossingPartition n) {a : Fin (n + 1)}
    (h : (addPoint i p).1 i a) : a = i := by
  by_contra ha
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
  change ((finSuccEquiv' i) _).map (Quotient.mk p.1) =
    ((finSuccEquiv' i) _).map (Quotient.mk p.1) at h
  simp at h

theorem removePoint_addPoint (i : Fin (n + 1)) (p : NoncrossingPartition n) :
    removePoint i (addPoint i p) = p :=
  Subtype.ext (Setoid.ext fun x y => addPoint_rel_succAbove i p x y)

/-- A partition with `i` alone comes from the other points. -/
theorem addPoint_removePoint {i : Fin (n + 1)} {z : NoncrossingPartition (n + 1)}
    (h : ∀ a, z.1 i a → a = i) : addPoint i (removePoint i z) = z := by
  refine Subtype.ext (Setoid.ext fun a b => ?_)
  rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨a', rfl⟩
  · exact ⟨fun e => eq_of_addPoint_rel _ _ e ▸ z.1.refl _,
      fun e => h b e ▸ (addPoint _ _).1.refl _⟩
  rcases Fin.eq_self_or_eq_succAbove i b with rfl | ⟨b', rfl⟩
  · exact ⟨fun e => absurd (eq_of_addPoint_rel _ _ ((addPoint _ _).1.symm e))
      (Fin.succAbove_ne _ _), fun e => absurd (h _ (z.1.symm e)) (Fin.succAbove_ne _ _)⟩
  exact addPoint_rel_succAbove i _ a' b'

theorem removePoint_mono (i : Fin (n + 1)) : Monotone (removePoint i) :=
  fun _ _ h _ _ e => h e

theorem addPoint_mono (i : Fin (n + 1)) : Monotone (addPoint i) := fun p q h a b e => by
  rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨a', rfl⟩
  · exact eq_of_addPoint_rel _ p e ▸ (addPoint _ q).1.refl _
  rcases Fin.eq_self_or_eq_succAbove i b with rfl | ⟨b', rfl⟩
  · exact absurd (eq_of_addPoint_rel _ p ((addPoint _ p).1.symm e)) (Fin.succAbove_ne _ _)
  exact (addPoint_rel_succAbove i q a' b').2 (h ((addPoint_rel_succAbove i p a' b').1 e))

/-- Adding a point alone keeps the rank. -/
theorem rank_addPoint (i : Fin (n + 1)) (p : NoncrossingPartition n) :
    (addPoint i p).rank = p.rank := by
  have hcard : Nat.card (Quotient (addPoint i p).1) = Nat.card (Quotient p.1) + 1 := by
    refine (Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ fun o => ?_)).trans
      Finite.card_option
    rcases o with _ | q
    · exact ⟨i, by simp⟩
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨i.succAbove x, by simp⟩
  have := p.rank_add_card
  have := (addPoint i p).rank_add_card
  omega

/-- The part of a partition on a set: the points outside it are alone. -/
def keep (z : NoncrossingPartition n) (S : Fin n → Prop) : NoncrossingPartition n :=
  ⟨{ r := fun a b => a = b ∨ z.1 a b ∧ S a ∧ S b
     iseqv :=
      { refl := fun a => .inl rfl
        symm := fun h => h.imp Eq.symm fun h => ⟨z.1.symm h.1, h.2.2, h.2.1⟩
        trans := fun h h' => by
          rcases h with rfl | h
          · exact h'
          rcases h' with rfl | h'
          · exact .inr h
          exact .inr ⟨z.1.trans h.1 h'.1, h.2.1, h'.2.2⟩ } },
    fun a b c d hab hbc hcd h1 h2 => by
      rcases h1 with rfl | h1
      · exact absurd (hab.trans hbc) (lt_irrefl _)
      rcases h2 with rfl | h2
      · exact absurd (hbc.trans hcd) (lt_irrefl _)
      exact .inr ⟨z.2 a b c d hab hbc hcd h1.1 h2.1, h1.2.1, h2.2.1⟩⟩

theorem keep_rel {z : NoncrossingPartition n} {S : Fin n → Prop} {a b : Fin n} :
    (z.keep S).1 a b ↔ a = b ∨ z.1 a b ∧ S a ∧ S b :=
  Iff.rfl

theorem keep_le (z : NoncrossingPartition n) (S : Fin n → Prop) : z.keep S ≤ z := by
  rintro a b (rfl | h)
  exacts [z.1.refl a, h.1]

theorem keep_mono (S : Fin n → Prop) : Monotone fun z : NoncrossingPartition n => z.keep S :=
  fun _ _ h _ _ e => e.imp_right fun e => ⟨h e.1, e.2⟩

/-- The order is that of the parts on a union of blocks of the smaller and on the rest. -/
theorem le_iff_keep_le {z z' : NoncrossingPartition n} {S : Fin n → Prop}
    (hz : ∀ a b, z.1 a b → (S a ↔ S b)) :
    z ≤ z' ↔ z.keep S ≤ z'.keep S ∧ z.keep (fun a => ¬ S a) ≤ z'.keep (fun a => ¬ S a) := by
  refine ⟨fun h => ⟨keep_mono _ h, keep_mono _ h⟩, fun h a b e => ?_⟩
  by_cases ha : S a
  · exact keep_le _ _ (h.1 (.inr ⟨e, ha, (hz a b e).1 ha⟩))
  · exact keep_le _ _ (h.2 (.inr ⟨e, ha, mt (hz a b e).2 ha⟩))

/-- The part on a union of blocks has as blocks those blocks and the other points. -/
theorem card_quotient_keep (z : NoncrossingPartition n) (S : Fin n → Prop)
    (hz : ∀ a b, z.1 a b → (S a ↔ S b)) :
    Nat.card (Quotient (z.keep S).1) =
      Nat.card {q : Quotient z.1 // Quotient.lift S (fun a b h => propext (hz a b h)) q} +
        Nat.card {a // ¬ S a} := by
  classical
  let g : Fin n → {q : Quotient z.1 // Quotient.lift S (fun a b h => propext (hz a b h)) q} ⊕
      {a // ¬ S a} :=
    fun a => if h : S a then .inl ⟨Quotient.mk z.1 a, h⟩ else .inr ⟨a, h⟩
  have hg : (z.keep S).1 = Setoid.ker g := Setoid.ext fun a b => by
    rw [Setoid.ker_def, keep_rel]
    by_cases ha : S a <;> by_cases hb : S b <;> simp only [g, ha, hb, ↓reduceDIte]
    · refine Iff.trans ?_ (Sum.inl_injective.eq_iff.trans (Subtype.ext_iff.trans Quotient.eq)).symm
      exact ⟨fun h => h.elim (fun e => e ▸ z.1.refl a) And.left, fun h => .inr ⟨h, trivial, trivial⟩⟩
    · simp only [reduceCtorEq, iff_false, and_false, or_false]
      exact fun e => hb (e ▸ ha)
    · simp only [reduceCtorEq, iff_false, false_and, and_false, or_false]
      exact fun e => ha (e ▸ hb)
    · simp
  rw [hg, Nat.card_congr (Setoid.quotientKerEquivOfSurjective g ?_), Nat.card_sum]
  rintro (⟨q, hq⟩ | ⟨a, ha⟩)
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact ⟨a, dif_pos (show S a from hq)⟩
  · exact ⟨a, dif_neg ha⟩

/-- The ranks of the parts on a union of blocks and on the rest add up. -/
theorem rank_keep_add_rank_keep {z : NoncrossingPartition n} {S : Fin n → Prop}
    (hz : ∀ a b, z.1 a b → (S a ↔ S b)) :
    (z.keep S).rank + (z.keep fun a => ¬ S a).rank = z.rank := by
  classical
  have h₁ := card_quotient_keep z S hz
  have h₂ := card_quotient_keep z (fun a => ¬ S a) fun a b h => not_congr (hz a b h)
  simp only [not_not] at h₂
  have hsplit : ∀ {α : Type} [Finite α] (p : α → Prop),
      Nat.card {x // p x} + Nat.card {x // ¬ p x} = Nat.card α := fun p => by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl p)
  have hn := hsplit S
  rw [Nat.card_fin] at hn
  have hq := hsplit fun q => Quotient.lift S (fun a b h => propext (hz a b h)) q
  have hq' : Nat.card {q : Quotient z.1 // ¬ Quotient.lift S (fun a b h => propext (hz a b h)) q} =
      Nat.card {q : Quotient z.1 //
        Quotient.lift (fun a => ¬ S a) (fun a b h => propext (not_congr (hz a b h))) q} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun q => Quotient.inductionOn q fun a => Iff.rfl)
  have := (z.keep S).rank_add_card
  have := (z.keep fun a => ¬ S a).rank_add_card
  have := z.rank_add_card
  omega

open Classical in
/-- The partition with the part `x` on a union `S` of blocks of `b` and `y` on the rest. -/
noncomputable def glueParts (b : NoncrossingPartition n) (S : Fin n → Prop)
    (hb : ∀ u v, b.1 u v → (S u ↔ S v)) (x y : NoncrossingPartition n) (hx : x ≤ b) (hy : y ≤ b) :
    NoncrossingPartition n :=
  ⟨{ r := fun u v => if S u then S v ∧ x.1 u v else ¬ S v ∧ y.1 u v
     iseqv :=
      { refl := fun u => by by_cases h : S u <;> simp [h]
        symm := fun {u v} h => by
          by_cases hu : S u
          · simp only [if_pos hu] at h
            simp [h.1, hu, x.1.symm h.2]
          · simp only [if_neg hu] at h
            simp [h.1, hu, y.1.symm h.2]
        trans := fun {u v w} h h' => by
          by_cases hu : S u
          · simp only [if_pos hu] at h
            simp only [if_pos h.1] at h'
            simp [hu, h'.1, x.1.trans h.2 h'.2]
          · simp only [if_neg hu] at h
            simp only [if_neg h.1] at h'
            simp [hu, h'.1, y.1.trans h.2 h'.2] } },
    fun u v w t huv hvw hwt h1 h2 => by
      change if S u then S w ∧ x.1 u w else ¬ S w ∧ y.1 u w at h1
      change if S v then S t ∧ x.1 v t else ¬ S t ∧ y.1 v t at h2
      show if S u then S v ∧ x.1 u v else ¬ S v ∧ y.1 u v
      have huw : b.1 u w := by
        by_cases hu : S u
        · rw [if_pos hu] at h1; exact hx h1.2
        · rw [if_neg hu] at h1; exact hy h1.2
      have hvt : b.1 v t := by
        by_cases hv : S v
        · rw [if_pos hv] at h2; exact hx h2.2
        · rw [if_neg hv] at h2; exact hy h2.2
      have hiff := hb u v (b.2 u v w t huv hvw hwt huw hvt)
      by_cases hu : S u
      · rw [if_pos hu] at h1 ⊢
        rw [if_pos (hiff.1 hu)] at h2
        exact ⟨hiff.1 hu, x.2 u v w t huv hvw hwt h1.2 h2.2⟩
      · rw [if_neg hu] at h1 ⊢
        rw [if_neg (mt hiff.2 hu)] at h2
        exact ⟨mt hiff.2 hu, y.2 u v w t huv hvw hwt h1.2 h2.2⟩⟩

theorem keep_glueParts {b : NoncrossingPartition n} {S : Fin n → Prop}
    {hb : ∀ u v, b.1 u v → (S u ↔ S v)} {x y : NoncrossingPartition n} {hx : x ≤ b} {hy : y ≤ b}
    (hxS : x ≤ b.keep S) (hyS : y ≤ b.keep fun u => ¬ S u) :
    (glueParts b S hb x y hx hy).keep S = x ∧
      ((glueParts b S hb x y hx hy).keep fun u => ¬ S u) = y := by
  classical
  constructor <;> refine Subtype.ext (Setoid.ext fun u v => ⟨?_, fun h => ?_⟩)
  · rintro (rfl | ⟨h, hu, -⟩)
    · exact x.1.refl u
    · change if S u then S v ∧ x.1 u v else ¬ S v ∧ y.1 u v at h
      rw [if_pos hu] at h
      exact h.2
  · refine (hxS h).imp_right fun e => ⟨?_, e.2.1, e.2.2⟩
    show if S u then S v ∧ x.1 u v else ¬ S v ∧ y.1 u v
    rw [if_pos e.2.1]
    exact ⟨e.2.2, h⟩
  · rintro (rfl | ⟨h, hu, -⟩)
    · exact y.1.refl u
    · change if S u then S v ∧ x.1 u v else ¬ S v ∧ y.1 u v at h
      rw [if_neg hu] at h
      exact h.2
  · refine (hyS h).imp_right fun e => ⟨?_, e.2.1, e.2.2⟩
    show if S u then S v ∧ x.1 u v else ¬ S v ∧ y.1 u v
    rw [if_neg e.2.1]
    exact ⟨e.2.2, h⟩

end NoncrossingPartition
