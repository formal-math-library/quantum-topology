import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Circles
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.MadeBy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Saddles

/-!
# Strands without arcs inside keep their kind

A matching takes the marks of an edge whose arcs are all matched, and whose first slot is matched,
to marks of edges.  Marks taken to a free circle whose arcs are all matched lie on free circles.

## Main results

* `DiagramMatching.exists_toMark_eq_inl`, `DiagramMatching.exists_toMark_eq_inr`;
* `DiagramMatching.HasInnerArcsAt.toMark_head`: the two edges or circles of the arcs inside.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'}

/-- A mark of an edge with no arc inside goes to a mark of an edge. -/
theorem exists_toMark_eq_inl {x : {y // D.isOutgoing y = true}}
    (hc : L.crossings x.1.1 ≠ none)
    (ha : ∀ j m l, L.arcs j = none → L.marking.arcs.get j = (X m, X l) →
      L.marking.toMark m ≠ .inl x)
    {v : L.marking.InternalMark} (hv : L.marking.toMark v = .inl x)
    {v' : L.marking'.InternalMark} (hv' : v' ∈ L.marks v) :
    ∃ x', L.marking'.toMark v' = .inl x' := by
  rcases v with ⟨⟨y | i, hy⟩, k, hk⟩ | ⟨f, k⟩
  rotate_left
  · exact i.elim0
  · exact absurd hv Sum.inr_ne_inl
  obtain rfl : x = ⟨y, hy⟩ := (Sum.inl.inj hv).symm
  induction k generalizing v' with
  | zero =>
    obtain ⟨c, t⟩ := y
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 hc
    obtain ⟨m, m', hm, hs, hs'⟩ := L.slot_eq c c' hc' t
    obtain rfl := X_injective (hs.symm.trans (L.marking.slotVariable_of_isSource hy))
    obtain rfl : m' = v' := Option.some.inj (hm.symm.trans hv')
    obtain ⟨x', hx'⟩ := exists_markAt_eq (D := D') (c', t)
    exact ⟨x', (LinkMarking.toMark_of_slotVariable hs').trans hx'⟩
  | succ k ih =>
    let m : L.marking.InternalMark := .inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk⟩⟩
    obtain ⟨j, hj⟩ := L.marking.exists_get_eq_arcOfMark (m := m) (Nat.succ_ne_zero k)
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 fun hn => ha j m _ hn hj rfl
    obtain ⟨a, a', b, b', haa, hbb, e, e'⟩ := L.arc_eq j j' hj'
    obtain rfl : a = m := X_injective (congrArg Prod.fst (e.symm.trans hj))
    obtain rfl : a' = v' := Option.some.inj (haa.symm.trans hv')
    obtain ⟨p, q, hpq, he⟩ := L.marking'.exists_arc_eq j'
    obtain rfl : a' = p := X_injective (congrArg Prod.fst (e'.symm.trans hpq))
    obtain rfl : b' = q := X_injective (congrArg Prod.snd (e'.symm.trans hpq))
    have hb : b = .inl ⟨⟨.inl y, hy⟩, ⟨k, Nat.lt_of_succ_lt hk⟩⟩ :=
      X_injective (congrArg Prod.snd (e.symm.trans hj))
    subst hb
    exact (ih (Nat.lt_of_succ_lt hk) hbb rfl).imp fun _ h => he.trans h

/-- A mark taken to a free circle with no arc inside lies on a free circle. -/
theorem exists_toMark_eq_inr {g : Fin D'.numFreeCircles}
    (ha : ∀ j m l, L.arcs.symm j = none → L.marking'.arcs.get j = (X m, X l) →
      L.marking'.toMark m ≠ .inr g)
    {v : L.marking.InternalMark} {v' : L.marking'.InternalMark} (hv' : v' ∈ L.marks v)
    (hg : L.marking'.toMark v' = .inr g) : ∃ f, L.marking.toMark v = .inr f := by
  rcases v with ⟨x, k₀⟩ | ⟨f, k⟩
  rotate_left
  · exact ⟨f, rfl⟩
  exfalso
  have key : ∀ n, ∃ k : Fin (L.marking.edgeMarks x), n ≤ (k : ℕ) ∧
      ∃ w, w ∈ L.marks (.inl ⟨x, k⟩) ∧ L.marking'.toMark w = .inr g := by
    intro n
    induction n with
    | zero => exact ⟨k₀, Nat.zero_le _, v', hv', hg⟩
    | succ n ih =>
      obtain ⟨k, hn, w, hw, hwg⟩ := ih
      rcases w with ⟨⟨z | i, hz⟩, p⟩ | ⟨f, p⟩
      · exact absurd hwg Sum.inl_ne_inr
      · exact i.elim0
      obtain rfl : f = g := Sum.inr.inj hwg
      obtain ⟨j', hj'⟩ := L.marking'.exists_get_eq_arcOfMark (m := .inr ⟨f, p⟩) trivial
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 fun hn => ha j' _ _ hn hj' rfl
      obtain ⟨a, a', b, b', haa, hbb, e, e'⟩ := L.arc_eq j j' ((PEquiv.mem_iff_mem _).1 hj)
      obtain rfl : a' = _ := X_injective (congrArg Prod.fst (e'.symm.trans hj'))
      obtain rfl : b' = .inr ⟨f, p⟩ := X_injective (congrArg Prod.snd (e'.symm.trans hj'))
      obtain rfl : b = .inl ⟨x, k⟩ := L.marks.inj hbb hw
      obtain ⟨l, hl, el⟩ := L.marking.mem_arcs.1 (List.get_mem L.marking.arcs j)
      rw [e] at el
      rcases l with ⟨x', k'⟩ | ⟨f', k'⟩
      · obtain rfl : a = .inl ⟨x', k'⟩ := X_injective (congrArg Prod.fst el)
        have h := Sigma.mk.inj (Sum.inl.inj (X_injective (congrArg Prod.snd el)))
        obtain rfl := h.1
        have h₁ : (k : ℕ) = (k' : ℕ) - 1 := congrArg Fin.val (eq_of_heq h.2)
        have h₂ : (k' : ℕ) ≠ 0 := hl
        exact ⟨k', by omega, _, haa, rfl⟩
      · exact absurd (X_injective (congrArg Prod.snd el)) Sum.inl_ne_inr
  obtain ⟨k, hk, -⟩ := key (L.marking.edgeMarks x)
  exact absurd k.2 (Nat.not_lt.2 hk)

/-- Where two arcs are inside, their heads lie on the edges or circles at which they are
prescribed. -/
theorem HasInnerArcsAt.toMark_head {z z' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : L.HasInnerArcsAt z z') (hcard : Nat.card {j // L.arcs j = none} = 2)
    {j : Fin L.marking.arcs.length} {m l : L.marking.InternalMark} (hj : L.arcs j = none)
    (he : L.marking.arcs.get j = (X m, X l)) :
    L.marking.toMark m = pointMark D z ∨ L.marking.toMark m = pointMark D z' := by
  classical
  obtain ⟨i, i', a, a', hne, hi, hi', ha, hz, ha', hz'⟩ := h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  have hsub : ({i, i'} : Finset (Fin L.marking.arcs.length)) =
      Finset.univ.filter fun j => L.arcs j = none :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hi, hi'])
      (hcard.trans_le (Finset.card_pair hne).ge)
  have : j ∈ ({i, i'} : Finset (Fin L.marking.arcs.length)) := hsub ▸ by simp [hj]
  rcases Finset.mem_insert.1 this with rfl | h
  · obtain rfl : a = m := X_injective (ha.symm.trans (congrArg Prod.fst he))
    exact .inl ((L.marking.markLiesOn_iff a z).1 hz)
  · obtain rfl := Finset.mem_singleton.1 h
    obtain rfl : a' = m := X_injective (ha'.symm.trans (congrArg Prod.fst he))
    exact .inr ((L.marking.markLiesOn_iff a' z').1 hz')

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

end
