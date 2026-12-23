import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.FoamCategories.Webster.Proofs.RedKLR.Order
import Canon.Lemmas.FloerLinks.Webster.RedKLR.Universal

/-!
# Colour sequences at a crossing of two red strands

The colours of the sequence of a triple in an order at the positions of its red and black strands,
and the sequences above and below a bare crossing of two red strands.

## Main statements

* `FloerLinks.Webster.RedKLR.getElem?_orderSeq_redPos`: the colour of a red strand.
* `FloerLinks.Webster.RedKLR.orderSeq_crossing_swap`: exchanging the two colours at a bare
  crossing gives back the order of the labels.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple colours colourOf redCount redContent)
open KLR KLR.StendhalTriple
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u}

/-- The colour at a position of a line of strands. -/
theorem getElem?_colours : ∀ (m : ℕ) (L : List (Option I)) (p : ℕ),
    (colours m L)[p]? = L[p]?.map (colourOf (m + redCount (L.take p)))
  | _, [], _ => by simp [colours]
  | m, none :: L, 0 => by simp [colours, colourOf]
  | m, some i :: L, 0 => by simp [colours, colourOf]
  | m, none :: L, p + 1 => by
    rw [colours, List.getElem?_cons_succ, getElem?_colours (m + 1) L p, List.getElem?_cons_succ,
      List.take_succ_cons, redCount, Nat.add_assoc, Nat.add_comm 1]
  | m, some i :: L, p + 1 => by
    rw [colours, List.getElem?_cons_succ, getElem?_colours m L p, List.getElem?_cons_succ,
      List.take_succ_cons, redCount]

variable {k : Type v} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-- The colour of a red strand of a triple. -/
theorem getElem?_toSeq_redPos (s : StendhalTriple lam ν) (m : Fin l) :
    (s.toTriple hν).toSeq.1[redPos s.kappa m]? = some (Sum.inr (m : ℕ)) := by
  show (colours 0 s.word)[_]? = _
  rw [getElem?_colours, getElem?_redPos, redCount_take_redPos]
  simp [colourOf]

/-- The colour of a black strand of a triple. -/
theorem getElem?_toSeq_blackPos (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν)) :
    (s.toTriple hν).toSeq.1[blackPos s.kappa a]? = some (Sum.inl (s.seq a)) := by
  show (colours 0 s.word)[_]? = _
  rw [getElem?_colours, getElem?_blackPos]
  simp [colourOf]

/-- The colour of a red strand in an order. -/
theorem getElem?_orderSeq_redPos (w : Equiv.Perm (Fin l)) (s : StendhalTriple lam ν) (m : Fin l) :
    (orderSeq μ w (s.toTriple hν)).1[redPos s.kappa m]? =
      some (Sum.inr ((w⁻¹ m : Fin l) : ℕ)) := by
  rw [orderSeq_val, List.getElem?_map]
  erw [getElem?_toSeq_redPos hν s m]
  simp [orderColour, labelPerm_val]

/-- The colour of a black strand in an order. -/
theorem getElem?_orderSeq_blackPos (w : Equiv.Perm (Fin l)) (s : StendhalTriple lam ν)
    (a : Fin (Multiset.card ν)) :
    (orderSeq μ w (s.toTriple hν)).1[blackPos s.kappa a]? = some (Sum.inl (s.seq a)) := by
  rw [orderSeq_val, List.getElem?_map]
  erw [getElem?_toSeq_blackPos hν s a]
  simp [orderColour]

/-- Exchanging neighbours other than two red strands exchanges the colours in any order. -/
theorem orderSeq_swap (w : Equiv.Perm (Fin l)) {z : Triple μ l} {l₁ l₂ : List (Option I)}
    {p q : Option I} {a : ℕ} (hz : z.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length)
    (h : p ≠ none ∨ q ≠ none) : orderSeq μ w (z.swap a) = (orderSeq μ w z).swap a := by
  refine Canon.KLR.Seq.ext ?_
  show (colours 0 (z.swap a).1).map _ = Canon.KLR.swapAt ((colours 0 z.1).map _) a
  rw [Canon.KLR.swapAt_map]
  exact congrArg (List.map _)
    (congrArg Canon.KLR.Seq.val (Canon.Stendhal.Triple.toSeq_swap hz ha h))

variable {i : Fin (l - 1)}

/-- Joined red strands stand side by side. -/
theorem redPos_hi_of_isJoined {s : StendhalTriple lam ν} (h : IsJoined i s) :
    redPos s.kappa (hi i) = redPos s.kappa (lo i) + 1 := by
  have h' : ((hi i : Fin l) : ℕ) = (lo i : ℕ) + 1 := rfl
  rw [redPos, redPos, (show s.kappa (lo i) = s.kappa (hi i) from h), h']
  omega

/-- Exchanging the two colours at a bare crossing gives back the order of the labels. -/
theorem orderSeq_crossing_swap {s : StendhalTriple lam ν} (h : IsJoined i s) :
    (orderSeq μ (crossingPerm i) (s.toTriple hν)).swap (redPos s.kappa (lo i)) =
      (s.toTriple hν).toSeq := by
  have hne : lo i ≠ hi i := fun e => by
    have h1 : ((hi i : Fin l) : ℕ) = (lo i : ℕ) + 1 := rfl
    rw [← e] at h1
    omega
  have hp := redPos_hi_of_isJoined h
  have hlo := getElem?_orderSeq_redPos hν (crossingPerm i) s (lo i)
  have hhi := getElem?_orderSeq_redPos hν (crossingPerm i) s (hi i)
  simp only [crossingPerm, Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right]
    at hlo hhi
  set B := orderSeq μ (crossingPerm i) (s.toTriple hν) with hB
  obtain ⟨h1, h2⟩ := (Canon.KLR.swapAt_getElem?_self B.1 (redPos s.kappa (lo i))).resolve_right
    fun h' => by rw [← hp, hhi] at h'; exact Option.some_ne_none _ h'.2
  refine Canon.KLR.Seq.ext (List.ext_getElem? fun n => ?_)
  show (Canon.KLR.swapAt B.1 _)[n]? = _
  by_cases hn : n < Multiset.card ν + l
  · rcases exists_pos s.kappa hn with ⟨b, rfl⟩ | ⟨m, rfl⟩
    · rw [Canon.KLR.swapAt_getElem? _ (blackPos_ne_redPos s.kappa b (lo i))
        (hp ▸ blackPos_ne_redPos s.kappa b (hi i)), getElem?_toSeq_blackPos hν s b]
      exact getElem?_orderSeq_blackPos hν _ s b
    · rw [getElem?_toSeq_redPos hν s m]
      by_cases hm : m = lo i
      · subst hm
        rw [h1, ← hp, hhi]
      · by_cases hm' : m = hi i
        · subst hm'
          rw [hp, h2, hlo]
        · rw [Canon.KLR.swapAt_getElem? _ ((redPos_strictMono s.kappa).injective.ne hm)
            (hp ▸ (redPos_strictMono s.kappa).injective.ne hm'), hB, getElem?_orderSeq_redPos hν,
            crossingPerm, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hm hm']
  · have hlen : ∀ z : Canon.KLR.Seq (redContent μ l), z.1.length = Multiset.card ν + l := fun z => by
      rw [z.length_eq, Canon.Stendhal.size_redContent, size_add_eq hν]
    rw [List.getElem?_eq_none (by rw [(Canon.KLR.swapAt_perm _ _).length_eq, hlen]; omega),
      List.getElem?_eq_none (by rw [hlen]; omega)]

/-- Red strands away from a bare crossing are far from it. -/
theorem far_of_step {s t : StendhalTriple lam ν} {m : Fin l} (hs : s.Step m t) (h1 : m ≠ lo i)
    (h2 : m ≠ hi i) (h : IsJoined i s) :
    redPos t.kappa (lo i) = redPos s.kappa (lo i) ∧
      (redPos s.kappa m + 1 < redPos s.kappa (lo i) ∨
        redPos s.kappa (lo i) + 1 < redPos s.kappa m) := by
  have e1 := hs.redPos_of_ne (Ne.symm h1)
  refine ⟨e1, ?_⟩
  have := hs.redPos_target ▸ (redPos_strictMono t.kappa).injective.ne h1
  have := (redPos_strictMono s.kappa).injective.ne h1
  have := redPos_hi_of_isJoined h ▸ (redPos_strictMono s.kappa).injective.ne h2
  omega

/-- Neighbouring black strands are far from a bare crossing. -/
theorem far_of_adjacent {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (ha : s.Adjacent a) (h : IsJoined i s) :
    blackPos s.kappa (lo a) + 1 < redPos s.kappa (lo i) ∨
      redPos s.kappa (lo i) + 1 < blackPos s.kappa (lo a) := by
  have := blackPos_ne_redPos s.kappa (lo a) (lo i)
  have := redPos_hi_of_isJoined h ▸ blackPos_ne_redPos s.kappa (lo a) (hi i)
  have := ha.blackPos_hi ▸ blackPos_ne_redPos s.kappa (hi a) (lo i)
  omega

section Braid

variable [CommRing k] {J : Type*} {D : Canon.CartanDatum J} {P : Canon.KLRParameters D k}
  {N : J →₀ ℕ}

/-- The braid relation holds when the outer two colours differ. -/
theorem tau_braid_mul_e {s : Canon.KLR.Seq N} {p : ℕ} {c c' : J} (hc : s.1[p]? = some c)
    (hc' : s.1[p + 2]? = some c') (hne : c ≠ c') :
    Canon.KLR.tau P N p * Canon.KLR.tau P N (p + 1) * Canon.KLR.tau P N p * Canon.KLR.e P s =
      Canon.KLR.tau P N (p + 1) * Canon.KLR.tau P N p * Canon.KLR.tau P N (p + 1) *
        Canon.KLR.e P s := by
  obtain ⟨h0, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hc'
  have hs : s.1 = s.1.take p ++ s.1[p] :: s.1[p + 1] :: s.1[p + 2] :: s.1.drop (p + 3) := by
    conv_lhs => rw [← List.take_append_drop p s.1, List.drop_eq_getElem_cons h0,
      List.drop_eq_getElem_cons (show p + 1 < s.1.length by omega), List.drop_eq_getElem_cons h2]
  have e := Canon.KLR.braid P hs (show p = (s.1.take p).length by rw [List.length_take]; omega)
  rw [if_neg hne, sub_mul, sub_eq_zero] at e
  exact e

end Braid

end FloerLinks.Webster.RedKLR

end
