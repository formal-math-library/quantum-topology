/-
The local relations at positions in the Stendhal algebras of this library.
-/
import Canon.Bridge.Proofs.Stendhal.FarCommutation
import Canon.Other.Proofs.DiagramAlgebra.Stendhal

/-!
# The local relations at positions in the Stendhal algebras

The relations of the algebra of Stendhal diagrams of this library, written for the dots and
crossings in given positions of a word in black and red strands.

## Main statements

* `KLR.StendhalAlgebra.tau_x_left`, `KLR.StendhalAlgebra.x_tau_left`: a dot slides through a
  crossing.
* `KLR.StendhalAlgebra.tau_sq_black`, `KLR.StendhalAlgebra.tau_sq_black_red`,
  `KLR.StendhalAlgebra.tau_sq_red_black`: double crossings.
* `KLR.StendhalAlgebra.tau_braid_black`, `KLR.StendhalAlgebra.tau_braid_red_middle`,
  `KLR.StendhalAlgebra.tau_braid_red_outer`: triple crossings.
-/

noncomputable section

universe u v

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)
open StendhalTriple

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalAlgebra

/-- A product of two crossings on a triple. -/
theorem tauPos_mul_tauPos_mul_idem (s : StendhalTriple lam ν) (p q : ℕ) :
    tauPos Q lam ν p * tauPos Q lam ν q * idem Q lam s =
      tauAt Q (s.swapPos q) p * tauAt Q s q := by
  rw [mul_assoc, tauPos_mul_idem, tauPos_mul_tauAt]

/-- A product of three crossings on a triple. -/
theorem tauPos_mul_tauPos_mul_tauPos_mul_idem (s : StendhalTriple lam ν) (p q r : ℕ) :
    tauPos Q lam ν p * tauPos Q lam ν q * tauPos Q lam ν r * idem Q lam s =
      tauAt Q ((s.swapPos r).swapPos q) p * (tauAt Q (s.swapPos r) q * tauAt Q s r) := by
  rw [mul_assoc, tauPos_mul_idem, mul_assoc, tauPos_mul_tauAt]
  refine tauPos_mul_of_idem_mul Q ?_ p
  rw [← mul_assoc, idem_mul_tauAt]

/-- The dots in a position commute with the idempotents of the triples. -/
theorem xPos_mul_idem_comm (s : StendhalTriple lam ν) (p : ℕ) :
    xPos Q lam ν p * idem Q lam s = idem Q lam s * xPos Q lam ν p := by
  rw [xPos_mul_idem, xPos, mul_finsetSum, Finset.sum_eq_single s]
  · exact (idem_mul_xAt Q s p).symm
  · intro t _ ht
    rw [← idem_mul_xAt Q t p, ← mul_assoc, idem_mul_idem_of_ne Q lam ht.symm, zero_mul]
  · simp

/-- Powers of the dots in a position commute with the idempotents of the triples. -/
theorem commute_idem_xPos_pow (s : StendhalTriple lam ν) (p n : ℕ) :
    Commute (idem Q lam s) (xPos Q lam ν p ^ n) :=
  (show Commute (idem Q lam s) (xPos Q lam ν p) from (xPos_mul_idem_comm Q s p).symm).pow_right n

/-- A power of a dot on a triple. -/
theorem xAt_pow_mul_idem (s : StendhalTriple lam ν) (p n : ℕ) :
    xAt Q s p ^ n * idem Q lam s = xPos Q lam ν p ^ n * idem Q lam s := by
  have hc : Commute (idem Q lam s) (xAt Q s p) :=
    (idem_mul_xAt Q s p).trans (xAt_mul_idem Q s p).symm
  rw [← (hc.pow_right n).eq, ← xPos_mul_idem Q s p,
    KLRAlgebra.mul_cut_pow (idem_mul_idem Q lam s) (xPos_mul_idem_comm Q s p),
    (commute_idem_xPos_pow Q s p n).eq]

/-- A polynomial in the dots of two positions, on a triple. -/
theorem evalPair_xPos_mul_idem (s : StendhalTriple lam ν) (f : MvPolynomial (Fin 2) k) (p q : ℕ) :
    Canon.KLR.evalPair f (xPos Q lam ν p) (xPos Q lam ν q) * idem Q lam s =
      evalTwo f (idem Q lam s) (xAt Q s p) (xAt Q s q) := by
  rw [← xPos_mul_idem Q s p, ← xPos_mul_idem Q s q,
    KLRAlgebra.evalTwo_cut f (idem_mul_idem Q lam s) (xPos_mul_idem_comm Q s p)
      (xPos_mul_idem_comm Q s q), Canon.KLR.evalPair, finsetSum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_assoc (idem Q lam s),
    ((commute_idem_xPos_pow Q s p (i 0)).mul_right (commute_idem_xPos_pow Q s q (i 1))).eq]

/-- A divided difference in the dots of three positions, on a triple. -/
theorem dividedDiff_xPos_mul_idem (s : StendhalTriple lam ν) (f : MvPolynomial (Fin 2) k)
    (p q r : ℕ) :
    Canon.KLR.dividedDiff f (xPos Q lam ν p) (xPos Q lam ν q) (xPos Q lam ν r) * idem Q lam s =
      divDiff f (idem Q lam s) (xAt Q s p) (xAt Q s q) (xAt Q s r) := by
  rw [← xPos_mul_idem Q s p, ← xPos_mul_idem Q s q, ← xPos_mul_idem Q s r,
    KLRAlgebra.divDiff_cut f (idem_mul_idem Q lam s) (xPos_mul_idem_comm Q s p)
      (xPos_mul_idem_comm Q s q) (xPos_mul_idem_comm Q s r), Canon.KLR.dividedDiff, finsetSum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, finsetSum_mul, finsetSum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_assoc (idem Q lam s), mul_assoc (idem Q lam s),
    (((commute_idem_xPos_pow Q s p j).mul_right
      (commute_idem_xPos_pow Q s r (i 0 - 1 - j))).mul_right
        (commute_idem_xPos_pow Q s q (i 1))).eq]

/-- There is no dot on a red strand. -/
theorem xAt_eq_zero_of_red (s : StendhalTriple lam ν) {p : ℕ} (h : s.word[p]? = some none) :
    xAt Q s p = 0 :=
  xAt_eq_zero Q s fun a ha => by rw [← ha, getElem?_blackPos] at h; simp at h

/-- A dot slides up through a crossing from its left foot. -/
theorem tau_x_left [DecidableEq (Option I)] (s : StendhalTriple lam ν) {p : ℕ} {x y : Option I}
    (hx : s.word[p]? = some x) (hy : s.word[p + 1]? = some y) :
    (tauPos Q lam ν p * xPos Q lam ν p - xPos Q lam ν (p + 1) * tauPos Q lam ν p) * idem Q lam s =
      if x = y ∧ x ≠ none then idem Q lam s else 0 := by
  rw [sub_mul, mul_assoc, xPos_mul_idem, tauPos_mul_xAt, mul_assoc, tauPos_mul_idem,
    xPos_mul_tauAt]
  rcases x with _ | i <;> rcases y with _ | j
  · rw [if_neg (by simp), tauAt_eq_zero_of_red Q s hx hy, zero_mul, mul_zero, sub_zero]
  · obtain ⟨m, hm⟩ := exists_of_getElem?_eq_none hx
    obtain ⟨a, ha, -⟩ := exists_of_getElem?_eq_some hy
    obtain ⟨t, h, -⟩ := exists_step_of_pos s (m := m) (a := a) (by rw [ha, hm])
    rw [if_neg (by simp), xAt_eq_zero_of_red Q s hx, ← hm, h.swapPos_eq,
      xAt_eq_zero_of_red Q t (h.redPos_target ▸ getElem?_redPos t m), mul_zero, zero_mul, sub_zero]
  · obtain ⟨a, ha, -⟩ := exists_of_getElem?_eq_some hx
    obtain ⟨m, hm⟩ := exists_of_getElem?_eq_none hy
    obtain ⟨r, h, rfl⟩ := exists_step_to_of_pos s (m := m) (a := a) (by rw [ha, hm])
    have hp : redPos r.kappa m = p := h.blackPos_strand_target.symm.trans ha
    rw [if_neg (by simp), xAt_blackPos Q s ha, tauAt_down Q h hp, ← hp, h.swapPos_eq',
      xAt_blackPos Q r h.blackPos_strand, down_mul_dot, sub_self]
  · obtain ⟨b, hb, rfl⟩ := exists_of_getElem?_eq_some hx
    obtain ⟨c, hc, rfl⟩ := exists_of_getElem?_eq_some hy
    obtain ⟨a, rfl, rfl, h⟩ := exists_adjacent_of_pos s (b := b) (c := c) (by rw [hb, hc])
    rw [tauAt_cross Q h hb, xAt_blackPos Q s hb, ← hb, h.swapPos_eq,
      xAt_blackPos Q (s.swap a) h.blackPos_hi]
    by_cases he : s.seq (lo a) = s.seq (hi a)
    · rw [if_pos (by simp [he]), cross_mul_dot_lo_of_eq Q lam h he, swap_eq_self he,
        add_sub_cancel_left]
    · rw [if_neg (by simp [he]), cross_mul_dot_lo_of_ne Q lam h he, sub_self]

/-- A dot slides up through a crossing from its right foot. -/
theorem x_tau_left [DecidableEq (Option I)] (s : StendhalTriple lam ν) {p : ℕ} {x y : Option I}
    (hx : s.word[p]? = some x) (hy : s.word[p + 1]? = some y) :
    (xPos Q lam ν p * tauPos Q lam ν p - tauPos Q lam ν p * xPos Q lam ν (p + 1)) * idem Q lam s =
      if x = y ∧ x ≠ none then idem Q lam s else 0 := by
  rw [sub_mul, mul_assoc, tauPos_mul_idem, xPos_mul_tauAt, mul_assoc, xPos_mul_idem,
    tauPos_mul_xAt]
  rcases x with _ | i <;> rcases y with _ | j
  · rw [if_neg (by simp), tauAt_eq_zero_of_red Q s hx hy, zero_mul, mul_zero, sub_zero]
  · obtain ⟨m, hm⟩ := exists_of_getElem?_eq_none hx
    obtain ⟨a, ha, -⟩ := exists_of_getElem?_eq_some hy
    obtain ⟨t, h, rfl⟩ := exists_step_of_pos s (m := m) (a := a) (by rw [ha, hm])
    rw [if_neg (by simp), xAt_blackPos Q s ha, tauAt_up Q h hm, ← hm, h.swapPos_eq,
      xAt_blackPos Q t h.blackPos_strand_target, up_mul_dot, sub_self]
  · obtain ⟨a, ha, -⟩ := exists_of_getElem?_eq_some hx
    obtain ⟨m, hm⟩ := exists_of_getElem?_eq_none hy
    obtain ⟨r, h, rfl⟩ := exists_step_to_of_pos s (m := m) (a := a) (by rw [ha, hm])
    have hp : redPos r.kappa m = p := h.blackPos_strand_target.symm.trans ha
    rw [if_neg (by simp), xAt_eq_zero_of_red Q s hy, ← hp, h.swapPos_eq',
      xAt_eq_zero_of_red Q r (getElem?_redPos r m), mul_zero, zero_mul, sub_zero]
  · obtain ⟨b, hb, rfl⟩ := exists_of_getElem?_eq_some hx
    obtain ⟨c, hc, rfl⟩ := exists_of_getElem?_eq_some hy
    obtain ⟨a, rfl, rfl, h⟩ := exists_adjacent_of_pos s (b := b) (c := c) (by rw [hb, hc])
    rw [tauAt_cross Q h hb, xAt_blackPos Q s hc, ← hb, h.swapPos_eq,
      xAt_blackPos Q (s.swap a) (a := lo a) rfl]
    by_cases he : s.seq (lo a) = s.seq (hi a)
    · rw [if_pos (by simp [he]), swap_eq_self he, ← cross_mul_dot_hi_of_eq Q lam h he,
        add_sub_cancel_left]
    · rw [if_neg (by simp [he]), cross_mul_dot_hi_of_ne Q lam h he, sub_self]

/-- A double crossing of black strands. -/
theorem tau_sq_black (hQ : ∀ i, Q i i = 0) (s : StendhalTriple lam ν) {p : ℕ} {i j : I}
    (hx : s.word[p]? = some (some i)) (hy : s.word[p + 1]? = some (some j)) :
    tauPos Q lam ν p * tauPos Q lam ν p * idem Q lam s =
      Canon.KLR.evalPair (Q i j) (xPos Q lam ν p) (xPos Q lam ν (p + 1)) * idem Q lam s := by
  obtain ⟨b, hb, rfl⟩ := exists_of_getElem?_eq_some hx
  obtain ⟨c, hc, rfl⟩ := exists_of_getElem?_eq_some hy
  obtain ⟨a, rfl, rfl, h⟩ := exists_adjacent_of_pos s (b := b) (c := c) (by rw [hb, hc])
  rw [tauPos_mul_tauPos_mul_idem, evalPair_xPos_mul_idem, tauAt_cross Q h hb,
    xAt_blackPos Q s hb, xAt_blackPos Q s hc, ← hb, h.swapPos_eq,
    tauAt_cross Q (s := s.swap a) h rfl]
  by_cases he : s.seq (lo a) = s.seq (hi a)
  · rw [cross_mul_cross_of_eq Q lam h he, ← he, hQ, KLRAlgebra.evalTwo_zero]
  · exact cross_mul_cross_of_ne Q lam h he

/-- A black strand crossed twice with a red one on its right. -/
theorem tau_sq_black_red (s : StendhalTriple lam ν) {p : ℕ} {i : I} {m : Fin l}
    (hx : s.word[p]? = some (some i)) (hy : redPos s.kappa m = p + 1) :
    tauPos Q lam ν p * tauPos Q lam ν p * idem Q lam s =
      xPos Q lam ν p ^ lam m i * idem Q lam s := by
  obtain ⟨b, hb, rfl⟩ := exists_of_getElem?_eq_some hx
  obtain ⟨r, h, rfl⟩ := exists_step_to_of_pos s (m := m) (a := b) (by rw [hb, hy])
  have hp : redPos r.kappa m = p := h.blackPos_strand_target.symm.trans hb
  rw [tauPos_mul_tauPos_mul_idem, ← xAt_pow_mul_idem, tauAt_down Q h hp, xAt_blackPos Q s hb,
    ← hp, h.swapPos_eq', tauAt_up Q h rfl, up_mul_down, h.seq_eq]

/-- A black strand crossed twice with a red one on its left. -/
theorem tau_sq_red_black (s : StendhalTriple lam ν) {p : ℕ} {i : I} {m : Fin l}
    (hx : redPos s.kappa m = p) (hy : s.word[p + 1]? = some (some i)) :
    tauPos Q lam ν p * tauPos Q lam ν p * idem Q lam s =
      xPos Q lam ν (p + 1) ^ lam m i * idem Q lam s := by
  obtain ⟨b, hb, rfl⟩ := exists_of_getElem?_eq_some hy
  obtain ⟨t, h, rfl⟩ := exists_step_of_pos s (m := m) (a := b) (by rw [hb, hx])
  rw [tauPos_mul_tauPos_mul_idem, ← xAt_pow_mul_idem, tauAt_up Q h hx, xAt_blackPos Q s hb,
    ← hx, h.swapPos_eq, tauAt_down Q h rfl, down_mul_up]

/-- A triple crossing of black strands. -/
theorem tau_braid_black [DecidableEq I] (hQ : ∀ i, Q i i = 0) (s : StendhalTriple lam ν) {p : ℕ}
    {i j n : I} (hx : s.word[p]? = some (some i)) (hy : s.word[p + 1]? = some (some j))
    (hz : s.word[p + 2]? = some (some n)) :
    (tauPos Q lam ν p * tauPos Q lam ν (p + 1) * tauPos Q lam ν p -
        tauPos Q lam ν (p + 1) * tauPos Q lam ν p * tauPos Q lam ν (p + 1)) * idem Q lam s =
      if i = n then Canon.KLR.dividedDiff (Q i j) (xPos Q lam ν p) (xPos Q lam ν (p + 1))
        (xPos Q lam ν (p + 2)) * idem Q lam s else 0 := by
  obtain ⟨b, hb, rfl⟩ := exists_of_getElem?_eq_some hx
  obtain ⟨c, hc, rfl⟩ := exists_of_getElem?_eq_some hy
  obtain ⟨d, hd, rfl⟩ := exists_of_getElem?_eq_some hz
  obtain ⟨a, rfl, rfl, ha⟩ := exists_adjacent_of_pos s (b := b) (c := c) (by rw [hb, hc])
  obtain ⟨a', h', rfl, ha'⟩ := exists_adjacent_of_pos s (b := hi a) (c := d) (by rw [hc, hd])
  have hc' : blackPos s.kappa (lo a') = p + 1 := by rw [h', hc]
  rw [sub_mul, tauPos_mul_tauPos_mul_tauPos_mul_idem, tauPos_mul_tauPos_mul_tauPos_mul_idem,
    dividedDiff_xPos_mul_idem, xAt_blackPos Q s hb, xAt_blackPos Q s hc, xAt_blackPos Q s hd,
    tauAt_cross Q ha hb, tauAt_cross Q ha' hc']
  have e1 : s.swapPos p = s.swap a := by rw [← hb, ha.swapPos_eq]
  have e2 : s.swapPos (p + 1) = s.swap a' := by rw [← hc', ha'.swapPos_eq]
  have e3 : (s.swap a).swapPos (p + 1) = (s.swap a).swap a' := by
    rw [← hc']
    exact Adjacent.swapPos_eq (s := s.swap a) ha'
  have e4 : (s.swap a').swapPos p = (s.swap a').swap a := by
    rw [← hb]
    exact Adjacent.swapPos_eq (s := s.swap a') ha
  rw [e1, e2, e3, e4, tauAt_cross Q (s := s.swap a) ha' hc', tauAt_cross Q (s := s.swap a') ha hb,
    tauAt_cross Q (s := (s.swap a).swap a') ha hb,
    tauAt_cross Q (s := (s.swap a').swap a) ha' hc', ← mul_assoc, ← mul_assoc]
  by_cases h1 : s.seq (lo a) = s.seq (hi a')
  · by_cases h2 : s.seq (lo a) = s.seq (hi a)
    · rw [if_pos h1, ← h2, hQ, braid Q lam s ha ha' h'.symm (fun h => h.2 h2), sub_self,
        KLRAlgebra.divDiff, MvPolynomial.support_zero, Finset.sum_empty]
    · rw [if_pos h1, braid_of_eq Q lam ha ha' h'.symm h1 h2, add_sub_cancel_left]
  · rw [if_neg h1, braid Q lam s ha ha' h'.symm (fun h => h1 h.1), sub_self]

/-- A triple crossing of two black strands with a red one between them. -/
theorem tau_braid_red_middle [DecidableEq I] (s : StendhalTriple lam ν) {p : ℕ} {i n : I}
    {m : Fin l} (hx : s.word[p]? = some (some i)) (hy : redPos s.kappa m = p + 1)
    (hz : s.word[p + 2]? = some (some n)) :
    (tauPos Q lam ν p * tauPos Q lam ν (p + 1) * tauPos Q lam ν p -
        tauPos Q lam ν (p + 1) * tauPos Q lam ν p * tauPos Q lam ν (p + 1)) * idem Q lam s =
      if i = n then (∑ c ∈ Finset.range (lam m i), xPos Q lam ν p ^ c *
        xPos Q lam ν (p + 2) ^ (lam m i - 1 - c)) * idem Q lam s else 0 := by
  obtain ⟨b, hb, rfl⟩ := exists_of_getElem?_eq_some hx
  obtain ⟨d, hd, rfl⟩ := exists_of_getElem?_eq_some hz
  obtain ⟨r, h1, hs1⟩ := exists_step_to_of_pos s (m := m) (a := b) (by rw [hb, hy])
  obtain ⟨t, h2, hs2⟩ := exists_step_of_pos s (m := m) (a := d) (by rw [hy, hd])
  have hp : redPos r.kappa m = p := by rw [← h1.blackPos_strand_target, hs1, hb]
  have hrb : blackPos r.kappa b = p + 1 := by rw [← hs1, h1.blackPos_strand, hp]
  have hrd : blackPos r.kappa d = p + 2 := by
    rw [← h1.blackPos_of_pos_ne' (by omega), hd]
  obtain ⟨a, rfl, rfl, hr⟩ := exists_adjacent_of_pos r (b := b) (c := d) (by rw [hrb, hrd])
  have htb : blackPos t.kappa (lo a) = p := by rw [h2.blackPos_of_pos_ne (by omega), hb]
  have htd : blackPos t.kappa (hi a) = p + 1 := by rw [← hs2, h2.blackPos_strand_target, hy]
  have ht : t.Adjacent a := (adjacent_iff _ _).2 (by rw [htb, htd])
  rw [sub_mul, tauPos_mul_tauPos_mul_tauPos_mul_idem, tauPos_mul_tauPos_mul_tauPos_mul_idem,
    tauAt_down Q h1 hp, tauAt_up Q h2 hy]
  have e1 : s.swapPos p = r := by rw [← hp, h1.swapPos_eq']
  have e2 : s.swapPos (p + 1) = t := by rw [← hy, h2.swapPos_eq]
  have e3 : r.swapPos (p + 1) = r.swap a := by rw [← hrb, hr.swapPos_eq]
  have e4 : t.swapPos p = t.swap a := by rw [← htb, ht.swapPos_eq]
  rw [e1, e2, e3, e4, tauAt_cross Q hr hrb, tauAt_cross Q ht htb, tauAt_up Q (h1.swap a) hp,
    tauAt_down Q (h2.swap a) hy, ← mul_assoc, ← mul_assoc]
  by_cases he : s.seq (lo a) = s.seq (hi a)
  · rw [if_pos he, up_mul_cross_mul_down_of_eq Q lam a h1 h2 hr ht hs1 he, add_sub_cancel_left,
      finsetSum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← xAt_blackPos Q s hb, ← xAt_blackPos Q s hd, ← xPos_mul_idem Q s p,
      ← xPos_mul_idem Q s (p + 2), KLRAlgebra.mul_cut_pow (idem_mul_idem Q lam s)
        (xPos_mul_idem_comm Q s p), (commute_idem_xPos_pow Q s _ _).eq,
      mul_assoc _ (idem Q lam s), KLRAlgebra.mul_cut_pow (idem_mul_idem Q lam s)
        (xPos_mul_idem_comm Q s (p + 2)), (commute_idem_xPos_pow Q s _ _).eq, ← mul_assoc]
  · rw [if_neg he, up_mul_cross_mul_down_of_ne Q lam a h1 h2 hr ht hs1 he, sub_self]

/-- A triple crossing of three strands the first or last of which is red. -/
theorem tau_braid_red_outer (s : StendhalTriple lam ν) {p : ℕ} {x y z : Option I}
    (hx : s.word[p]? = some x) (hy : s.word[p + 1]? = some y) (hz : s.word[p + 2]? = some z)
    (h : x = none ∨ z = none) :
    (tauPos Q lam ν p * tauPos Q lam ν (p + 1) * tauPos Q lam ν p -
        tauPos Q lam ν (p + 1) * tauPos Q lam ν p * tauPos Q lam ν (p + 1)) * idem Q lam s = 0 := by
  have hlt : p + 2 < Multiset.card ν + l := by simpa using (List.getElem?_eq_some_iff.1 hz).1
  rw [sub_mul, sub_eq_zero, tauPos_mul_tauPos_mul_tauPos_mul_idem,
    tauPos_mul_tauPos_mul_tauPos_mul_idem]
  have hl (u : StendhalTriple lam ν) : (u.swapPos p).word[p]? = u.word[p + 1]? :=
    getElem?_swapPos_left u (by omega)
  have hm (u : StendhalTriple lam ν) : (u.swapPos p).word[p + 1]? = u.word[p]? :=
    getElem?_swapPos_right u (by omega)
  have hr (u : StendhalTriple lam ν) : (u.swapPos p).word[p + 2]? = u.word[p + 2]? :=
    getElem?_swapPos_of_ne u (by omega) (by omega)
  have hl' (u : StendhalTriple lam ν) : (u.swapPos (p + 1)).word[p]? = u.word[p]? :=
    getElem?_swapPos_of_ne u (by omega) (by omega)
  have hm' (u : StendhalTriple lam ν) : (u.swapPos (p + 1)).word[p + 1]? = u.word[p + 2]? :=
    getElem?_swapPos_left u (by omega)
  have hr' (u : StendhalTriple lam ν) : (u.swapPos (p + 1)).word[p + 2]? = u.word[p + 1]? :=
    getElem?_swapPos_right u (by omega)
  rcases x with _ | i <;> rcases y with _ | j <;> rcases z with _ | n
  · rw [tauAt_eq_zero_of_red Q s hx hy, tauAt_eq_zero_of_red Q s hy hz]; simp
  · rw [tauAt_eq_zero_of_red Q s hx hy, tauAt_eq_zero_of_red Q ((s.swapPos (p + 1)).swapPos p)
      (by rw [hm, hl', hx]) (by rw [hr, hr', hy])]
    simp
  · rw [tauAt_eq_zero_of_red Q (s.swapPos p) (p := p + 1) (by rw [hm, hx]) (by rw [hr, hz]),
      tauAt_eq_zero_of_red Q (s.swapPos (p + 1)) (p := p) (by rw [hl', hx]) (by rw [hm', hz])]
    simp
  · -- a red strand left of two black ones
    obtain ⟨m, hmp⟩ := exists_of_getElem?_eq_none hx
    obtain ⟨c, hc, -⟩ := exists_of_getElem?_eq_some hy
    obtain ⟨d, hd, -⟩ := exists_of_getElem?_eq_some hz
    obtain ⟨a, rfl, rfl, hs⟩ := exists_adjacent_of_pos s (b := c) (c := d) (by rw [hc, hd])
    obtain ⟨t, h1, hs1⟩ := exists_step_of_pos s (m := m) (a := lo a) (by rw [hc, hmp])
    have htr : redPos t.kappa m = p + 1 := by rw [h1.redPos_target, hmp]
    have htd : blackPos t.kappa (hi a) = p + 2 := by rw [h1.blackPos_of_pos_ne (by omega), hd]
    obtain ⟨u, h2, hs2⟩ := exists_step_of_pos t (m := m) (a := hi a) (by rw [htd, htr])
    have huc : blackPos u.kappa (lo a) = p := by
      rw [h2.blackPos_of_ne (hs2 ▸ KLRAlgebra.lo_ne_hi a), ← hs1, h1.blackPos_strand_target, hmp]
    have hud : blackPos u.kappa (hi a) = p + 1 := by
      rw [← hs2, h2.blackPos_strand_target, htr]
    have hu : u.Adjacent a := (adjacent_iff _ _).2 (by rw [huc, hud])
    have e1 : s.swapPos p = t := by rw [← hmp, h1.swapPos_eq]
    have e2 : t.swapPos (p + 1) = u := by rw [← htr, h2.swapPos_eq]
    have e3 : s.swapPos (p + 1) = s.swap a := by rw [← hc, hs.swapPos_eq]
    have e4 : (s.swap a).swapPos p = t.swap a := by rw [← hmp]; exact (h1.swap a).swapPos_eq
    rw [e1, e2, e3, e4, tauAt_up Q h1 hmp, tauAt_up Q h2 htr, tauAt_cross Q hu huc,
      tauAt_cross Q hs hc, tauAt_up Q (h1.swap a) hmp, tauAt_up Q (h2.swap a) htr,
      ← mul_assoc, ← mul_assoc]
    exact (up_mul_up_mul_cross Q lam a h1 h2 hs hu hs1).symm
  · rw [tauAt_eq_zero_of_red Q s hy hz, tauAt_eq_zero_of_red Q ((s.swapPos p).swapPos (p + 1))
      (by rw [hl', hl, hy]) (by rw [hm', hr, hz])]
    simp
  · simp at h
  · -- a red strand right of two black ones
    obtain ⟨c, hc, -⟩ := exists_of_getElem?_eq_some hx
    obtain ⟨d, hd, -⟩ := exists_of_getElem?_eq_some hy
    obtain ⟨m, hmp⟩ := exists_of_getElem?_eq_none hz
    obtain ⟨a, rfl, rfl, hu⟩ := exists_adjacent_of_pos s (b := c) (c := d) (by rw [hc, hd])
    obtain ⟨t, h2, hs2⟩ := exists_step_to_of_pos s (m := m) (a := hi a) (by rw [hd, hmp])
    have htr : redPos t.kappa m = p + 1 := by
      rw [← h2.blackPos_strand_target, hs2, hd]
    have htc : blackPos t.kappa (lo a) = p := by rw [← h2.blackPos_of_pos_ne' (by omega), hc]
    obtain ⟨r, h1, hs1⟩ := exists_step_to_of_pos t (m := m) (a := lo a) (by rw [htc, htr])
    have hrr : redPos r.kappa m = p := by rw [← h1.blackPos_strand_target, hs1, htc]
    have hrc : blackPos r.kappa (lo a) = p + 1 := by rw [← hs1, h1.blackPos_strand, hrr]
    have hrd : blackPos r.kappa (hi a) = p + 2 := by
      rw [← h1.blackPos_of_ne (hs1 ▸ (KLRAlgebra.lo_ne_hi a).symm), ← hs2, h2.blackPos_strand, htr]
    have hr : r.Adjacent a := (adjacent_iff _ _).2 (by rw [hrc, hrd])
    have e1 : s.swapPos p = s.swap a := by rw [← hc, hu.swapPos_eq]
    have e2 : (s.swap a).swapPos (p + 1) = t.swap a := by
      rw [← htr]; exact (h2.swap a).swapPos_eq'
    have e3 : s.swapPos (p + 1) = t := by rw [← htr, h2.swapPos_eq']
    have e4 : t.swapPos p = r := by rw [← hrr, h1.swapPos_eq']
    rw [e1, e2, e3, e4, tauAt_cross Q hu hc, tauAt_down Q (h2.swap a) htr,
      tauAt_down Q (h1.swap a) hrr, tauAt_down Q h2 htr, tauAt_down Q h1 hrr,
      tauAt_cross Q hr hrc, ← mul_assoc, ← mul_assoc]
    exact down_mul_down_mul_cross Q lam a h1 h2 hr hu hs1
  · simp at h

end StendhalAlgebra

end KLR

end
