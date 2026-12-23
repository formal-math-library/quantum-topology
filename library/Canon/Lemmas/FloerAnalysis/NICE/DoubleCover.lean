/-
The double cover of a dart map branched in one bigon, and the positive domains with one bigon.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Square
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

/-!
# Positive domains with one bigon

A double cover of a dart map is given by a cochain `c` on edges with values modulo two.  A chain of
squares crossing opposite sides leads from a bigon to a region outside the domain; the cover cut
along it makes the bigon into a square and keeps the other regions of the domain squares.  So a
positive domain with one bigon and two corners lifts to a rectangle that the deck transformation
turns by a half turn.

## Main statements

* `FloerAnalysis.DartMap.exists_branchCut`: the cut.
* `FloerAnalysis.DartMap.eq_bigon`: a domain with one bigon and two corners is such a quotient
  of a rectangle.
-/

namespace FloerAnalysis

namespace DartMap

variable {H : Type*}

/-- The double cover of a dart map with monodromy `c` on edges. -/
def doubleCover (M : DartMap H) (c : H → ZMod 2) (hc : ∀ h, c (M.flip h) = c h) :
    DartMap (H × ZMod 2) where
  rot := M.rot.prodCongr (Equiv.refl _)
  flip :=
    Function.Involutive.toPerm (fun a : H × ZMod 2 => (M.flip a.1, a.2 + c a.1)) fun a => by
      have : c a.1 + c a.1 = 0 := CharTwo.add_self_eq_zero _
      simp [M.flip_flip, hc, add_assoc, this]
  colour a := M.colour a.1
  rot_four a := Prod.ext (M.rot_four a.1) rfl
  rot_rot_ne a e := M.rot_rot_ne a.1 (congrArg Prod.fst e)
  flip_flip a := Function.Involutive.toPerm_involutive _ a
  flip_ne a e := M.flip_ne a.1 (congrArg Prod.fst e)
  colour_rot a := M.colour_rot a.1
  colour_flip a := M.colour_flip a.1

section Cover

variable (M : DartMap H) (c : H → ZMod 2) (hc : ∀ h, c (M.flip h) = c h)

theorem doubleCover_rot (a : H × ZMod 2) :
    (M.doubleCover c hc).rot a = (M.rot a.1, a.2) := rfl

theorem doubleCover_next (a : H × ZMod 2) :
    (M.doubleCover c hc).next a = (M.next a.1, a.2 + c a.1) := rfl

theorem doubleCover_east (a : H × ZMod 2) :
    (M.doubleCover c hc).east a = (M.east a.1, a.2 + c a.1) := rfl

theorem doubleCover_north (a : H × ZMod 2) :
    (M.doubleCover c hc).north a = (M.north a.1, a.2 + c (M.rot a.1)) := rfl

theorem fst_doubleCover_pos (a : H × ZMod 2) (j s : ℕ) :
    ((M.doubleCover c hc).pos a j s).1 = M.pos a.1 j s := by
  induction s with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih => rw [pos_succ_left, doubleCover_east, ih, ← pos_succ_left]
  | succ s ih => rw [pos_succ_right, doubleCover_north, ih, ← pos_succ_right]

/-- A shift of the sheet commutes with developing. -/
theorem doubleCover_pos_add (a : H × ZMod 2) (r : ZMod 2) (j s : ℕ) :
    (M.doubleCover c hc).pos (a.1, a.2 + r) j s =
      (((M.doubleCover c hc).pos a j s).1, ((M.doubleCover c hc).pos a j s).2 + r) := by
  induction s with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih => simp only [pos_succ_left, ih, doubleCover_east, add_right_comm]
  | succ s ih => simp only [pos_succ_right, ih, doubleCover_north, add_right_comm]

theorem fst_doubleCover_east_iterate (a : H × ZMod 2) (m : ℕ) :
    ((M.doubleCover c hc).east^[m] a).1 = M.east^[m] a.1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      doubleCover_east, ih]

end Cover

variable {M : DartMap H} {D : H → ℤ}

open Classical in
/-- The indicator modulo two of a dart. -/
noncomputable def dartMark (g h : H) : ZMod 2 :=
  if h = g then 1 else 0

/-- From a bigon of the domain a chain of squares leads out of the domain, and cutting along it
gives a double cover in which all regions of the domain are squares. -/
theorem exists_branchCut [Finite H] (hD : M.IsFaceConstant D) {b : H}
    (hb : M.next (M.next b) = b) (hb0 : 0 < D b)
    (hsq : ∀ k, 0 < D k → M.IsSquareAt k ∨ k = b ∨ k = M.next b)
    (hnn : ∀ k, 0 ≤ D k) :
    ∃ (c : H → ZMod 2) (hc : ∀ h, c (M.flip h) = c h),
      (∀ a : H × ZMod 2, 0 < D a.1 → (M.doubleCover c hc).IsSquareAt a) ∧
        c b + c (M.next b) = 1 := by
  classical
  set f : Equiv.Perm H := M.next * M.next * M.flip with hf
  set g : ℕ → H := fun i => f^[i] b with hg
  have g0 : g 0 = b := rfl
  have gsucc : ∀ i, g (i + 1) = M.next (M.next (M.flip (g i))) := fun i =>
    Function.iterate_succ_apply' _ _ _
  have hcol : ∀ i, M.colour (g i) = M.colour b := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [gsucc, colour_next, colour_next, Bool.not_not, colour_flip, ih]
  have hcolnext : ∀ i, M.flip (g i) ≠ M.next b := fun i e => by
    have := congrArg M.colour e
    simp [colour_flip, hcol, colour_next] at this
  have hex : ∃ i, D (M.flip (g i)) = 0 ∨ M.flip (g i) = b := by
    obtain ⟨p, hp⟩ : ∃ p, orderOf f = p + 1 :=
      ⟨orderOf f - 1, (Nat.succ_pred_eq_of_pos (orderOf_pos f)).symm⟩
    refine ⟨p, Or.inr (M.next.injective (M.next.injective ?_))⟩
    rw [← gsucc, hb, hg]
    show f^[p + 1] b = b
    rw [← hp, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  obtain ⟨n, hn, hmin⟩ : ∃ n, (D (M.flip (g n)) = 0 ∨ M.flip (g n) = b) ∧
      ∀ i < n, ¬ (D (M.flip (g i)) = 0 ∨ M.flip (g i) = b) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hmid : ∀ i < n, 0 < D (M.flip (g i)) ∧ M.IsSquareAt (M.flip (g i)) := by
    intro i hi
    have h1 := hmin i hi
    simp only [not_or] at h1
    have h0 : 0 < D (M.flip (g i)) := lt_of_le_of_ne (hnn _) (Ne.symm h1.1)
    rcases hsq _ h0 with e | e | e
    exacts [⟨h0, e⟩, absurd e h1.2, absurd e (hcolnext i)]
  have hend : D (M.flip (g n)) = 0 := by
    rcases hn with e | e
    · exact e
    exfalso
    have hpal : ∀ i ≤ n, M.flip (g (n - i)) = g i := by
      intro i
      induction i with
      | zero => intro _; rw [g0]; simpa using e
      | succ i ih =>
        intro hi
        obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
        have hm' : n - (i + 1) = m := by omega
        have e2 := ih (by omega)
        rw [hm, gsucc] at e2
        rw [hm', gsucc, ← e2, M.flip_flip]
        exact ((hmid m (by omega)).2.1).symm
    obtain ⟨i, hi⟩ : ∃ i, n = i + i ∨ n = i + i + 1 := ⟨n / 2, by omega⟩
    rcases hi with hi | hi
    · have := hpal i (by omega)
      rw [show n - i = i by omega] at this
      exact M.flip_ne _ this
    · have := hpal i (by omega)
      rw [show n - i = i + 1 by omega] at this
      have e2 : M.next (M.next (M.flip (g i))) = M.flip (g i) := by
        rw [← gsucc]; rw [← this, M.flip_flip]
      exact (hmid i (by omega)).2.2 e2
  refine ⟨fun h => ∑ i ∈ Finset.range (n + 1), (dartMark (g i) h + dartMark (M.flip (g i)) h),
    fun h => Finset.sum_congr rfl fun i _ => ?_, ?_⟩
  · have key : ∀ q, dartMark (M.flip q) h = dartMark q (M.flip h) := fun q => by
      simp only [dartMark]
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · rw [e, M.flip_flip]
      · rw [← e, M.flip_flip]
    rw [← key, ← key (M.flip (g i)), M.flip_flip, add_comm]
  set c : H → ZMod 2 :=
    fun h => ∑ i ∈ Finset.range (n + 1), (dartMark (g i) h + dartMark (M.flip (g i)) h) with hcd
  have face : ∀ m : H → ZMod 2, (∀ i < n, m (M.flip (g i)) = m (g (i + 1))) →
      ∑ i ∈ Finset.range (n + 1), (m (g i) + m (M.flip (g i))) =
        m (g 0) + m (M.flip (g n)) := by
    intro m hm
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun i => m (g i)),
      Finset.sum_range_succ (fun i => m (M.flip (g i))),
      Finset.sum_congr rfl fun i hi => hm i (Finset.mem_range.1 hi)]
    have := CharTwo.add_self_eq_zero (∑ k ∈ Finset.range n, m (g (k + 1)))
    linear_combination this
  have hbig : c b + c (M.next b) = 1 := by
    simp only [hcd, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((face
      (fun q => dartMark q b + dartMark q (M.next b)) fun i _ => ?_).trans ?_)
    · ring
    · rw [gsucc]
      have : ∀ x y, dartMark (M.next (M.next y)) x = dartMark y (M.next.symm (M.next.symm x)) :=
        fun x y => if_congr ⟨fun e => by simp [e], fun e => by simp [← e]⟩ rfl rfl
      have hs : M.next.symm (M.next.symm b) = b := by
        rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, hb]
      have hs' : M.next.symm (M.next.symm (M.next b)) = M.next b := by
        rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, hb]
      rw [this, this, hs, hs']
    · have n1 : M.flip (g n) ≠ b := fun e => by rw [e] at hend; omega
      have n2 : M.next b ≠ b := fun e => by
        have := congrArg M.colour e; simp [colour_next] at this
      simp [dartMark, g0, n1.symm, (hcolnext n).symm, n2]
  refine ⟨fun a ha => ?_, hbig⟩
  obtain ⟨k, r⟩ := a
  show (M.doubleCover c _).IsSquareAt (k, r)
  have hbne : M.next b ≠ b := fun e => by
    have := congrArg M.colour e; simp [colour_next] at this
  rcases hsq k ha with ⟨h4, h2⟩ | rfl | rfl
  · have hsum : c k + c (M.next k) + c (M.next (M.next k)) +
        c (M.next (M.next (M.next k))) = 0 := by
      simp only [hcd, ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((face
        (fun q => dartMark q k + dartMark q (M.next k) + dartMark q (M.next (M.next k)) +
          dartMark q (M.next (M.next (M.next k)))) fun i _ => ?_).trans ?_)
      · ring
      · rw [gsucc]
        have : ∀ x y, dartMark (M.next (M.next y)) (M.next (M.next x)) = dartMark y x :=
          fun x y => if_congr (by simp) rfl rfl
        have p1 := this (M.next (M.next k)) (M.flip (g i))
        have p2 := this (M.next (M.next (M.next k))) (M.flip (g i))
        rw [h4] at p1 p2
        rw [p1, p2, this k, this (M.next k)]
        ring
      · have nb : ∀ j : ℕ, M.next^[j] k ≠ b := fun j e => by
          apply h2
          have hcomm : M.next^[j] (M.next (M.next k)) = M.next (M.next (M.next^[j] k)) := by
            simp only [← Function.iterate_succ_apply, ← Function.iterate_succ_apply']
          apply (M.next.injective.iterate j)
          rw [hcomm, e, hb]
        have nd : ∀ j : ℕ, M.next^[j] k ≠ M.flip (g n) := fun j e => by
          have : ∀ j : ℕ, D (M.next^[j] k) = D k := by
            intro j
            induction j with
            | zero => rfl
            | succ j ih => rw [Function.iterate_succ_apply', hD, ih]
          rw [← this j, e, hend] at ha
          omega
        have q0 := nb 0
        have q1 := nb 1
        have q2 := nb 2
        have q3 := nb 3
        have r0 := nd 0
        have r1 := nd 1
        have r2 := nd 2
        have r3 := nd 3
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at *
        simp [dartMark, g0, q0, q1, q2, q3, r0, r1, r2, r3]
    constructor
    · simp only [doubleCover_next, h4, Prod.mk.injEq, true_and]
      linear_combination hsum
    · exact fun e => h2 (congrArg Prod.fst e)
  · constructor
    · simp only [doubleCover_next, hb, Prod.mk.injEq, true_and]
      linear_combination CharTwo.add_self_eq_zero (c k + c (M.next k))
    · intro e
      simp only [doubleCover_next, hb, Prod.mk.injEq, true_and, add_assoc, hbig] at e
      simp at e
  · constructor
    · simp only [doubleCover_next, hb, Prod.mk.injEq, true_and]
      linear_combination CharTwo.add_self_eq_zero (c b + c (M.next b))
    · intro e
      simp only [doubleCover_next, hb, Prod.mk.injEq, true_and, add_assoc,
        add_comm (c (M.next b)) (c b), hbig] at e
      simp at e

/-- A half turn commutes with developing backwards: the rectangle read from the dart opposite to
its far corner is the same rectangle turned by a half turn. -/
theorem Rectangle.pos_rot_rot {h : H} {L n : ℕ} (hR : Rectangle M h L n) {j s : ℕ}
    (hj : j ≤ L) (hs : s ≤ n) :
    M.pos (M.rot (M.rot (M.pos h L n))) j s = M.rot (M.rot (M.pos h (L - j) (n - s))) := by
  induction s with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pos_succ_left, ih (Nat.le_of_succ_le hj), Nat.sub_zero,
        show L - j = L - (j + 1) + 1 by omega, ← hR.east_pos (L - (j + 1)) (by omega) n le_rfl,
        east_apply, east_apply, M.rot_four, M.flip_flip]
  | succ s ih =>
    rw [pos_succ_right, ih (Nat.le_of_succ_le hs), show n - s = n - (s + 1) + 1 by omega,
      pos_succ_right, north_apply, north_apply, M.rot_four, M.flip_flip]

open Classical in
/-- A non-negative domain with one bigon, all other regions squares, and two units on marked
quadrants is the image of a rectangle of a double cover, which the deck transformation turns by a
half turn. -/
theorem eq_bigon [Fintype H] {C : H → Prop} (hD : M.IsFaceConstant D) (hnn : ∀ k, 0 ≤ D k)
    {b : H} (hb : M.next (M.next b) = b) (hb0 : 0 < D b)
    (hsq : ∀ k, 0 < D k → M.IsSquareAt k ∨ k = b ∨ k = M.next b)
    (hCrot : ∀ k, C (M.rot k) ↔ C k) (hbal : ∀ k, ¬ C k → M.Balanced D k)
    (htip : ∀ k, C k → ∃ q, M.AtVertex k q ∧ M.IsTip D q)
    (hline : ∀ k, ∃ m : ℕ, C (M.east^[m] k) ∨ (D (M.east^[m] k) = 0 ∧
      D (M.rot (M.east^[m] k)) = 0 ∧ D (M.rot (M.rot (M.east^[m] k))) = 0 ∧
      D (M.rot (M.rot (M.rot (M.east^[m] k)))) = 0))
    (htwo : ∑ k with C k, D k ≤ 2) {h : H} (hC : C h) (ht : M.IsTip D h) :
    ∃ (c : H → ZMod 2) (hc : ∀ k, c (M.flip k) = c k) (L n : ℕ),
      Rectangle (M.doubleCover c hc) (h, 0) L n ∧
      (∀ a : H × ZMod 2, D a.1 = (M.doubleCover c hc).indicator (h, 0) L n a) ∧
      (∀ j ≤ L, ∀ s ≤ n, (M.doubleCover c hc).pos (h, 1) j s =
        (M.doubleCover c hc).rot ((M.doubleCover c hc).rot
          ((M.doubleCover c hc).pos (h, 0) (L - j) (n - s)))) ∧
      (∀ k, C k ↔ M.AtVertex h k ∨ M.AtVertex (M.pos h L 0) k) ∧
      ¬ M.AtVertex h (M.pos h L 0) ∧
      M.IsTip D (M.rot (M.pos h L 0)) := by
  obtain ⟨c, hc, hcsq, -⟩ := exists_branchCut hD hb hb0 hsq hnn
  refine ⟨c, hc, ?_⟩
  set N := M.doubleCover c hc with hN
  have tipUp : ∀ q r, M.IsTip D q → N.IsTip (fun a => D a.1) (q, r) := fun q r hq => hq
  have hS : IsSquareDomain N (fun a => C a.1) (fun a => D a.1) := by
    refine ⟨fun a => hD a.1, fun a => hnn a.1, hcsq, fun a => hCrot a.1,
      fun a ha => hbal a.1 ha, fun a ha => ?_⟩
    obtain ⟨q, hq, hqt⟩ := htip a.1 ha
    rcases hq with rfl | rfl | rfl | rfl
    exacts [Or.inl (tipUp _ a.2 hqt), Or.inr (Or.inl (tipUp _ a.2 hqt)),
      Or.inr (Or.inr (Or.inl (tipUp _ a.2 hqt))), Or.inr (Or.inr (Or.inr (tipUp _ a.2 hqt)))]
  have hline' : ∀ a, ∃ m : ℕ, C (N.east^[m] a).1 ∨ (D (N.east^[m] a).1 = 0 ∧
      D (N.rot (N.east^[m] a)).1 = 0 ∧ D (N.rot (N.rot (N.east^[m] a))).1 = 0 ∧
      D (N.rot (N.rot (N.rot (N.east^[m] a)))).1 = 0) := fun a => by
    obtain ⟨m, hm⟩ := hline a.1
    refine ⟨m, ?_⟩
    simpa only [hN, doubleCover_rot, fst_doubleCover_east_iterate] using hm
  have hfour : ∑ a with C (a : H × ZMod 2).1, D a.1 ≤ 4 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_filter]
    push_cast
    linarith
  obtain ⟨L, n, hR, hind, hcor, tL, tT, tN⟩ :=
    eq_indicator hS hline' hfour (h := (h, 0)) hC (tipUp h 0 ht)
  obtain ⟨h1, h2, h3, h4⟩ := ht
  -- the other lift of the first corner is opposite to it
  have hopp : N.rot (N.rot (N.pos (h, 0) L n)) = (h, 1) := by
    obtain ⟨a, e, ha, he, hat⟩ := (hcor (h, 1)).1 hC
    have hcol : ∀ (p : H × ZMod 2) (q : ℕ × ℕ), N.colour (N.pos p q.1 q.2) = N.colour p :=
      fun p q => colour_pos N p _ _
    rcases hat with w | w | w | w
    · rcases ha with rfl | rfl <;> rcases he with rfl | rfl
      · simp [Prod.ext_iff] at w
      · have := tN.2.1; rw [← w] at this; simp [hN, doubleCover_rot, M.rot_four, h1] at this
      · have := tL.2.2.2; rw [← w] at this; simp [hN, doubleCover_rot, M.rot_four, h1] at this
      · have := tT.1; rw [← w] at this; simp [hN, doubleCover_rot, h3] at this
    · have := congrArg N.colour w
      rw [colour_rot, hcol _ (a, e)] at this
      simp [hN, doubleCover] at this
    · rcases ha with rfl | rfl <;> rcases he with rfl | rfl
      · have := congrArg Prod.fst w
        simp only [hN, doubleCover_rot] at this
        exact absurd this.symm (M.rot_rot_ne h)
      · have := tN.2.2.2; rw [N.rot_four] at this; simp [← w, h1] at this
      · have := tL.2.1; simp [← w, h1] at this
      · exact w.symm
    · have := congrArg N.colour w
      rw [colour_rot, colour_rot, colour_rot, hcol _ (a, e)] at this
      simp [hN, doubleCover] at this
  have hsym : ∀ j ≤ L, ∀ s ≤ n,
      N.pos (h, 1) j s = N.rot (N.rot (N.pos (h, 0) (L - j) (n - s))) := fun j hj s hs => by
    rw [← hopp]; exact hR.pos_rot_rot hj hs
  -- the two remaining corners lie over one vertex
  have hLn : (N.pos (h, 0) 0 n).1 = M.rot (M.rot (N.pos (h, 0) L 0).1) := by
    have e1 := hsym L le_rfl 0 (Nat.zero_le _)
    have e2 := M.doubleCover_pos_add c hc (h, 0) 1 L 0
    rw [zero_add, ← hN, e1, Nat.sub_self, Nat.sub_zero] at e2
    have := congrArg (fun a => M.rot (M.rot a)) (congrArg Prod.fst e2)
    simpa [hN, doubleCover_rot, M.rot_four] using this
  have hPL : (N.pos (h, 0) L 0).1 = M.pos h L 0 := fst_doubleCover_pos M c hc _ _ _
  have down : ∀ p q : H × ZMod 2, N.AtVertex p q → M.AtVertex p.1 q.1 := by
    rintro p q (rfl | rfl | rfl | rfl) <;> simp [AtVertex, hN, doubleCover_rot]
  have hCiff : ∀ k, C k ↔ M.AtVertex h k ∨ M.AtVertex (M.pos h L 0) k := by
    intro k
    constructor
    · intro hk
      obtain ⟨a, e, ha, he, hat⟩ := (hcor (k, 0)).1 hk
      have hat' := down _ _ hat
      rcases ha with rfl | rfl <;> rcases he with rfl | rfl
      · exact Or.inl hat'
      · rw [hLn, hPL] at hat'
        exact Or.inr ((M.atVertex_refl _).rot.rot.trans hat')
      · rw [hPL] at hat'; exact Or.inr hat'
      · refine Or.inl (AtVertex.trans ?_ hat')
        have := congrArg Prod.fst hopp
        simp only [hN, doubleCover_rot] at this
        have e' := (M.atVertex_refl (N.pos (h, 0) a e).1).rot.rot
        rw [hN] at e' ⊢
        rw [this] at e'
        exact e'.symm
    · rintro (hk | hk)
      · exact (hk.iff hCrot).2 hC
      · refine (hk.iff hCrot).2 ?_
        rw [← hPL]
        exact (hcor (N.pos (h, 0) L 0)).2
          ⟨L, 0, Or.inr rfl, Or.inl rfl, N.atVertex_refl _⟩
  have tL' : M.IsTip D (M.rot (M.pos h L 0)) := by
    rw [← hPL]; exact tL
  refine ⟨L, n, hR, fun a => congrFun hind a, hsym, hCiff, ?_, tL'⟩
  rintro (e | e | e | e)
  · rw [e] at tL'; have := tL'.1; omega
  · have := congrArg M.colour e; simp [colour_rot, colour_pos] at this
  · rw [e] at tL'; have := tL'.1; omega
  · have := congrArg M.colour e; simp [colour_rot, colour_pos] at this

end DartMap

end FloerAnalysis
