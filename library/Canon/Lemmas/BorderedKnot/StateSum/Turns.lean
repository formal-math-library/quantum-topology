/-
Turns of a sliced diagram, and maxima along a climbing choice.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Rows
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Kauffman's state weights at turns

A maximum creates the interval between its two strands, which must be occupied, and the two
intervals beside it are one region, occupied at most once.  A minimum joins the intervals beside
it.  A maximum keeps the state weights a power of `u` times the minors of normalised potentials;
minima are treated in `Canon.Lemmas.BorderedKnot.StateSum.Minima`.

## Main results

* `BorderedKnot.StateSum.Climbed.max`: a maximum.
-/

namespace BorderedKnot.StateSum

open Finset

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The position in the longer line of a position beside the turn at `p`. -/
def skip (p q : ℕ) : ℕ := if q < p then q else q + 2

/-- The position in the shorter line of a position beside the turn at `p`. -/
def drop (p j : ℕ) : ℕ := if j ≤ p then j else j - 2

/-- The state weights below a maximum between the strands `p` and `p + 1`. -/
def maxOp (p : ℕ) (G : Finset ℕ → R) (x : Finset ℕ) : R :=
  if p + 1 ∈ x ∧ ¬(p ∈ x ∧ p + 2 ∈ x) then G ((x.erase (p + 1)).image (drop p)) else 0

/-- The state weights below a minimum between the strands `p` and `p + 1`. -/
def minOp (p : ℕ) (G : Finset ℕ → R) (x : Finset ℕ) : R :=
  if p ∈ x then G (insert p (insert (p + 2) ((x.erase p).image (skip p))))
  else G (insert p (x.image (skip p))) + G (insert (p + 2) (x.image (skip p)))

/-- The line `B` is the line `S` with a turn between its strands `p` and `p + 1`. -/
structure CapRel (S B : Line) (p : ℕ) : Prop where
  le : p ≤ S.m
  m_eq : B.m = S.m + 2
  up_turn : B.up (p + 1) = !B.up p
  up_other : ∀ q, q < S.m → B.up (skip p q) = S.up q

/-- The downward strand of a turn. -/
def CapRel.dn {S B : Line} {p : ℕ} (_ : CapRel S B p) : ℕ := if B.up p then p + 1 else p

/-- The upward strand of a turn. -/
def CapRel.upn {S B : Line} {p : ℕ} (_ : CapRel S B p) : ℕ := if B.up p then p else p + 1

/-- The gauge right of a turn. -/
theorem CapRel.gauge_right {S B : Line} {p : ℕ} (h : CapRel S B p) (u : Rˣ) {j : ℕ} (hj : p ≤ j) :
    gauge u B (j + 2) = gauge u S j := by
  rw [gauge, gauge, prod_Ico_eq_prod_range, prod_Ico_eq_prod_range, h.m_eq,
    show S.m + 2 - (j + 2) = S.m - j by omega]
  refine prod_congr rfl fun i hi => ?_
  rw [← h.up_other (j + i) (by have := mem_range.1 hi; omega), skip, if_neg (by omega),
    show j + 2 + i = j + i + 2 by omega]

/-- The two factors of a turn. -/
theorem gaugeFactor_mul_not (u : Rˣ) (b : Bool) : gaugeFactor u b * gaugeFactor u (!b) = -1 := by
  cases b <;> simp [gaugeFactor]

/-- The gauge left of a turn. -/
theorem CapRel.gauge_left {S B : Line} {p : ℕ} (h : CapRel S B p) (u : Rˣ) {j : ℕ} (hj : j ≤ p) :
    gauge u B j = -gauge u S j := by
  have hp : gauge u B p = -gauge u S p := by
    have := h.le
    have := h.m_eq
    rw [gauge_eq_mul u B (by omega), gauge_eq_mul u B (j := p + 1) (by omega),
      h.gauge_right u le_rfl, h.up_turn, ← mul_assoc, gaugeFactor_mul_not, neg_one_mul]
  induction hn : p - j generalizing j with
  | zero => rwa [show j = p by omega]
  | succ n ih =>
    have := h.le
    have := h.m_eq
    rw [gauge_eq_mul u B (by omega), gauge_eq_mul u S (by omega), ih (by omega) (by omega),
      ← h.up_other j (by omega), skip, if_pos (by omega), mul_neg]

/-- The gauge is a power of `u` up to the parity of the downward strands to the right. -/
theorem exists_gauge_eq (u : Rˣ) (L : Line) (j : ℕ) :
    ∃ z : ℤ, gauge u L j =
      (-1) ^ ((Ico j L.m).filter fun q => L.up q = false).card * u ^ z := by
  induction hn : L.m - j generalizing j with
  | zero => exact ⟨0, by simp [gauge, Ico_eq_empty_of_le (show L.m ≤ j by omega)]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih (j + 1) (by omega)
    rw [gauge_eq_mul u L (by omega), hz, ← insert_Ico_add_one_left_eq_Ico (show j < L.m by omega),
      filter_insert]
    cases hj : L.up j
    · refine ⟨z - 1, ?_⟩
      rw [if_pos rfl, card_insert_of_notMem (by simp), pow_succ, zpow_sub, zpow_one]
      simp [gaugeFactor, mul_comm, mul_assoc, mul_left_comm]
    · refine ⟨z + 1, ?_⟩
      rw [if_neg (by simp), zpow_add, zpow_one]
      simp [gaugeFactor, mul_comm, mul_assoc]

/-- The rows of the downward strands right of `p` come first. -/
theorem Rows.lt_card_iff {L : Line} {k : ℕ} {pos : Fin k → ℕ} {U : Fin k → ℕ → R}
    (h : Rows u L pos U) (p : ℕ) (a : Fin k) :
    (a : ℕ) < (univ.filter fun b => p ≤ pos b).card ↔ p ≤ pos a := by
  constructor
  · intro hlt
    by_contra hne
    have hsub : (univ.filter fun b => p ≤ pos b) ⊆ Iio a := fun b hb =>
      mem_Iio.2 (lt_of_not_ge fun hab => hne ((mem_filter.1 hb).2.trans (h.anti.antitone hab)))
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro hp
    have hsub : Iic a ⊆ univ.filter fun b => p ≤ pos b := fun b hb =>
      mem_filter.2 ⟨mem_univ b, hp.trans (h.anti.antitone (mem_Iic.1 hb))⟩
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- The gauge at `p` from the rows right of it. -/
theorem Rows.exists_gauge_eq {L : Line} {k : ℕ} {pos : Fin k → ℕ} {U : Fin k → ℕ → R}
    (h : Rows u L pos U) (p : ℕ) :
    ∃ z : ℤ, gauge u L p = (-1) ^ (univ.filter fun b => p ≤ pos b).card * u ^ z := by
  have hset : (univ.filter fun b => p ≤ pos b).image pos =
      (Ico p L.m).filter fun q => L.up q = false := by
    ext q
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨hb, h.lt b⟩, h.down b⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      obtain ⟨b, rfl⟩ := h.exists_pos q h₂ h₃
      exact ⟨b, h₁, rfl⟩
  rw [← card_image_of_injective _ h.anti.injective, hset]
  exact StateSum.exists_gauge_eq u L p

/-- The colour beside a turn, for potentials that are antisymmetric at it. -/
theorem CapRel.colour_skip {S B : Line} {p : ℕ} (h : CapRel S B p) (v w : ℕ → R)
    (hleft : ∀ j, j ≤ p → v j = -w j) (hright : ∀ j, p ≤ j → v (j + 2) = w j) {q : ℕ}
    (hq : q < S.m) : colour u B v (skip p q) = colour u S w q := by
  rw [colour, colour, h.up_other q hq]
  by_cases hqp : q < p
  · rw [skip, if_pos hqp, h.gauge_left u (show q + 1 ≤ p by omega), hleft q (by omega),
      hleft (q + 1) (by omega), Units.val_neg]
    split_ifs <;> ring
  · rw [skip, if_neg hqp, show q + 2 + 1 = q + 1 + 2 by omega,
      h.gauge_right u (show p ≤ q + 1 by omega), hright q (by omega), hright (q + 1) (by omega)]

/-- The strands of a turn among the strands of the longer line. -/
theorem CapRel.eq_or_exists_skip {S B : Line} {p : ℕ} (h : CapRel S B p) {r : ℕ} (hr : r < B.m) :
    r = h.dn ∨ r = h.upn ∨ ∃ q < S.m, skip p q = r := by
  have := h.le
  have := h.m_eq
  rcases lt_or_ge r p with hrp | hrp
  · exact Or.inr (Or.inr ⟨r, by omega, if_pos hrp⟩)
  rcases lt_or_ge (p + 1) r with hrp' | hrp'
  · exact Or.inr (Or.inr ⟨r - 2, by omega, by rw [skip, if_neg (by omega)]; omega⟩)
  unfold CapRel.dn CapRel.upn
  split_ifs <;> omega

/-- The directions and the places of the two strands of a turn. -/
theorem CapRel.turn {S B : Line} {p : ℕ} (h : CapRel S B p) :
    B.up h.dn = false ∧ B.up h.upn = true ∧ h.dn < B.m ∧ h.upn < B.m ∧
      (h.dn = p ∨ h.dn = p + 1) ∧ (h.upn = p ∨ h.upn = p + 1) := by
  have := h.le
  have := h.m_eq
  cases hb : B.up p <;> simp [CapRel.dn, CapRel.upn, hb, h.up_turn] <;> omega

/-- A strand beside a turn is neither of its strands. -/
theorem CapRel.skip_ne {S B : Line} {p : ℕ} (h : CapRel S B p) (q : ℕ) :
    skip p q ≠ h.dn ∧ skip p q ≠ h.upn := by
  obtain ⟨-, -, -, -, h₁, h₂⟩ := h.turn
  unfold skip
  split_ifs <;> omega

/-- A position beside a turn determines its position in the shorter line. -/
theorem skip_strictMono (p : ℕ) : StrictMono (skip p) := by
  intro a b hab
  unfold skip
  split_ifs <;> omega

/-- A sign that changes at `s` places. -/
theorem prod_neg_one_lt {n s : ℕ} (hs : s ≤ n) :
    ∏ t : Fin n, (if (t : ℕ) < s then (-1 : R) else 1) = (-1) ^ s := by
  rw [Fin.prod_univ_eq_prod_range fun i => if i < s then (-1 : R) else 1, prod_ite, prod_const,
    prod_const, one_pow, mul_one]
  congr 1
  rw [show (range n).filter (fun i => i < s) = range s by ext i; simp; omega, card_range]

/-- **A maximum.** -/
theorem Climbed.max {S B : Line} {p : ℕ} {G : Finset ℕ → R} (hcl : Climbed u S G)
    (h : CapRel S B p) (htime : ∀ q, q < S.m → B.time (skip p q) = S.time q)
    (hnew : B.time h.upn ≤ B.time h.dn) : Climbed u B (maxOp p G) := by
  obtain ⟨k, pos, U, K, hR, hG⟩ := hcl
  obtain ⟨hdn, hupn, hdnm, hupnm, hdnp, hupnp⟩ := h.turn
  obtain ⟨z, hz⟩ := hR.exists_gauge_eq p
  set D := (univ.filter fun b => p ≤ pos b).card with hD
  set i₀ : Fin (k + 1) :=
    ⟨D, Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))⟩ with hi₀
  set c : R := (((gauge u S p * u)⁻¹ : Rˣ) : R) with hc
  set old : Fin k → ℕ → R := fun a j =>
    if j ≤ p then -U a j else if j = p + 1 then gaugeFactor u (B.up (p + 1)) * U a p
    else U a (j - 2) with hold
  set new : ℕ → R := fun j => if j = p + 1 then c else 0 with hnew'
  set pos' : Fin (k + 1) → ℕ := i₀.insertNth h.dn (skip p ∘ pos) with hpos'
  set U' : Fin (k + 1) → ℕ → R := i₀.insertNth new old with hU'
  have hm := h.m_eq
  have hle := h.le
  -- the colours
  have hg₂ : gauge u B (p + 2) = gauge u S p := h.gauge_right u le_rfl
  have hg₁ : gauge u B (p + 1) = gaugeFactor u (B.up (p + 1)) * gauge u S p := by
    rw [gauge_eq_mul u B (by omega), hg₂]
  have hinv : (gauge u S p : R) * u * c = 1 := by
    rw [hc, ← Units.val_mul, Units.mul_inv]
  have hu := u.mul_inv
  have hold₁ : ∀ a q, q < S.m → colour u B (old a) (skip p q) = colour u S (U a) q := by
    intro a q hq
    refine h.colour_skip _ _ (fun j hj => by simp [hold, hj]) (fun j hj => ?_) hq
    simp [hold, show ¬j + 2 ≤ p by omega, show j + 2 ≠ p + 1 by omega]
  have hnew₁ : ∀ q, q < S.m → colour u B new (skip p q) = 0 := by
    intro q hq
    rw [h.colour_skip new (fun _ => 0) (fun j hj => by simp [hnew', show j ≠ p + 1 by omega])
      (fun j hj => by simp [hnew', show j + 2 ≠ p + 1 by omega]) hq]
    simp [colour]
  have hcap : ∀ r, (r = p ∨ r = p + 1) →
      colour u B new r = 1 ∧ ∀ a, colour u B (old a) r = 0 := by
    intro r hr
    rcases hr with h₁ | h₁ <;> subst r <;> cases hb : B.up p <;>
      simp [colour, hold, hnew', hg₁, hg₂, h.up_turn, hb, gaugeFactor] <;>
      grind
  -- the numbering
  have hcs : ∀ a : Fin k, a.castSucc < i₀ ↔ p ≤ pos a := fun a => hR.lt_card_iff p a
  have hanti : StrictAnti pos' := by
    intro a b hab
    have hskip : ∀ a, h.dn < skip p (pos a) ↔ p ≤ pos a := by
      intro a
      unfold skip
      split_ifs <;> omega
    rcases Fin.eq_self_or_eq_succAbove i₀ a with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove i₀ b with rfl | ⟨b, rfl⟩
    · exact absurd hab (lt_irrefl _)
    · have h₁ : ¬p ≤ pos b := fun h₂ => by
        rw [← hcs, ← Fin.succAbove_lt_iff_castSucc_lt] at h₂
        exact lt_asymm hab h₂
      simp only [hpos', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Function.comp_apply]
      unfold skip
      split_ifs <;> omega
    · rw [Fin.succAbove_lt_iff_castSucc_lt, hcs] at hab
      simpa [hpos'] using (hskip a).2 hab
    · simpa [hpos'] using skip_strictMono p (hR.anti (Fin.succAbove_lt_succAbove_iff.1 hab))
  refine ⟨k + 1, pos', U', z + 1 + K, ?_, ?_⟩
  · constructor
    · exact hanti
    · intro b
      rcases Fin.eq_self_or_eq_succAbove i₀ b with rfl | ⟨b, rfl⟩
      · simpa [hpos'] using hdnm
      · have := hR.lt b
        simp only [hpos', Fin.insertNth_apply_succAbove, Function.comp_apply, skip]
        split_ifs <;> omega
    · intro b
      rcases Fin.eq_self_or_eq_succAbove i₀ b with rfl | ⟨b, rfl⟩
      · simpa [hpos'] using hdn
      · simpa [hpos'] using (h.up_other _ (hR.lt b)).trans (hR.down b)
    · intro r hr hdown
      rcases h.eq_or_exists_skip hr with rfl | rfl | ⟨q, hq, rfl⟩
      · exact ⟨i₀, by simp [hpos']⟩
      · simp [hupn] at hdown
      · rw [h.up_other q hq] at hdown
        obtain ⟨b, rfl⟩ := hR.exists_pos q hq hdown
        exact ⟨i₀.succAbove b, by simp [hpos']⟩
    · intro a
      rcases Fin.eq_self_or_eq_succAbove i₀ a with rfl | ⟨a, rfl⟩ <;>
        simp [hU', hnew', hold, hR.zero_left]
    · intro a
      rcases Fin.eq_self_or_eq_succAbove i₀ a with rfl | ⟨a, rfl⟩ <;>
        simp [hU', hnew', hold, hm, hR.zero_right, show ¬S.m + 2 ≤ p by omega,
          show S.m + 2 ≠ p + 1 by omega]
    · intro a b
      rcases Fin.eq_self_or_eq_succAbove i₀ a with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove i₀ b with rfl | ⟨b, rfl⟩ <;>
        simp [hU', hpos', (hcap _ hdnp).1, (hcap _ hdnp).2, hold₁ _ _ (hR.lt _),
          hnew₁ _ (hR.lt _), hR.normal, Fin.succAbove_ne, (Fin.succAbove_ne _ _).symm]
    · intro r hr
      rw [Fin.sum_univ_succAbove _ i₀]
      rcases h.eq_or_exists_skip hr with rfl | rfl | ⟨q, hq, rfl⟩
      · simp [hU', (hcap _ hdnp).1, (hcap _ hdnp).2]
      · simp [hU', (hcap _ hupnp).1, (hcap _ hupnp).2]
      · simp [hU', hold₁ _ _ hq, hnew₁ _ hq, hR.total q hq]
    · intro a r hr hup hne
      rcases h.eq_or_exists_skip hr with rfl | rfl | ⟨q, hq, rfl⟩
      · simp [hdn] at hup
      · rcases Fin.eq_self_or_eq_succAbove i₀ a with rfl | ⟨a, rfl⟩
        · simpa [hpos'] using hnew
        · simp [hU', (hcap _ hupnp).2] at hne
      · rcases Fin.eq_self_or_eq_succAbove i₀ a with rfl | ⟨a, rfl⟩
        · simp [hU', hnew₁ _ hq] at hne
        · simp only [hU', Fin.insertNth_apply_succAbove, hold₁ _ _ hq] at hne
          simpa [hpos', htime _ hq, htime _ (hR.lt a)] using
            hR.tri a q hq ((h.up_other q hq).symm.trans hup) hne
  -- the minors
  · intro x hx
    have hx' : ∀ j ∈ x.erase (p + 1), j ≠ p + 1 ∧ j ≤ S.m + 2 := fun j hj =>
      ⟨(mem_erase.1 hj).1, by have := mem_range.1 (hx (mem_erase.1 hj).2); omega⟩
    have himage : (x.erase (p + 1)).image (drop p) ⊆ range (S.m + 1) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      have := hx' j hj
      rw [mem_range, drop]
      split_ifs <;> omega
    by_cases hcard : x.card = k + 1
    · rw [dif_pos hcard]
      set f := x.orderEmbOfFin hcard with hf
      have hfx : ∀ t, f t ∈ x := x.orderEmbOfFin_mem hcard
      by_cases hcx : p + 1 ∈ x
      · obtain ⟨s, hs⟩ : p + 1 ∈ Set.range f := by simpa [hf] using hcx
        set g : Fin k → ℕ := fun t => drop p (f (s.succAbove t)) with hg
        have hside : ∀ t, f (s.succAbove t) ≤ p ↔ (t : ℕ) < s := by
          intro t
          rw [show (t : ℕ) < s ↔ t.castSucc < s from Iff.rfl,
            ← Fin.succAbove_lt_iff_castSucc_lt, ← f.lt_iff_lt, hs, Nat.lt_succ_iff]
        have hval : ∀ t, f (s.succAbove t) ≠ p + 1 := fun t e =>
          Fin.succAbove_ne s t (f.injective (e.trans hs.symm))
        have hdet : minor U' f = (-1) ^ D * c * minor U g := by
          rw [minor, Matrix.det_succ_row _ i₀, Fintype.sum_eq_single s fun t ht => by
            simp [hU', hnew', show f t ≠ p + 1 from fun e => ht (f.injective (e.trans hs.symm))]]
          have : ((Matrix.of fun a t => U' a (f t)).submatrix i₀.succAbove s.succAbove) =
              Matrix.of fun a (t : Fin k) => (if (t : ℕ) < s then (-1 : R) else 1) * U a (g t) := by
            ext a t
            simp only [Matrix.submatrix_apply, Matrix.of_apply, hU',
              Fin.insertNth_apply_succAbove, hold, hg, drop, if_neg (hval t), ← hside t]
            split_ifs <;> simp
          rw [this]
          have hsigns : ((-1 : R) ^ (s : ℕ)) * (-1) ^ (s : ℕ) = 1 := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
          have hprod := Matrix.det_mul_row (fun t : Fin k => if (t : ℕ) < s then (-1 : R) else 1)
            (Matrix.of fun a t => U a (g t))
          simp only [Matrix.of_apply] at hprod
          rw [hprod, prod_neg_one_lt (by omega), ← minor]
          simp only [Matrix.of_apply, hU', Fin.insertNth_apply_same, hnew', if_pos hs, hi₀,
            pow_add]
          linear_combination ((-1 : R) ^ D * c * minor U g) * hsigns
        have hscal : ((u ^ (z + 1 + K) : Rˣ) : R) * ((-1) ^ D * c) = ((u ^ K : Rˣ) : R) := by
          have hunit : u ^ (z + 1 + K) * ((-1) ^ D * (gauge u S p * u)⁻¹) = u ^ K := by
            rw [hz, mul_assoc ((-1 : Rˣ) ^ D), mul_inv, mul_inv_cancel_left, ← zpow_add_one,
              ← zpow_neg, ← zpow_add]
            congr 1
            omega
          simpa [hc] using congrArg Units.val hunit
        rw [hdet]
        by_cases hboth : p ∈ x ∧ p + 2 ∈ x
        · rw [maxOp, if_neg fun hh => hh.2 hboth]
          obtain ⟨t₁, ht₁⟩ : p ∈ Set.range f := by simpa [hf] using hboth.1
          obtain ⟨t₂, ht₂⟩ : p + 2 ∈ Set.range f := by simpa [hf] using hboth.2
          obtain ⟨t₁', rfl⟩ := Fin.exists_succAbove_eq (y := s) (x := t₁)
            fun e => by rw [e, hs] at ht₁; omega
          obtain ⟨t₂', rfl⟩ := Fin.exists_succAbove_eq (y := s) (x := t₂)
            fun e => by rw [e, hs] at ht₂; omega
          rw [minor_eq_zero (f := g) (s := t₁') (t := t₂')
            (fun e => by rw [e, ht₂] at ht₁; omega) (by simp [hg, ht₁, ht₂, drop])]
          simp
        · have hgm : StrictMono g := by
            intro t₁ t₂ ht
            have h₁ := f.strictMono (Fin.strictMono_succAbove s ht)
            have h₂ := hval t₁
            have h₃ := hval t₂
            have h₄ : ¬(f (s.succAbove t₁) = p ∧ f (s.succAbove t₂) = p + 2) :=
              fun hh => hboth ⟨hh.1 ▸ hfx _, hh.2 ▸ hfx _⟩
            simp only [hg, drop]
            split_ifs <;> omega
          have hset : univ.image g = (x.erase (p + 1)).image (drop p) := by
            rw [show g = drop p ∘ (f ∘ s.succAbove) from rfl, ← image_image, ← hs]
            congr 1
            ext j
            simp only [mem_image, mem_univ, true_and, Function.comp_apply, mem_erase]
            constructor
            · rintro ⟨t, rfl⟩
              exact ⟨fun e => Fin.succAbove_ne s t (f.injective e), hfx _⟩
            · rintro ⟨hj, hjx⟩
              obtain ⟨t, rfl⟩ : j ∈ Set.range f := by simpa [hf] using hjx
              obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq (y := s) (x := t)
                fun e => hj (congrArg f e)
              exact ⟨t', rfl⟩
          rw [maxOp, if_pos ⟨hcx, hboth⟩, ← hset, hG.apply hgm fun t => Nat.le_of_lt_succ <|
            mem_range.1 <| himage <| hset ▸ mem_image_of_mem g (mem_univ t), ← hscal]
          ring
      · rw [maxOp, if_neg fun hh => hcx hh.1, minor, Matrix.det_eq_zero_of_row_eq_zero i₀ fun t => by
          simp [hU', hnew', show f t ≠ p + 1 from fun e => hcx (e ▸ hfx t)]]
        simp
    · rw [dif_neg hcard, maxOp]
      split_ifs with hh
      · refine hG.apply_eq_zero himage ?_
        rw [card_image_of_injOn, card_erase_of_mem hh.1]
        · have := card_pos.2 ⟨_, hh.1⟩
          omega
        · intro i hi j hj hij
          have h₁ := hx' i hi
          have h₂ := hx' j hj
          have h₃ : ¬(i = p ∧ j = p + 2) := fun e =>
            hh.2 ⟨e.1 ▸ (mem_erase.1 hi).2, e.2 ▸ (mem_erase.1 hj).2⟩
          have h₄ : ¬(j = p ∧ i = p + 2) := fun e =>
            hh.2 ⟨e.1 ▸ (mem_erase.1 hj).2, e.2 ▸ (mem_erase.1 hi).2⟩
          unfold drop at hij
          split_ifs at hij <;> omega
      · rfl

end BorderedKnot.StateSum
