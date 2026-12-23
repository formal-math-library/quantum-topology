import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Knot.DoubleTwist
import Canon.Lemmas.Diagram.RationalLoops
import Canon.Lemmas.Diagram.RationalReflect
import Canon.Lemmas.Knot.CassonGordon.TwistSlots
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Code

/-!
# The diagram of `J(-2, 2n)` along a traversal

The crossings of the diagram of `J(-2, 2n)` are `0, …, N - 1` in the band, `N = 2|n|`, and the
crossings `N`, `N + 1` of the clasp.  A traversal that meets first the clasp, then the band, then
the clasp and the band again gives the `2N + 4` passages their numbers.

## Main results

* `Knot.exists_slots_doubleTwistDiagram`: the table of the passages at the darts, with the
  partners, the over passages and the signs of `Canon/Lemmas/Knot/CassonGordon/TwistSlots.lean`.
-/

namespace Knot

open Canon Canon.UnorientedVirtualTangleDiagram

/-- The diagram of `J(-2, 2n)` has no component without crossings. -/
theorem loops_doubleTwistDiagram_neg_two (n : ℤ) :
    (doubleTwistDiagram (-2) (2 * n)).loops = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  have h := Diagram.numerator_rationalTangle_turnOver_iso [2, 2 * n]
  have e : doubleTwistDiagram (-2) (2 * n) =
      Diagram.denominator (Diagram.rationalTangle (0 :: [2, 2 * n].map Neg.neg)) := rfl
  rw [e, ← h.1]
  exact Diagram.loops_numerator_rationalTangle (by simp [Diagram.fraction]; omega)
    (by simp [Diagram.fraction]; omega)

/-- The number of the passage at a slot of the code of `J(-2, 2n)`. -/
def twistSlot (n : ℤ) (x : ℕ × Fin 4) : ℕ :=
  let e : Bool := decide (x.2 = 0 ∨ x.2 = 2)
  if x.1 < TwistSlot.band n then
    if e == (decide (Even x.1) == decide (0 < n)) then 2 + x.1
    else 2 * TwistSlot.band n + 3 - x.1
  else if x.1 = TwistSlot.band n then (if e then 0 else TwistSlot.band n + 3)
  else (if e then TwistSlot.band n + 2 else 1)

/-- Whether the traversal leaves a crossing at a slot of the code of `J(-2, 2n)`. -/
def twistOut (n : ℤ) (x : ℕ × Fin 4) : Bool :=
  let e : Bool := decide (x.2 = 0 ∨ x.2 = 2)
  let first : Bool :=
    if x.1 < TwistSlot.band n then
      (decide (Even x.1) == (!(e || decide (0 < n))))
    else if x.1 = TwistSlot.band n then e
    else !e
  first != decide (x.2 = 2 ∨ x.2 = 3)

/-- The condition on the traversal at a slot. -/
private def Step (n : ℤ) (o : Fin 4) (x : ℕ × Fin 4) : Prop :=
  twistOut n (turnedPort (TwistSlot.band n) o 1 x) = !twistOut n x ∧
    (twistOut n x = true →
      twistSlot n (turnedPort (TwistSlot.band n) o 1 x) = twistSlot n x + 1 ∨
        (twistSlot n x + 1 = TwistSlot.count n ∧
          twistSlot n (turnedPort (TwistSlot.band n) o 1 x) = 0))

/-- The traversal follows the arcs of a band turned one way. -/
private theorem step_of_pos {n : ℤ} (hn : 0 < n) {c : ℕ} (hc : c < TwistSlot.band n + 2)
    (s : Fin 4) : Step n 0 (c, s) := by
  obtain ⟨k, hk⟩ := TwistSlot.even_band n
  have hk0 : 0 < k := by simp [TwistSlot.band] at hk; omega
  simp only [Step, turnedPort, twistPort, twistOut, twistSlot, TwistSlot.count, hn, hk]
  obtain hcN | rfl | rfl : c < k + k ∨ c = k + k ∨ c = k + k + 1 := by omega
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' c
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · fin_cases s <;> simp [show 1 ≠ k + k by omega, show 1 < k + k by omega,
          show 0 < k + k by omega]
      · fin_cases s <;> simp [hcN, show 2 * j ≠ 0 by omega,
          show 2 * j + 1 ≠ k + k by omega, show 2 * j + 1 < k + k by omega,
          show 2 * j - 1 < k + k by omega, show ¬ Even (2 * j - 1) by rw [Nat.not_even_iff_odd]; exact ⟨j - 1, by omega⟩] <;>
          omega
    · rcases Nat.lt_or_ge (2 * j + 1 + 1) (k + k) with hl | hl
      · fin_cases s <;> simp [hcN, Nat.even_add_one, hl, hl.ne,
          show 2 * j < k + k by omega] <;> omega
      · have e : 2 * j + 1 + 1 = k + k := by omega
        fin_cases s <;> simp [show (-1 : Fin 4) = 3 from rfl, hcN, e, show 2 * j < k + k by omega] <;> omega
  · fin_cases s <;> simp [show (-1 : Fin 4) = 3 from rfl, show k + k - 1 < k + k by omega, show 0 < k + k by omega,
      show ¬ Even (k + k - 1) by rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩] <;> omega
  · fin_cases s <;> simp [show k + k - 1 < k + k by omega, show 0 < k + k by omega,
      show ¬ Even (k + k - 1) by rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩]

/-- The traversal follows the arcs of a band turned the other way. -/
private theorem step_of_neg {n : ℤ} (hn : n < 0) {c : ℕ} (hc : c < TwistSlot.band n + 2)
    (s : Fin 4) : Step n 1 (c, s) := by
  obtain ⟨k, hk⟩ := TwistSlot.even_band n
  have hk0 : 0 < k := by simp [TwistSlot.band] at hk; omega
  have hn' : ¬ 0 < n := hn.not_gt
  simp only [Step, turnedPort, twistPort, twistOut, twistSlot, TwistSlot.count, hn', hk]
  obtain hcN | rfl | rfl : c < k + k ∨ c = k + k ∨ c = k + k + 1 := by omega
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' c
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · fin_cases s <;> simp [show (-1 : Fin 4) = 3 from rfl, show 1 ≠ k + k by omega, show 1 < k + k by omega,
          show 0 < k + k by omega]
      · fin_cases s <;> simp [show (-1 : Fin 4) = 3 from rfl, hcN, show 2 * j ≠ 0 by omega,
          show 2 * j + 1 ≠ k + k by omega, show 2 * j + 1 < k + k by omega,
          show 2 * j - 1 < k + k by omega, show ¬ Even (2 * j - 1) by rw [Nat.not_even_iff_odd]; exact ⟨j - 1, by omega⟩] <;>
          omega
    · rcases Nat.lt_or_ge (2 * j + 1 + 1) (k + k) with hl | hl
      · fin_cases s <;> simp [show (-1 : Fin 4) = 3 from rfl, hcN, Nat.even_add_one, hl, hl.ne,
          show 2 * j < k + k by omega] <;> omega
      · have e : 2 * j + 1 + 1 = k + k := by omega
        fin_cases s <;> simp [show (-1 : Fin 4) = 3 from rfl, hcN, e, show 2 * j < k + k by omega] <;> omega
  · fin_cases s <;> simp [show (-1 : Fin 4) = 3 from rfl, show k + k - 1 < k + k by omega, show 0 < k + k by omega,
      show ¬ Even (k + k - 1) by rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩] <;> omega
  · fin_cases s <;> simp [show (-1 : Fin 4) = 3 from rfl, show k + k - 1 < k + k by omega, show 0 < k + k by omega,
      show ¬ Even (k + k - 1) by rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩]

/-- The traversal follows the arcs of the code of `J(-2, 2n)`. -/
theorem twistOut_turnedPort {n : ℤ} (hn : n ≠ 0) {c : ℕ} (hc : c < TwistSlot.band n + 2)
    (s : Fin 4) :
    let y := turnedPort (TwistSlot.band n) (if 2 * n < 0 then 1 else 0) 1 (c, s)
    twistOut n y = !twistOut n (c, s) ∧
      (twistOut n (c, s) = true →
        twistSlot n y = twistSlot n (c, s) + 1 ∨
          (twistSlot n (c, s) + 1 = TwistSlot.count n ∧ twistSlot n y = 0)) := by
  rcases lt_or_gt_of_ne hn with h | h
  · rw [if_pos (by omega)]
    exact step_of_neg h hc s
  · rw [if_neg (by omega)]
    exact step_of_pos h hc s

/-- The two passages at a crossing. -/
theorem twistSlot_crossing {n : ℤ} (hn : n ≠ 0) {c : ℕ} (hc : c < TwistSlot.band n + 2) :
    twistSlot n (c, 1) = TwistSlot.partner n (twistSlot n (c, 0)) ∧
      true = TwistSlot.isOver n (twistSlot n (c, 1)) ∧
      (twistOut n (c, 0) == twistOut n (c, 1)) =
        (TwistSlot.isOver n (twistSlot n (c, 0)) ==
          TwistSlot.isPositive n (twistSlot n (c, 0))) := by
  obtain ⟨k, hk⟩ := TwistSlot.even_band n
  simp only [twistSlot, twistOut, TwistSlot.partner, TwistSlot.isOver, TwistSlot.isPositive, hk]
  simp only [hk] at hc
  obtain hcN | rfl | rfl : c < k + k ∨ c = k + k ∨ c = k + k + 1 := by omega
  · have e1 : ¬ 2 + c < 2 ∧ 2 + c < k + k + 2 := by omega
    have e2 : ¬ 2 * (k + k) + 3 - c < 2 ∧ ¬ 2 * (k + k) + 3 - c < k + k + 2 ∧
        ¬ 2 * (k + k) + 3 - c < k + k + 4 := by omega
    have e3 : Even (2 * (k + k) + 3 - c) ↔ ¬ Even c := by
      rw [Nat.even_sub (by omega)]; simp [parity_simps]
    have e4 : 2 * (k + k) + 5 - (2 + c) = 2 * (k + k) + 3 - c := by omega
    have e5 : 2 * (k + k) + 5 - (2 * (k + k) + 3 - c) = 2 + c := by omega
    rcases lt_or_gt_of_ne hn with hp | hp <;> by_cases he : Even c <;>
      simp [hcN, hp, hp.not_gt, he, e1, e2, e3, e4, e5, parity_simps]
  · simp
  · simp

/-- The passages at different crossings are different. -/
theorem twistSlot_injective {n : ℤ} {c c' : ℕ} (hc : c < TwistSlot.band n + 2)
    (hc' : c' < TwistSlot.band n + 2)
    (h : twistSlot n (c, 0) = twistSlot n (c', 0) ∨ twistSlot n (c, 0) = twistSlot n (c', 1)) :
    c = c' := by
  simp only [twistSlot] at h
  rcases h with h | h <;> by_cases he : Even c <;> by_cases he' : Even c' <;>
    by_cases hp : 0 < n <;> simp [he, he', hp] at h <;> split_ifs at h <;>
    omega

/-- Every passage is one at a crossing. -/
theorem exists_twistSlot_eq {n : ℤ} (hn : n ≠ 0) {i : ℕ} (hi : i < TwistSlot.count n) :
    ∃ c < TwistSlot.band n + 2, twistSlot n (c, 0) = i ∨ twistSlot n (c, 1) = i := by
  obtain ⟨k, hk⟩ := TwistSlot.even_band n
  have hk0 : 0 < k := by simp [TwistSlot.band] at hk; omega
  simp only [TwistSlot.count] at hi
  have hband : ∀ c < TwistSlot.band n,
      (twistSlot n (c, 0) = 2 + c ∨ twistSlot n (c, 1) = 2 + c) ∧
      (twistSlot n (c, 0) = 2 * TwistSlot.band n + 3 - c ∨
        twistSlot n (c, 1) = 2 * TwistSlot.band n + 3 - c) := by
    intro c hc
    by_cases h : Even c <;> by_cases hp : 0 < n <;> simp [twistSlot, hc, h, hp]
  obtain h | h | h | h : (i = 0 ∨ i = TwistSlot.band n + 3) ∨
      (i = 1 ∨ i = TwistSlot.band n + 2) ∨ (2 ≤ i ∧ i < TwistSlot.band n + 2) ∨
      TwistSlot.band n + 4 ≤ i := by omega
  · refine ⟨TwistSlot.band n, by omega, ?_⟩
    rcases h with rfl | rfl <;> simp [twistSlot]
  · refine ⟨TwistSlot.band n + 1, by omega, ?_⟩
    rcases h with rfl | rfl <;> simp [twistSlot]
  · obtain ⟨h1, -⟩ := hband (i - 2) (by omega)
    exact ⟨i - 2, by omega, by rwa [show 2 + (i - 2) = i by omega] at h1⟩
  · obtain ⟨-, h1⟩ := hband (2 * TwistSlot.band n + 3 - i) (by omega)
    exact ⟨2 * TwistSlot.band n + 3 - i, by omega,
      by rwa [show 2 * TwistSlot.band n + 3 - (2 * TwistSlot.band n + 3 - i) = i by omega] at h1⟩

/-- A code with the arcs of `J(-2, 2n)` has the table of passages. -/
theorem exists_slots_of_turnedPort (n : ℤ) (U : UnorientedDiagram) (hpl : U.IsPlanar)
    (hN : U.numCrossings = TwistSlot.band n + 2)
    (hn : n ≠ 0)
    (hedge : ∀ x, turnedPort (TwistSlot.band n) (if 2 * n < 0 then 1 else 0) 1
        ((x.1 : ℕ), x.2) = (((U.edge x).1 : ℕ), (U.edge x).2)) :
    ∃ (o : (Diagram.PD.ofUnoriented U hpl).Orientation)
      (slot : (Diagram.PD.ofUnoriented U hpl).Dart → Fin (TwistSlot.count n)),
      (∀ d, slot ((Diagram.PD.ofUnoriented U hpl).opp d) = slot d) ∧
      (∀ c, (slot (c, 1)).val = TwistSlot.partner n (slot (c, 0)).val) ∧
      (∀ c, (Diagram.PD.ofUnoriented U hpl).oddOver c =
        TwistSlot.isOver n (slot (c, 1)).val) ∧
      (∀ c, (o.out (c, 0) == o.out (c, 1)) =
        (TwistSlot.isOver n (slot (c, 0)).val == TwistSlot.isPositive n (slot (c, 0)).val)) ∧
      (∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c') ∧
      (∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i) ∧
      (∀ d, o.out d = true → (slot ((Diagram.PD.ofUnoriented U hpl).edge d)).val =
          (slot d).val + 1 ∨
        ((slot d).val + 1 = TwistSlot.count n ∧
          (slot ((Diagram.PD.ofUnoriented U hpl).edge d)).val = 0)) := by
  have hlt : ∀ x : Fin U.numCrossings × ZMod 4, (x.1 : ℕ) < TwistSlot.band n + 2 :=
    fun x => lt_of_lt_of_eq x.1.isLt hN
  have hout : ∀ x : Fin U.numCrossings × ZMod 4,
      let y := U.dartEdge x
      twistOut n ((y.1 : ℕ), y.2) = !twistOut n ((x.1 : ℕ), x.2) ∧
      (twistOut n ((x.1 : ℕ), x.2) = true →
        twistSlot n ((y.1 : ℕ), y.2) = twistSlot n ((x.1 : ℕ), x.2) + 1 ∨
        (twistSlot n ((x.1 : ℕ), x.2) + 1 = TwistSlot.count n ∧
          twistSlot n ((y.1 : ℕ), y.2) = 0)) := by
    intro x
    have h := twistOut_turnedPort hn (hlt x) x.2
    rw [hedge x] at h
    exact h
  obtain ⟨k, hk⟩ := TwistSlot.even_band n
  have hk0 : 0 < k := by simp [TwistSlot.band] at hk; omega
  refine ⟨⟨fun d => twistOut n ((d.1 : ℕ), d.2), fun d => (hout d).1, fun d => ?_,
      fun _ => false⟩, fun d => ⟨twistSlot n ((d.1 : ℕ), d.2), ?_⟩, fun d => ?_, fun c => ?_,
      fun c => ?_, fun c => ?_, fun c c' h => ?_, fun i => ?_, fun d hd => (hout d).2 hd⟩
  · have key : ∀ (q : Fin 4) (a b : Bool),
        ((if decide (q + 2 = 0 ∨ q + 2 = 2) then a else b) != decide (q + 2 = 2 ∨ q + 2 = 3)) =
        !((if decide (q = 0 ∨ q = 2) then a else b) != decide (q = 2 ∨ q = 3)) := by decide
    have e : ∀ q : Fin 4, twistOut n ((d.1 : ℕ), q) =
        ((if decide (q = 0 ∨ q = 2) then twistOut n ((d.1 : ℕ), 0)
          else twistOut n ((d.1 : ℕ), 1)) != decide (q = 2 ∨ q = 3)) := by
      intro q
      fin_cases q <;> simp [twistOut]
    exact (e _).trans ((key d.2 _ _).trans (congrArg Bool.not (e d.2)).symm)
  · have := hlt d
    simp only [twistSlot, TwistSlot.count]
    split_ifs <;> omega
  · have key : ∀ q : Fin 4, decide (q + 2 = 0 ∨ q + 2 = 2) = decide (q = 0 ∨ q = 2) := by decide
    exact Fin.ext (congrArg (fun e : Bool =>
      if (d.1 : ℕ) < TwistSlot.band n then
        if e == (decide (Even (d.1 : ℕ)) == decide (0 < n)) then 2 + (d.1 : ℕ)
        else 2 * TwistSlot.band n + 3 - (d.1 : ℕ)
      else if (d.1 : ℕ) = TwistSlot.band n then (if e then 0 else TwistSlot.band n + 3)
      else (if e then TwistSlot.band n + 2 else 1)) (key d.2))
  · exact (twistSlot_crossing hn (hlt (c, 0))).1
  · exact (twistSlot_crossing hn (hlt (c, 0))).2.1
  · exact (twistSlot_crossing hn (hlt (c, 0))).2.2
  · exact Fin.ext (twistSlot_injective (hlt (c, 0)) (hlt (c', 0))
      (h.imp (congrArg Fin.val) (congrArg Fin.val)))
  · obtain ⟨c, hc, h⟩ := exists_twistSlot_eq hn i.isLt
    exact ⟨⟨c, lt_of_lt_of_eq hc hN.symm⟩, h.imp Fin.ext Fin.ext⟩

/-- **The table of passages of `J(-2, 2n)`.** -/
theorem exists_slots_doubleTwistDiagram (n : ℤ) :
    ∃ (P : Diagram.PD) (o : P.Orientation) (slot : P.Dart → Fin (TwistSlot.count n)),
      (doubleTwistDiagram (-2) (2 * n)).Iso P ∧
      (∀ d, slot (P.opp d) = slot d) ∧
      (∀ c, (slot (c, 1)).val = TwistSlot.partner n (slot (c, 0)).val) ∧
      (∀ c, P.oddOver c = TwistSlot.isOver n (slot (c, 1)).val) ∧
      (∀ c, (o.out (c, 0) == o.out (c, 1)) =
        (TwistSlot.isOver n (slot (c, 0)).val == TwistSlot.isPositive n (slot (c, 0)).val)) ∧
      (∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c') ∧
      (∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i) ∧
      (∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
        ((slot d).val + 1 = TwistSlot.count n ∧ (slot (P.edge d)).val = 0)) ∧
      P.loops = 0 ∧ 0 < P.numCrossings := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨doubleTwistDiagram (-2) (2 * 0),
      ⟨fun d => if (d.1 : ℕ) = 0 then decide (d.2 = 2 ∨ d.2 = 3) else decide (d.2 = 0 ∨ d.2 = 1),
        by decide, by decide, fun _ => false⟩,
      fun d => if (d.1 : ℕ) = 0
        then (if d.2 = 0 ∨ d.2 = 2 then ⟨3, by decide⟩ else ⟨0, by decide⟩)
        else (if d.2 = 0 ∨ d.2 = 2 then ⟨1, by decide⟩ else ⟨2, by decide⟩),
      Diagram.PD.Iso.refl _, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  have hl : (2 * n : ℤ) ≠ 0 := by omega
  have hi := isIso_doubleTwistDiagram_toUnoriented (-2) (2 * n)
  obtain ⟨hN, hedge⟩ := doubleTwistDiagram_turnedPort (k := -2) rfl hl
  generalize Canon.doubleTwistDiagram (-2) (2 * n) = U at hi hN hedge
  have hpl : U.IsPlanar := hi.isPlanar_iff.1 (Diagram.PD.isPlanar_toUnoriented _)
  have hloops : U.numFreeCircles = 0 := hi.1.symm.trans (loops_doubleTwistDiagram_neg_two n)
  obtain ⟨o, slot, h⟩ := exists_slots_of_turnedPort n U hpl hN hn hedge
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨_, o, slot, (Diagram.PD.iso_ofUnoriented_toUnoriented _).symm.trans
    (hi.iso_ofUnoriented (Diagram.PD.isPlanar_toUnoriented _) hpl), h1, h2, h3, h4, h5, h6, h7,
    hloops, ?_⟩
  show 0 < U.numCrossings
  omega

end Knot
