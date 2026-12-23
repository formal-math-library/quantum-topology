/-
Brackets of closed rows of rational tangles.
-/
import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkSmoothDiagrams
import Canon.Bridge.Proofs.Montesinos.RowCode
import Canon.Knot.MontesinosLink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.RationalBracket.Basic

/-!
# The bracket of a closed row of rational tangles in any ring

In a ring with a unit `A` a rational tangle has a pair of coefficients on the tangles `0` and
`∞`, found along its continued fraction.  The reduced bracket of the closed row is read from the
product of these pairs; rows with Reidemeister equivalent codes have values that differ by one
power of `-A³`, the same in every ring.

## Main definitions

* `Canon.RowBracket.loop`, `Canon.RowBracket.rationalPair`, `Canon.RowBracket.rowPair`
* `Canon.RowBracket.value`: the reduced bracket of the closed row.
* `Canon.RowBracket.Related`: values that differ by one power of `-A³` in every ring.

## Main results

* `Canon.UnorientedDiagram.ReidemeisterEquiv.exists_kauffmanBracket_eq`
* `Canon.RowBracket.exists_value_eq`
* `Canon.RowBracket.reidemeisterEquiv_rowCode`: rows with equal invariants.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace Canon

namespace RowBracket

open UnorientedVirtualTangleDiagram

variable {R S : Type*} [CommRing R] [CommRing S] (A : Rˣ)

/-- The value of a circle at `A`. -/
def loop : R := -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2

/-- The pair of one crossing. -/
def crossingPair (positive : Bool) : R × R :=
  if positive then (((A⁻¹ : Rˣ) : R), (A : R)) else ((A : R), ((A⁻¹ : Rˣ) : R))

/-- The pair of a horizontal band. -/
def bandPair (z : ℤ) : R × R :=
  (fun v => combMul (loop A) v (crossingPair A (decide (0 < z))))^[z.natAbs] (1, 0)

/-- The pairs along a continued fraction. -/
def rationalPairAux : Bool → List ℤ → R × R
  | horizontal, [] => if horizontal then (0, 1) else (1, 0)
  | true, a :: l => combMul (loop A) (rationalPairAux false l) (bandPair A a)
  | false, a :: l => (combMul (loop A) (rationalPairAux true l).swap (bandPair A (-a))).swap

/-- The pair of the rational tangle of a continued fraction. -/
def rationalPair (l : List ℤ) : R × R := rationalPairAux A true l

/-- The pair of a row of rational tangles. -/
def rowPair (ls : List (List ℤ)) : R × R :=
  ls.foldr (fun l v => combMul (loop A) (rationalPair A l) v) (1, 0)

/-- The reduced bracket of a closed row of rational tangles. -/
def value (ls : List (List ℤ)) : R := loop A * (rowPair A ls).1 + (rowPair A ls).2

/-- The continued fractions of the standard diagram. -/
def montesinosRow (e : ℤ) (r : List ℚ) : List (List ℤ) :=
  r.map Diagram.continuedFraction ++ [[e]]

/-- A row of rational tangles as a code. -/
def rowCode (ls : List (List ℤ)) : UnorientedVirtualTangleDiagram 4 :=
  ls.foldr (fun l T => (rationalTangle l).sum T) zeroTangle

/-- The coefficients of a tangle on the tangles `0` and `∞` at `A`. -/
abbrev IsPairOf (T : UnorientedVirtualTangleDiagram 4) (v : R × R) : Prop :=
  IsCombination (A : R) ((A⁻¹ : Rˣ) : R) (loop A) T v

theorem isCombination_integerTangle (z : ℤ) : IsPairOf A (integerTangle z) (bandPair A z) := by
  suffices h : ∀ k : ℕ, IsPairOf A
      ((fun T : UnorientedVirtualTangleDiagram 4 =>
        T.sum (singleCrossing (decide (0 < z))))^[k] zeroTangle)
      ((fun v => combMul (loop A) v (crossingPair A (decide (0 < z))))^[k] (1, 0)) from h _
  intro k
  induction k with
  | zero => exact isCombination_zeroTangle _ _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.sum (isCombination_singleCrossing _ _ _ _)

theorem isCombination_rationalTangle (l : List ℤ) :
    IsPairOf A (rationalTangle l) (rationalPair A l) := by
  suffices h : ∀ b, IsPairOf A (rationalTangleAux b l) (rationalPairAux A b l) from h true
  induction l with
  | nil =>
    intro b
    cases b
    exacts [isCombination_zeroTangle _ _ _, isCombination_inftyTangle _ _ _]
  | cons z l ih =>
    intro b
    cases b
    exacts [((((ih true).quarterTurn).2).sum (isCombination_integerTangle A (-z))).quarterTurn.1,
      (ih false).sum (isCombination_integerTangle A z)]

theorem isCombination_rowCode (ls : List (List ℤ)) : IsPairOf A (rowCode ls) (rowPair A ls) := by
  induction ls with
  | nil => exact isCombination_zeroTangle _ _ _
  | cons l ls ih => exact (isCombination_rationalTangle A l).sum ih

/-! ### Change of the ring -/

section Map

variable (f : R →+* S)

theorem map_loop : f (loop A) = loop (Units.map f.toMonoidHom A) := by
  simp [loop]

theorem map_combMul (v w : R × R) :
    Prod.map f f (combMul (loop A) v w) =
      combMul (loop (Units.map f.toMonoidHom A)) (Prod.map f f v) (Prod.map f f w) := by
  simp [combMul, map_loop, Prod.map]

theorem map_bandPair (z : ℤ) :
    Prod.map f f (bandPair A z) = bandPair (Units.map f.toMonoidHom A) z := by
  unfold bandPair
  induction z.natAbs with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_combMul, ih]
    congr 1
    cases decide (0 < z) <;> simp [crossingPair]

theorem map_rationalPair (l : List ℤ) :
    Prod.map f f (rationalPair A l) = rationalPair (Units.map f.toMonoidHom A) l := by
  suffices h : ∀ b, Prod.map f f (rationalPairAux A b l) =
      rationalPairAux (Units.map f.toMonoidHom A) b l from h true
  induction l with
  | nil => intro b; cases b <;> simp [rationalPairAux]
  | cons z l ih =>
    have hswap : ∀ v : R × R, Prod.map f f v.swap = (Prod.map f f v).swap := fun _ => rfl
    intro b
    cases b
    · simp only [rationalPairAux, hswap, map_combMul, map_bandPair, ih]
    · simp only [rationalPairAux, map_combMul, map_bandPair, ih]

theorem map_value (ls : List (List ℤ)) :
    f (value A ls) = value (Units.map f.toMonoidHom A) ls := by
  have h : Prod.map f f (rowPair A ls) = rowPair (Units.map f.toMonoidHom A) ls := by
    induction ls with
    | nil => simp [rowPair]
    | cons l ls ih =>
      simp only [rowPair, List.foldr_cons, map_combMul, map_rationalPair] at ih ⊢
      rw [ih]
  simp only [value, map_add, map_mul, map_loop, ← h, Prod.map_fst, Prod.map_snd]

end Map

/-! ### The closed row in Laurent polynomials -/

/-- The variable as a unit. -/
def variableUnit : ℤ[T;T⁻¹]ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

theorem loop_variableUnit : loop variableUnit = circleValue := by
  show -(T 1) ^ 2 - (T (-1)) ^ 2 = circleValue
  simp only [circleValue, T_pow]
  norm_num

theorem kauffmanBracket_rowCode (ls : List (List ℤ)) :
    (rowCode ls).numeratorClosure.kauffmanBracket = circleValue * value variableUnit ls := by
  rw [UnorientedDiagram.kauffmanBracket_eq_smoothingSum, ← loop_variableUnit]
  show (rowCode ls).numeratorClosure.smoothingSum (variableUnit : ℤ[T;T⁻¹])
    ((variableUnit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) (loop variableUnit) = _
  rw [(isCombination_rowCode variableUnit ls).smoothingSum_numeratorClosure, value]
  ring

end RowBracket

namespace UnorientedDiagram

open RowBracket

/-- The factor of a kink. -/
def kinkUnit : ℤ[T;T⁻¹]ˣ := -(variableUnit ^ 3)

theorem coe_kinkUnit : (kinkUnit : ℤ[T;T⁻¹]) = -T 3 := by
  show -((T 1 : ℤ[T;T⁻¹]) ^ 3) = -T 3
  rw [T_pow]
  norm_num

theorem coe_kinkUnit_inv : ((kinkUnit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T (-3) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [coe_kinkUnit, neg_mul_neg, ← T_add]
  simp

/-- The brackets of Reidemeister equivalent codes differ by a power of `-A³`. -/
theorem ReidemeisterEquiv.exists_kauffmanBracket_eq {D D' : UnorientedDiagram}
    (h : D.ReidemeisterEquiv D') :
    ∃ k : ℤ, D'.kauffmanBracket = ((kinkUnit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * D.kauffmanBracket := by
  let F : UnorientedDiagram → Set ℤ[T;T⁻¹] := fun E =>
    Set.range fun k : ℤ => ((kinkUnit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * E.kauffmanBracket
  have hF : ∀ (E E' : UnorientedDiagram) (m : ℤ),
      E.kauffmanBracket = ((kinkUnit ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * E'.kauffmanBracket →
      F E = F E' := fun E E' m hm => by
    have hF' : ∀ k : ℤ, ((kinkUnit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * E.kauffmanBracket =
        ((kinkUnit ^ (k + m) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * E'.kauffmanBracket := fun k => by
      rw [hm, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    refine Set.ext fun g => ⟨fun ⟨k, hk⟩ => ⟨k + m, hk ▸ (hF' k).symm⟩, fun ⟨k, hk⟩ =>
      ⟨k - m, ?_⟩⟩
    simp only [hF', sub_add_cancel]
    exact hk
  have key : F D = F D' := by
    refine eqvGen_planarStep_invariant F (fun E E' hE => hF E E' 0 ?_) (fun E E' hE => ?_) h
    · simpa using hE.kauffmanBracket_eq
    rcases hE with hE | hE | hE
    · obtain ⟨c, s, e, hk, he⟩ := hE
      refine hF E E' (if (s : ℕ) % 2 = 0 then 1 else -1) ?_
      rw [hk.kauffmanBracket_eq he]
      split_ifs
      · simp [coe_kinkUnit]
      · simp [coe_kinkUnit_inv]
    · exact hF E E' 0 (by simpa using hE.kauffmanBracket_eq)
    · exact hF E E' 0 (by simpa using hE.kauffmanBracket_eq)
  have hmem : D'.kauffmanBracket ∈ F D' := ⟨0, by simp⟩
  rw [← key] at hmem
  exact hmem.imp fun k hk => hk.symm

end UnorientedDiagram

namespace RowBracket

open UnorientedVirtualTangleDiagram

/-- An equality of values in Laurent polynomials holds in every ring. -/
theorem value_eq_of_variableUnit {ls ls' : List (List ℤ)} {k : ℤ}
    (hk : value variableUnit ls' =
      ((UnorientedDiagram.kinkUnit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * value variableUnit ls)
    {R : Type} [CommRing R] (A : Rˣ) :
    value A ls' = (((-(A ^ 3)) ^ k : Rˣ) : R) * value A ls := by
  have hk' := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom R) A) hk
  have hA : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom R) A).toMonoidHom variableUnit =
      A := by
    ext
    show LaurentPolynomial.eval₂ (Int.castRingHom R) A (T ((1 : ℕ) : ℤ)) = A
    rw [eval₂_T_n, pow_one]
  have hu : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom R) A).toMonoidHom
      UnorientedDiagram.kinkUnit = -(A ^ 3) := by
    ext
    show LaurentPolynomial.eval₂ (Int.castRingHom R) A
      ((UnorientedDiagram.kinkUnit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = ((-(A ^ 3) : Rˣ) : R)
    rw [UnorientedDiagram.coe_kinkUnit, map_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      eval₂_T_n, Units.val_neg, Units.val_pow_eq_pow_val]
  rw [map_mul, map_value, map_value, hA] at hk'
  rw [hk', ← hu, ← map_zpow]
  rfl

/-- Closed rows with Reidemeister equivalent codes have values that differ by one power of `-A³`
in every ring. -/
theorem exists_value_eq {ls ls' : List (List ℤ)}
    (h : (rowCode ls).numeratorClosure.ReidemeisterEquiv (rowCode ls').numeratorClosure) :
    ∃ k : ℤ, ∀ {R : Type} [CommRing R] (A : Rˣ),
      value A ls' = (((-(A ^ 3)) ^ k : Rˣ) : R) * value A ls := by
  obtain ⟨k, hk⟩ := h.exists_kauffmanBracket_eq
  rw [kauffmanBracket_rowCode, kauffmanBracket_rowCode, mul_left_comm] at hk
  exact ⟨k, fun A => value_eq_of_variableUnit (mul_left_cancel₀ circleValue_ne_zero hk) A⟩

open UnorientedWord

/-- A continued fraction of a number that is not an integer has no zero second entry. -/
theorem exists_continuedFraction_eq_cons {x : ℚ} (hx : 2 ≤ x.den) :
    ∃ a l, Diagram.continuedFraction x = a :: l ∧ ∀ b ∈ l.head?, b ≠ 0 := by
  have h0 : x.num.natAbs % x.den ≠ 0 := fun h => by
    have hg : Nat.gcd x.num.natAbs x.den = x.den :=
      Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
    rw [x.reduced.gcd_eq_one] at hg
    omega
  have h1 : x.den / (x.num.natAbs % x.den) ≠ 0 :=
    (Nat.div_pos (Nat.mod_lt _ (by omega)).le (Nat.pos_of_ne_zero h0)).ne'
  obtain ⟨n, hn⟩ : ∃ n, x.den = n + 1 := ⟨x.den - 1, by omega⟩
  simp only [Diagram.continuedFraction, Diagram.partialQuotients, hn] at h0 h1 ⊢
  refine ⟨_, _, rfl, ?_⟩
  simp only [h0, if_false, List.head?_cons, Option.mem_def, Option.some.injEq, List.map_cons]
  rintro b rfl
  split_ifs <;> omega

/-- The row of concrete tangle codes is the standard diagram. -/
theorem isIso_rowCode_montesinosRow (e : ℤ) {r : List ℚ} (hr : ∀ x ∈ r, 2 ≤ x.den) :
    (rowCode (montesinosRow e r)).numeratorClosure.IsIso
      (Diagram.montesinosOfRat e r).toUnoriented := by
  have key : ∀ ls : List (List ℤ), (∀ l ∈ ls, (rationalTangle l).edge (Sum.inr 0) ≠ Sum.inr 3) →
      (rowCode ls).edge (Sum.inr 0) ≠ Sum.inr 3 ∧ (rowCode ls).IsIso
        ((ls.map Diagram.rationalTangle).foldr Diagram.tangleSum
          Diagram.zeroTangle).toUnoriented := by
    intro ls hls
    induction ls with
    | nil => exact ⟨by decide, Diagram.isIso_rationalTangleAux_toUnoriented false []⟩
    | cons l ls ih =>
      obtain ⟨hl, hls⟩ := List.forall_mem_cons.1 hls
      obtain ⟨h0, hi⟩ := ih hls
      exact ⟨edge_sum_zero_ne hl h0,
        Diagram.isIso_sum_tangleSum (Diagram.isIso_rationalTangle_toUnoriented _) hi h0⟩
  refine Diagram.isIso_numeratorClosure_toUnoriented (key _ fun l hl => ?_).2
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    obtain ⟨a, l, hc, hne⟩ := exists_continuedFraction_eq_cons (hr x hx)
    rw [hc]
    exact edge_rationalTangle_zero_ne hne
  · rw [List.mem_singleton.1 hl]
    exact edge_rationalTangle_zero_ne (by simp)

/-- Standard rows with equal invariants have Reidemeister equivalent codes. -/
theorem reidemeisterEquiv_rowCode {e e' : ℤ} {r r' : List ℚ} (hr : ∀ x ∈ r, 2 ≤ x.den)
    (hr' : ∀ x ∈ r', 2 ≤ x.den) (hsum : (e : ℚ) + r.sum = (e' : ℚ) + r'.sum)
    (hσ : (r.map Int.fract).IsRotated (r'.map Int.fract) ∨
      (r.map Int.fract).reverse.IsRotated (r'.map Int.fract)) :
    (rowCode (montesinosRow e r)).numeratorClosure.ReidemeisterEquiv
      (rowCode (montesinosRow e' r')).numeratorClosure := by
  obtain ⟨U, A, hA, hU, hi⟩ := exists_drawsTangle_montesinosOfRat e hr
  obtain ⟨U', A', hA', hU', hi'⟩ := exists_drawsTangle_montesinosOfRat e' hr'
  obtain ⟨w, hw⟩ := exists_lift (isPath_closeWord hA.isPath)
  obtain ⟨L, hL⟩ :=
    LinkDiagram.IsPlanar.exists_represents (SlicedTangle.isPlanar_linkDiagram w)
  obtain ⟨w', L', hw', hL', hiso⟩ := ((same_closeWord_rows hA hA' hsum hσ).draws L).1
    ⟨w, L, hw, hL, ⟨fun _ => false, by
      rw [Link.reverseComponents_false]; exact Link.isIsotopic_refl _⟩⟩
  have hcode : ∀ {e : ℤ} {r : List ℚ} {U : UnorientedVirtualTangleDiagram 4}
      {D : LinkDiagram} {L : Link}, (∀ x ∈ r, 2 ≤ x.den) →
      U.numeratorClosure.IsIso (Diagram.montesinosOfRat e r).toUnoriented →
      U.numeratorClosure.IsIso D.toUnorientedDiagram → D.Represents L →
      (rowCode (montesinosRow e r)).numeratorClosure.Represents L := by
    intro e r U D L hr hi hd hL
    refine ⟨D, (hd.symm.trans hi).trans (isIso_rowCode_montesinosRow e hr).symm,
      fun _ => false, ?_⟩
    rwa [Link.reverseComponents_false]
  exact (hcode hr hi (hU.isIso_linkDiagram w hw) hL).reidemeisterEquiv
    (hcode hr' hi' (hU'.isIso_linkDiagram w' hw') hL') hiso

/-! ### Related rows -/

/-- The values of two rows differ by one power of `-A³` in every ring. -/
def Related (ls ls' : List (List ℤ)) : Prop :=
  ∃ k : ℤ, ∀ {R : Type} [CommRing R] (A : Rˣ),
    value A ls' = (((-(A ^ 3)) ^ k : Rˣ) : R) * value A ls

theorem Related.symm {ls ls' : List (List ℤ)} (h : Related ls ls') : Related ls' ls := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, fun {R} _ A => ?_⟩
  rw [hk A, ← mul_assoc, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, one_mul]

theorem Related.trans {l₁ l₂ l₃ : List (List ℤ)} (h : Related l₁ l₂) (h' : Related l₂ l₃) :
    Related l₁ l₃ := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  refine ⟨k' + k, fun {R} _ A => ?_⟩
  rw [hk' A, hk A, zpow_add, Units.val_mul, mul_assoc]

/-- Rows with Reidemeister equivalent codes are related. -/
theorem related_of_reidemeisterEquiv {ls ls' : List (List ℤ)}
    (h : (rowCode ls).numeratorClosure.ReidemeisterEquiv (rowCode ls').numeratorClosure) :
    Related ls ls' :=
  exists_value_eq h

/-- Standard rows with equal invariants are related. -/
theorem related_montesinosRow {e e' : ℤ} {r r' : List ℚ} (hr : ∀ x ∈ r, 2 ≤ x.den)
    (hr' : ∀ x ∈ r', 2 ≤ x.den) (hsum : (e : ℚ) + r.sum = (e' : ℚ) + r'.sum)
    (hσ : (r.map Int.fract).IsRotated (r'.map Int.fract) ∨
      (r.map Int.fract).reverse.IsRotated (r'.map Int.fract)) :
    Related (montesinosRow e r) (montesinosRow e' r') :=
  related_of_reidemeisterEquiv (reidemeisterEquiv_rowCode hr hr' hsum hσ)

/-! ### The band at the end of a row -/

section Band

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The first coefficient and the second combination are multiplicative. -/
theorem split_combMul (v w : R × R) :
    (combMul (loop A) v w).1 = v.1 * w.1 ∧
      (combMul (loop A) v w).1 + loop A * (combMul (loop A) v w).2 =
        (v.1 + loop A * v.2) * (w.1 + loop A * w.2) :=
  ⟨rfl, by simp only [combMul]; ring⟩

/-- The two multiplicative values of a band. -/
theorem split_bandPair (z : ℤ) :
    (bandPair A z).1 = (((A⁻¹) ^ z : Rˣ) : R) ∧
      (bandPair A z).1 + loop A * (bandPair A z).2 = (((-(A ^ 3)) ^ z : Rˣ) : R) := by
  have hpos : ∀ b : Bool, (crossingPair A b).1 = (((A⁻¹) ^ (if b then (1 : ℤ) else -1) : Rˣ) : R) ∧
      (crossingPair A b).1 + loop A * (crossingPair A b).2 =
        (((-(A ^ 3)) ^ (if b then (1 : ℤ) else -1) : Rˣ) : R) := fun b => by
    have h := A.mul_inv
    have h3 : ((-(A ^ 3))⁻¹ : Rˣ) = -(A⁻¹ ^ 3) := by rw [inv_neg, inv_pow]
    cases b <;> simp only [crossingPair, loop, Bool.false_eq_true, if_false, if_true, zpow_one,
      zpow_neg, inv_inv, h3, Units.val_neg, Units.val_pow_eq_pow_val, true_and]
    · linear_combination (-(A : R)) * h
    · linear_combination (-((A⁻¹ : Rˣ) : R)) * h
  have key : ∀ k : ℕ, ∀ b : Bool,
      let v := (fun v => combMul (loop A) v (crossingPair A b))^[k] (1, 0)
      v.1 = (((A⁻¹) ^ ((if b then (1 : ℤ) else -1) * k) : Rˣ) : R) ∧
        v.1 + loop A * v.2 = (((-(A ^ 3)) ^ ((if b then (1 : ℤ) else -1) * k) : Rˣ) : R) := by
    intro k b
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨h₁, h₂⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [(split_combMul A _ _).1, h₁, (hpos b).1, ← Units.val_mul, ← zpow_add, Nat.cast_succ,
          mul_add, mul_one]
      · rw [(split_combMul A _ _).2, h₂, (hpos b).2, ← Units.val_mul, ← zpow_add, Nat.cast_succ,
          mul_add, mul_one]
  have hz : (if decide (0 < z) then (1 : ℤ) else -1) * z.natAbs = z := by
    by_cases h : 0 < z <;> simp only [h, decide_true, decide_false, if_true, if_false,
      Bool.false_eq_true] <;> omega
  have h := key z.natAbs (decide (0 < z))
  rwa [hz] at h

/-- A row and the same row with its band. -/
theorem split_rowPair_append (ls : List (List ℤ)) (z : ℤ) :
    (rowPair A (ls ++ [[z]])).1 = (rowPair A ls).1 * (bandPair A z).1 ∧
      (rowPair A (ls ++ [[z]])).1 + loop A * (rowPair A (ls ++ [[z]])).2 =
        ((rowPair A ls).1 + loop A * (rowPair A ls).2) *
          ((bandPair A z).1 + loop A * (bandPair A z).2) := by
  have h1 : combMul (loop A) (rationalPair A [z]) (1, 0) = bandPair A z := by
    simp [rationalPair, rationalPairAux, combMul]
  induction ls with
  | nil => simp [rowPair, h1]
  | cons l ls ih =>
    simp only [rowPair, List.cons_append, List.foldr_cons] at ih ⊢
    refine ⟨?_, ?_⟩
    · rw [(split_combMul A _ _).1, ih.1, (split_combMul A _ _).1, mul_assoc]
    · rw [(split_combMul A _ _).2, ih.2, (split_combMul A _ _).2, mul_assoc]

/-- The value of a row with a band, times a circle, is a sum of two exponentials in the band. -/
theorem loop_mul_value_append_band (ls : List (List ℤ)) (z : ℤ) :
    loop A * value A (ls ++ [[z]]) =
      (loop A ^ 2 - 1) * (rowPair A ls).1 * (((A⁻¹) ^ z : Rˣ) : R) +
        ((rowPair A ls).1 + loop A * (rowPair A ls).2) * (((-(A ^ 3)) ^ z : Rˣ) : R) := by
  obtain ⟨h₁, h₂⟩ := split_rowPair_append A ls z
  rw [← (split_bandPair A z).1, ← (split_bandPair A z).2, value]
  linear_combination (loop A ^ 2 - 1) * h₁ + h₂

end Band

end RowBracket

end Canon
