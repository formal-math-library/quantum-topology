/-
The standard diagram of a Montesinos link is drawn by a row of tangle words.
-/
import Canon.Bridge.Proofs.Diagram.PretzelCode
import Canon.Bridge.Proofs.Montesinos.TangleDrawing
import Canon.Knot.Montesinos

/-!
# Words for the standard diagrams of Montesinos links

The rational tangle of a continued fraction of a number that is not an integer has no arc between
its left ends, so a row of such tangles has the same code in the two parts of the library of tangle
diagrams.  A word that draws this row is a row of tangles of those numbers.

## Main results

* `Canon.UnorientedWord.exists_drawsTangle_montesinosOfRat`
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum

/-- After a band that is not empty has been added, the top right end is not joined to the bottom
right one. -/
theorem edge_sum_integerTangle_two_ne (U : UnorientedVirtualTangleDiagram 4) {a : ℤ} (ha : a ≠ 0) :
    (U.sum (integerTangle a)).edge (inr 2) ≠ inr 3 := by
  obtain ⟨n, hn⟩ : ∃ n, a.natAbs = n + 1 := ⟨a.natAbs - 1, by omega⟩
  rw [integerTangle_eq_band, hn, band_succ]
  exact IsIso.edge_end_ne (isIso_sum_sum (edge_band_zero_ne _ n) (edge_singleCrossing_zero_ne _)
    (band_succ _ n ▸ edge_band_zero_ne _ (n + 1))) (edge_sum_singleCrossing_two_ne _ _ 3)

/-- The rational tangle of a continued fraction whose second entry, if there is one, is not zero
has no arc between its left ends. -/
theorem edge_rationalTangle_zero_ne {a : ℤ} {l : List ℤ} (hl : ∀ b ∈ l.head?, b ≠ 0) :
    (rationalTangle (a :: l)).edge (inr 0) ≠ inr 3 := by
  show ((rationalTangleAux false l).sum (integerTangle a)).edge (inr 0) ≠ inr 3
  refine edge_sum_zero_ne ?_ (by rw [integerTangle_eq_band]; exact edge_band_zero_ne _ _)
  cases l with
  | nil =>
    show zeroTangle.edge (inr 0) ≠ inr 3
    decide
  | cons b l =>
    set X := (rationalTangleAux true l).quarterTurnBack.sum (integerTangle (-b))
    have hX : X.edge (inr 2) ≠ inr 3 :=
      edge_sum_integerTangle_two_ne _ (neg_ne_zero.2 (hl b rfl))
    refine fun h => hX ?_
    have h' : Sum.map id (Equiv.addRight (1 : Fin 4)) (X.edge (inr 3)) = inr 3 := h
    rcases hz : X.edge (inr 3) with y | i
    · rw [hz] at h'
      exact absurd h' Sum.inl_ne_inr
    · rw [hz] at h'
      have hi : i = 2 := by
        have := Sum.inr_injective h'
        revert this
        fin_cases i <;> decide
      rw [← hi, ← hz, X.edge_edge]

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.UnorientedWord

open UnorientedVirtualTangleDiagram

private theorem continuedFraction_eq_cons {x : ℚ} (hx : 2 ≤ x.den) :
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

private theorem exists_fraction_partialQuotients {s : ℤ} (hs : s = 1 ∨ s = -1) : ∀ n p q : ℕ,
    q < n → p.Coprime q → ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      Diagram.fraction ((Diagram.partialQuotients n p q).map fun a : ℕ => s * (a : ℤ)) =
        (t * (s * p), t * (q : ℤ))
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, p, q, h, hc => by
    by_cases hq : q = 0
    · obtain rfl : p = 1 := by simpa [hq] using hc
      refine ⟨s, hs, ?_⟩
      rcases hs with rfl | rfl <;> simp [Diagram.partialQuotients, Diagram.fraction, hq]
    · have hc' : q.Coprime (p % q) := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hc
      obtain ⟨t, ht, ih⟩ := exists_fraction_partialQuotients hs n q (p % q)
        (by have := Nat.mod_lt p (Nat.pos_of_ne_zero hq); omega) hc'
      refine ⟨t * s, by rcases ht with rfl | rfl <;> rcases hs with rfl | rfl <;> simp, ?_⟩
      have hd : ((p / q : ℕ) : ℤ) * q + ((p % q : ℕ) : ℤ) = p := by
        exact_mod_cast (Nat.mul_comm _ _ ▸ Nat.div_add_mod p q :)
      simp only [Diagram.partialQuotients, hq, if_false, List.map_cons, Diagram.fraction, ih]
      rcases hs with rfl | rfl <;> refine Prod.ext ?_ (by ring) <;>
        linear_combination t * hd

private theorem fraction_continuedFraction_eq (x : ℚ) :
    Diagram.fraction (Diagram.continuedFraction x) = (x.num, (x.den : ℤ)) ∨
      Diagram.fraction (Diagram.continuedFraction x) = (-x.num, -(x.den : ℤ)) := by
  obtain ⟨s, hs, hx, hl⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * (x.num.natAbs : ℤ) = x.num ∧
      Diagram.continuedFraction x = (Diagram.partialQuotients (x.den + 1) x.num.natAbs x.den).map
        fun a : ℕ => s * (a : ℤ) := by
    by_cases h : 0 ≤ x
    · have := Rat.num_nonneg.2 h
      exact ⟨1, Or.inl rfl, by omega, by simp [Diagram.continuedFraction, h]⟩
    · have := Rat.num_neg.2 (not_le.1 h)
      exact ⟨-1, Or.inr rfl, by omega, by simp [Diagram.continuedFraction, h]⟩
  obtain ⟨t, ht, h⟩ := exists_fraction_partialQuotients hs _ _ x.den (Nat.lt_succ_self _) x.reduced
  rw [hl, h, hx]
  rcases ht with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-- A row of rational tangles with no arcs between left ends is drawn by a row of tangle words of
their fractions. -/
theorem exists_drawsTangle_row : ∀ {r : List ℚ} {ls : List (List ℤ)},
    List.Forall₂ (fun x l => (rationalTangle l).edge (Sum.inr 0) ≠ Sum.inr 3 ∧
      (Diagram.fraction l = (x.num, (x.den : ℤ)) ∨
        Diagram.fraction l = (-x.num, -(x.den : ℤ)))) r ls →
    ∃ T A, IsRowOf r A ∧ DrawsTangle T A ∧ T.edge (Sum.inr 0) ≠ Sum.inr 3 ∧
      T.IsIso ((ls.map Diagram.rationalTangle).foldr Diagram.tangleSum
        Diagram.zeroTangle).toUnoriented
  | _, _, .nil => ⟨zeroTangle, _, isRowOf_nil, drawsTangle_zero, by decide,
      Diagram.isIso_rationalTangleAux_toUnoriented false []⟩
  | _, _, .cons h hs => by
    obtain ⟨T, A, hA, hT, hT0, hi⟩ := exists_drawsTangle_row hs
    obtain ⟨B, hB, hx⟩ := exists_drawsTangle_rationalTangle h.2
    exact ⟨_, _, IsRowOf.cons hx hA, hB.addWord hT, edge_sum_zero_ne h.1 hT0,
      Diagram.isIso_sum_tangleSum (Diagram.isIso_rationalTangle_toUnoriented _) hi hT0⟩

/-- The standard diagram of a Montesinos link is the numerator closure of a code drawn by a row
of tangles of its fractions followed by a band. -/
theorem exists_drawsTangle_montesinosOfRat (e : ℤ) {r : List ℚ} (hr : ∀ x ∈ r, 2 ≤ x.den) :
    ∃ T A, IsRowOf (r ++ [(e : ℚ)]) A ∧ DrawsTangle T A ∧
      T.numeratorClosure.IsIso (Diagram.montesinosOfRat e r).toUnoriented := by
  have hedge : ∀ x ∈ r,
      (rationalTangle (Diagram.continuedFraction x)).edge (Sum.inr 0) ≠ Sum.inr 3 := fun x hx => by
    obtain ⟨a, l, hl, hne⟩ := continuedFraction_eq_cons (hr x hx)
    rw [hl]
    exact edge_rationalTangle_zero_ne hne
  obtain ⟨T, A, hA, hT, -, hi⟩ := exists_drawsTangle_row (r := r ++ [(e : ℚ)])
    (ls := r.map Diagram.continuedFraction ++ [[e]]) (List.rel_append (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun x hx => ⟨hedge x hx, fraction_continuedFraction_eq x⟩))
      (.cons ⟨edge_rationalTangle_zero_ne (by simp), Or.inl (by simp [Diagram.fraction])⟩ .nil))
  exact ⟨T, A, hA, hT, Diagram.isIso_numeratorClosure_toUnoriented hi⟩

end Canon.UnorientedWord
