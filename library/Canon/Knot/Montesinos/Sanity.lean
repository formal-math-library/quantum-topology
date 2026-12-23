/-
Tests for Montesinos knots.
-/
import Canon.Knot.Montesinos
import Canon.Knot.Pretzel
import Canon.Diagram.Adequate
import Canon.Diagram.Alternating
import Canon.Diagram.Montesinos.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Knot.PretzelBraid
import Canon.Lemmas.LinkPoly.StateSumBridge

/-!
# Tests for Montesinos knots

* Continued fractions: the continued fraction of a rational number has that number as its value
  and entries of one sign; the values at `-3/2`, `5/2`, `17/5`, at the integers and at `1/q`.
* Diagrams: `M(-1; -1/2)` and `M(0; -3/2)` are the standard diagram of the left-handed trefoil,
  `M(1; 1/2)` that of the right-handed trefoil, `M(2; 1/2)` that of the figure-eight knot;
  `M(0; 1/q₁, …, 1/qₙ)` is the pretzel diagram `P(q₁, …, qₙ)`; the sign of `e` matters.
* Real examples: the two trefoil knots and the figure-eight knot of the 3-sphere are Montesinos
  knots with one rational tangle; the explicit closed braid `Knot.pretzelBraid`, whose projection
  is the pretzel diagram `P(-2, 3, 3)`, is the Montesinos knot `M(0; -1/2, 1/3, 1/3)`, with three
  rational tangles.
* Non-examples: the empty list; lists with an integer entry; the left-handed trefoil with the
  values `M(0; 1/2)`, `M(0; -2/3)` and, by its Jones polynomial, `M(1; -1/2)`; no knot is
  `M(0; 1/2, 1/2, 2/3)`, a Montesinos link with two components.
* Properties: invariance under isotopy; the diagram of a Montesinos knot has exactly one
  component, and a knot is the Montesinos knot `M(e; r₁, …, rₙ)` exactly when the Montesinos link
  `M(e; r₁, …, rₙ)` has one component and is the knot; knots with a pretzel diagram
  `P(q₁, …, qₙ)`, `|qᵢ| ≥ 2`, are the Montesinos knots `M(0; 1/q₁, …, 1/qₙ)`, and the pretzel
  knots `Knot.IsPretzel` of such a list are the Montesinos knots of the inverse values; for three
  values the notion is the numerator closure of the sum of three rational tangles and a band of
  half twists.
-/

namespace Knot

namespace MontesinosSanity

open scoped Manifold

open Diagram Diagram.Example

/-! ### Continued fractions -/

/-- Values of the continued fraction: `-3/2 = -1 + 1/(-2)`, `5/2 = 2 + 1/2`,
`17/5 = 3 + 1/(2 + 1/2)`, `1/3 = 0 + 1/3`, `-1/2 = 0 + 1/(-2)`, `-2/3 = 0 + 1/(-1 + 1/(-2))`,
and the integers `0` and `-4`. -/
theorem continuedFraction_values : continuedFraction (-3 / 2) = [-1, -2] ∧
    continuedFraction (5 / 2) = [2, 2] ∧ continuedFraction (17 / 5) = [3, 2, 2] ∧
    continuedFraction (1 / 3) = [0, 3] ∧ continuedFraction (-1 / 2) = [0, -2] ∧
    continuedFraction (-2 / 3) = [0, -1, -2] ∧ continuedFraction 0 = [0] ∧
    continuedFraction (-4) = [-4] := by
  decide +kernel

/-- With enough steps, the partial quotients of a fraction `p / q` in lowest terms are a continued
fraction with numerator `p` and denominator `q`. -/
theorem fraction_partialQuotients : ∀ (n p q : ℕ), q < n → Nat.Coprime p q →
    fraction (List.map (fun a : ℕ => (a : ℤ)) (partialQuotients n p q)) = ((p : ℤ), (q : ℤ))
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, p, q, h, hc => by
    unfold partialQuotients
    by_cases hq : q = 0
    · subst hq
      have hp : p = 1 := by simpa using hc
      simp [fraction, hp]
    · have hlt : p % q < q := Nat.mod_lt _ (Nat.pos_of_ne_zero hq)
      have hc' : Nat.Coprime q (p % q) := by
        unfold Nat.Coprime at hc ⊢
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hc
      have ih := fraction_partialQuotients n q (p % q) (by omega) hc'
      simp only [hq, if_false, List.map_cons, fraction, ih]
      have := Nat.div_add_mod p q
      refine Prod.ext ?_ rfl
      show ((p / q : ℕ) : ℤ) * (q : ℤ) + ((p % q : ℕ) : ℤ) = (p : ℤ)
      rw [mul_comm]
      exact_mod_cast this

/-- Changing the sign of every entry of a continued fraction changes the sign of its value: the
numerator is multiplied by `(-1) ^ m` and the denominator by `(-1) ^ (m + 1)`, where `m` is the
number of entries. -/
theorem fraction_map_neg : ∀ l : List ℤ, fraction (l.map fun a => -a) =
    ((-1) ^ l.length * (fraction l).1, (-1) ^ (l.length + 1) * (fraction l).2)
  | [] => by simp [fraction]
  | a :: l => by
    simp only [List.map_cons, fraction, fraction_map_neg l, List.length_cons]
    refine Prod.ext ?_ ?_
    · simp only [pow_succ]; ring
    · simp only [pow_succ]; ring

/-- The continued fraction of a negative number is that of its absolute value with all signs
changed. -/
theorem continuedFraction_of_neg {r : ℚ} (h0 : ¬ 0 ≤ r) : continuedFraction r =
    (List.map (fun a : ℕ => (a : ℤ)) (partialQuotients (r.den + 1) r.num.natAbs r.den)).map
      fun a => -a := by
  simp [continuedFraction, h0]

/-- The continued fraction of a rational number has that number as its value. -/
theorem fraction_continuedFraction (r : ℚ) :
    ((fraction (continuedFraction r)).1 : ℚ) / ((fraction (continuedFraction r)).2 : ℚ) = r := by
  have h := fraction_partialQuotients (r.den + 1) r.num.natAbs r.den (Nat.lt_succ_self _) r.reduced
  by_cases h0 : 0 ≤ r
  · have hc : continuedFraction r =
        List.map (fun a : ℕ => (a : ℤ)) (partialQuotients (r.den + 1) r.num.natAbs r.den) := by
      simp [continuedFraction, h0]
    rw [hc, h]
    have hn : 0 ≤ r.num := Rat.num_nonneg.2 h0
    simp only [Int.natAbs_of_nonneg hn]
    exact Rat.num_div_den r
  · have hn : r.num < 0 := Rat.num_neg.2 (not_le.1 h0)
    rw [continuedFraction_of_neg h0, fraction_map_neg, h]
    have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    generalize (List.map (fun a : ℕ => (a : ℤ))
      (partialQuotients (r.den + 1) r.num.natAbs r.den)).length = m
    have hs : ((-1 : ℚ) ^ m) ≠ 0 := by positivity
    have key : (((-1) ^ m * (r.num.natAbs : ℤ) : ℤ) : ℚ) /
        (((-1) ^ (m + 1) * (r.den : ℤ) : ℤ) : ℚ) = (r.num : ℚ) / r.den := by
      have hneg : (r.num : ℚ) < 0 := by exact_mod_cast hn
      push_cast [pow_succ]
      rw [abs_of_neg hneg]
      field_simp
    exact key.trans (Rat.num_div_den r)

/-- The numerator of the continued fraction of a rational number is, up to sign, the numerator of
that number. -/
theorem natAbs_fraction_continuedFraction (r : ℚ) :
    (fraction (continuedFraction r)).1.natAbs = r.num.natAbs := by
  have h := fraction_partialQuotients (r.den + 1) r.num.natAbs r.den (Nat.lt_succ_self _) r.reduced
  by_cases h0 : 0 ≤ r
  · have hc : continuedFraction r =
        List.map (fun a : ℕ => (a : ℤ)) (partialQuotients (r.den + 1) r.num.natAbs r.den) := by
      simp [continuedFraction, h0]
    rw [hc, h]
    exact Int.natAbs_natCast _
  · rw [continuedFraction_of_neg h0, fraction_map_neg, h]
    show ((-1) ^ _ * (r.num.natAbs : ℤ)).natAbs = r.num.natAbs
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    simp

/-- The continued fraction of an integer `a` is `[a]`: its rational tangle is the horizontal band
of `a` half twists. -/
theorem continuedFraction_intCast (a : ℤ) : continuedFraction (a : ℚ) = [a] := by
  unfold continuedFraction
  rw [Rat.num_intCast, Rat.den_intCast]
  by_cases h : 0 ≤ a
  · have h' : (0 : ℚ) ≤ (a : ℚ) := by exact_mod_cast h
    simp [partialQuotients, h', Int.natAbs_of_nonneg h, Nat.mod_one]
  · have h' : ¬ (0 : ℚ) ≤ (a : ℚ) := by exact_mod_cast h
    have : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (by omega)
    simp [partialQuotients, h', this, Nat.mod_one]

/-- The partial quotients of `1 / q` for `q ≥ 2`, with more than `q` steps allowed, are `0`
and `q`. -/
theorem partialQuotients_one (q : ℕ) (hq : 2 ≤ q) : partialQuotients (q + 1) 1 q = [0, q] := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  have h1 : 1 % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  have h0 : 1 / (m + 2) = 0 := Nat.div_eq_of_lt (by omega)
  cases m with
  | zero => simp [partialQuotients]
  | succ m => simp [partialQuotients, h1, h0, Nat.mod_one]

/-- The continued fraction of `1 / q`, for an integer `q` with `|q| ≥ 2`, is `[0, q]`: its
rational tangle is a vertical band of `|q|` crossings. -/
theorem continuedFraction_one_div (q : ℤ) (hq : 2 ≤ |q|) :
    continuedFraction (1 / (q : ℚ)) = [0, q] := by
  unfold continuedFraction
  rcases lt_or_gt_of_ne (show q ≠ 0 by rintro rfl; simp at hq) with hneg | hpos
  · have hq' : (1 : ℚ) / (q : ℚ) = ((-1 : ℤ) : ℚ) / ((-q : ℤ) : ℚ) := by
      push_cast; rw [neg_div_neg_eq]
    have hn : (1 / (q : ℚ)).num = -1 := by
      rw [hq']; exact Rat.num_div_eq_of_coprime (by omega) (by simp)
    have hd : ((1 / (q : ℚ)).den : ℤ) = -q := by
      rw [hq']; exact Rat.den_div_eq_of_coprime (by omega) (by simp)
    have hd' : (1 / (q : ℚ)).den = q.natAbs := by omega
    have h0 : ¬ (0 : ℚ) ≤ 1 / (q : ℚ) := by
      rw [not_le]; exact one_div_neg.2 (by exact_mod_cast hneg)
    rw [hn, hd', show (-1 : ℤ).natAbs = 1 from rfl,
      partialQuotients_one _ (by have := abs_of_neg hneg; omega)]
    have : (q.natAbs : ℤ) = -q := Int.ofNat_natAbs_of_nonpos hneg.le
    simp only [List.map_cons, List.map_nil, if_neg h0, this]
    simp
  · have hq' : (1 : ℚ) / (q : ℚ) = ((1 : ℤ) : ℚ) / ((q : ℤ) : ℚ) := by push_cast; rfl
    have hn : (1 / (q : ℚ)).num = 1 := by
      rw [hq']; exact Rat.num_div_eq_of_coprime hpos (by simp)
    have hd : ((1 / (q : ℚ)).den : ℤ) = q := by
      rw [hq']; exact Rat.den_div_eq_of_coprime hpos (by simp)
    have hd' : (1 / (q : ℚ)).den = q.natAbs := by omega
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by
      exact (one_div_pos.2 (by exact_mod_cast hpos)).le
    rw [hn, hd', show (1 : ℤ).natAbs = 1 from rfl,
      partialQuotients_one _ (by have := abs_of_pos hpos; omega)]
    have : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hpos.le
    simp only [List.map_cons, List.map_nil, if_pos h0, this]
    simp

/-- All entries of the continued fraction of `r` have the sign of `r`. -/
theorem continuedFraction_sign (r : ℚ) (a : ℤ) (ha : a ∈ continuedFraction r) :
    (0 ≤ r → 0 ≤ a) ∧ (r ≤ 0 → a ≤ 0) := by
  unfold continuedFraction at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  by_cases h0 : 0 ≤ r
  · rw [if_pos h0]
    refine ⟨fun _ => Int.natCast_nonneg b, fun h => ?_⟩
    have hr : r = 0 := le_antisymm h h0
    subst hr
    have : b = 0 := by
      simpa [partialQuotients] using hb
    simp [this]
  · rw [if_neg h0]
    exact ⟨fun h => absurd h h0, fun _ => by simp⟩

/-- The continued fraction of `-r` is that of `r` with the sign of every entry changed: the
rational tangle of `-r` is the mirror image of that of `r`. -/
theorem continuedFraction_neg (r : ℚ) :
    continuedFraction (-r) = (continuedFraction r).map fun a => -a := by
  unfold continuedFraction
  rw [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg, List.map_map]
  rcases lt_trichotomy r 0 with h | rfl | h
  · have h1 : (0 : ℚ) ≤ -r := by linarith
    have h2 : ¬ (0 : ℚ) ≤ r := by linarith
    simp [h1, h2, Function.comp_def]
  · simp [partialQuotients]
  · have h1 : ¬ (0 : ℚ) ≤ -r := by linarith
    have h2 : (0 : ℚ) ≤ r := by linarith
    simp [h1, h2, Function.comp_def]

/-! ### The diagram of `M(e; r₁, …, rₖ)` -/

/-- Without half twists, `e = 0`, the diagram is the numerator closure of the sum of the rational
tangles alone: the band of no half twists is the tangle of two horizontal arcs, a unit of the
sum. -/
theorem montesinosOfRat_zero (r : List ℚ) :
    montesinosOfRat 0 r = closedRow (r.map continuedFraction) := by
  have h0 : rationalTangle [0] = zeroTangle := rfl
  simp [montesinosOfRat, closedRow, h0, tangleSum_zeroTangle_right]

/-- Without rational tangles the diagram is the numerator closure of the band of `e` horizontal
half twists, a diagram of a torus link. -/
theorem montesinosOfRat_nil (e : ℤ) : montesinosOfRat e [] = closedRow [[e]] := rfl

/-- The diagram of `M(0; 1/q₁, …, 1/qₙ)`, all `|qᵢ| ≥ 2`, is the pretzel diagram
`P(q₁, …, qₙ)`. -/
theorem montesinosOfRat_pretzel (q : List ℤ) (hq : ∀ x ∈ q, 2 ≤ |x|) :
    montesinosOfRat 0 (q.map fun x : ℤ => 1 / (x : ℚ)) = pretzel q := by
  rw [montesinosOfRat_zero, pretzel, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact continuedFraction_one_div x (hq x hx)

/-- The diagram of `M(e; r₁, …, rₖ)` has as many crossings as the sum of the absolute values of
the entries of the continued fractions of the `rᵢ`, and `|e|` more. -/
theorem numCrossings_montesinosOfRat (e : ℤ) (r : List ℚ) :
    (montesinosOfRat e r).numCrossings =
      (r.map fun x => ((continuedFraction x).map Int.natAbs).sum).sum + e.natAbs := by
  rw [montesinosOfRat, numCrossings_closedRow]
  simp [Function.comp_def]

set_option maxRecDepth 100000 in
/-- The diagrams of `M(-1; -1/2)` and of `M(0; -3/2)` are the standard diagram of the left-handed
trefoil: with one rational tangle, `M(e; r)` is the closure of the tangle of `r + e`. -/
theorem montesinosOfRat_iso_trefoilLeft : (montesinosOfRat (-1) [-1 / 2]).Iso trefoilLeft ∧
    (montesinosOfRat 0 [-3 / 2]).Iso trefoilLeft := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The diagrams of `M(1; 1/2)` and of `M(0; 3/2)` are the standard diagram of the right-handed
trefoil. -/
theorem montesinosOfRat_iso_trefoilRight : (montesinosOfRat 1 [1 / 2]).Iso trefoilRight ∧
    (montesinosOfRat 0 [3 / 2]).Iso trefoilRight := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The diagrams of `M(2; 1/2)`, of `M(-2; -1/2)` and of `M(0; 5/2)` are the standard diagram of
the figure-eight knot. -/
theorem montesinosOfRat_iso_figureEight : (montesinosOfRat 2 [1 / 2]).Iso Example.figureEight ∧
    (montesinosOfRat (-2) [-1 / 2]).Iso Example.figureEight ∧
    (montesinosOfRat 0 [5 / 2]).Iso Example.figureEight := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The direction of the half twists matters: the diagram of `M(-1; -1/2)` is alternating, that
of `M(1; -1/2)`, with three crossings as well, is not. -/
theorem montesinosOfRat_sign : (montesinosOfRat (-1) [-1 / 2]).IsAlternating ∧
    (montesinosOfRat 1 [-1 / 2]).numCrossings = 3 ∧
    ¬ (montesinosOfRat 1 [-1 / 2]).IsAlternating := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The diagram of `M(1; -1/2)` is neither of the two standard diagrams of the trefoils. -/
theorem not_iso_montesinosOfRat_sign : ¬ (montesinosOfRat 1 [-1 / 2]).Iso trefoilLeft ∧
    ¬ (montesinosOfRat 1 [-1 / 2]).Iso trefoilRight := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The diagram of `M(1; -1/2, 1/3, 1/3)`, the pretzel diagram `P(-2, 3, 3)` followed by one half
twist: nine crossings, a knot diagram; with two half twists `M(2; -1/2, 1/3, 1/3)` has ten
crossings and is again a knot diagram, while `M(0; 1/2, 1/2, 2/3)` has two components. -/
theorem montesinosOfRat_three : (montesinosOfRat 1 [-1 / 2, 1 / 3, 1 / 3]).numCrossings = 9 ∧
    (montesinosOfRat 1 [-1 / 2, 1 / 3, 1 / 3]).numComponentsB = 1 ∧
    (montesinosOfRat 2 [-1 / 2, 1 / 3, 1 / 3]).numCrossings = 10 ∧
    (montesinosOfRat 2 [-1 / 2, 1 / 3, 1 / 3]).numComponentsB = 1 ∧
    (montesinosOfRat 0 [1 / 2, 1 / 2, 2 / 3]).numComponentsB = 2 := by
  decide +kernel

/-! ### Real examples -/

/-- A code related by a relabelling to a diagram of a link of the 3-sphere is a diagram of the
link, for a suitable direction. -/
theorem isDiagramOfSphere_of_iso {k : ℕ} {P P' : PD} {o : P.Orientation}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hi : P.Iso P') :
    ∃ o' : P'.Orientation, P'.IsDiagramOfSphere o' K := by
  obtain ⟨L, hK, D, hp, hD⟩ := h
  obtain ⟨o', hp'⟩ := hp.of_iso hi
  exact ⟨o', L, hK, D, hp', hD⟩

/-- The number `-1/2` is not an integer. -/
theorem den_neg_half : ∀ x ∈ [(-1 / 2 : ℚ)], x.den ≠ 1 := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  norm_num

/-- The diagram of `M(-1; -1/2)`, one rational tangle, a vertical band of two crossings, followed
by one half twist, is an alternating diagram with three crossings, and the left-handed trefoil
knot `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`, seen in the 3-sphere, is the
Montesinos knot `M(-1; -1/2)`. -/
theorem isMontesinos_leftTrefoil : (montesinosOfRat (-1) [-1 / 2]).numCrossings = 3 ∧
    (montesinosOfRat (-1) [-1 / 2]).IsAlternating ∧
    IsMontesinos Knot.leftTrefoil.toSphere (-1) [-1 / 2] :=
  ⟨by decide +kernel, montesinosOfRat_sign.1, by simp, den_neg_half, isDiagramOfSphere_of_iso
    Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil
    montesinosOfRat_iso_trefoilLeft.1.symm⟩

/-- The continued fraction of `-3/2` is `-1 + 1/(-2)`, and the left-handed trefoil knot is also
the Montesinos knot `M(0; -3/2)`, without half twists: the integer `e` can be absorbed by the
rational tangle next to it. -/
theorem isMontesinos_leftTrefoil_zero : continuedFraction (-3 / 2) = [-1, -2] ∧
    IsMontesinos Knot.leftTrefoil.toSphere 0 [-3 / 2] := by
  refine ⟨continuedFraction_values.1, by simp, ?_,
    isDiagramOfSphere_of_iso Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil
      montesinosOfRat_iso_trefoilLeft.2.symm⟩
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  norm_num

/-- With all signs changed, the diagram of `M(1; 1/2)` is again alternating with three crossings,
and the right-handed trefoil knot, the mirror image of the left-handed one, is the Montesinos
knot `M(1; 1/2)`. -/
theorem isMontesinos_rightTrefoil : (montesinosOfRat 1 [1 / 2]).numCrossings = 3 ∧
    (montesinosOfRat 1 [1 / 2]).IsAlternating ∧
    IsMontesinos Knot.rightTrefoil.toSphere 1 [1 / 2] := by
  refine ⟨by decide +kernel, by decide +kernel, by simp, ?_, isDiagramOfSphere_of_iso
    Diagram.PD.PresentsSanity.isDiagramOfSphere_rightTrefoil
    montesinosOfRat_iso_trefoilRight.1.symm⟩
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  norm_num

/-- The diagram of `M(2; 1/2)`, a vertical band of two crossings followed by a horizontal band of
two half twists, has four crossings and one component, and the figure-eight knot
`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)`, seen in the 3-sphere, is the Montesinos
knot `M(2; 1/2)` and also, being its own mirror image, the Montesinos knot `M(-2; -1/2)`. -/
theorem isMontesinos_figureEight : (montesinosOfRat 2 [1 / 2]).numCrossings = 4 ∧
    (montesinosOfRat 2 [1 / 2]).numComponentsB = 1 ∧
    IsMontesinos Knot.figureEight.toSphere 2 [1 / 2] ∧
    IsMontesinos Knot.figureEight.toSphere (-2) [-1 / 2] := by
  refine ⟨by decide +kernel, by decide +kernel,
    ⟨by simp, ?_, isDiagramOfSphere_of_iso
      Diagram.PD.PresentsSanity.isDiagramOfSphere_figureEight.1
      montesinosOfRat_iso_figureEight.1.symm⟩, by simp, den_neg_half, isDiagramOfSphere_of_iso
    Diagram.PD.PresentsSanity.isDiagramOfSphere_figureEight.1
    montesinosOfRat_iso_figureEight.2.1.symm⟩
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  norm_num

/-! ### Non-examples -/

/-- No knot is a Montesinos knot of the empty list: there is at least one rational tangle. -/
theorem not_isMontesinos_nil
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (e : ℤ) :
    ¬ IsMontesinos K e [] :=
  fun h => h.1 rfl

/-- The closure of the band of three half twists is a diagram of the left-handed trefoil, but the
trefoil is not `M(3; )`, a Montesinos knot without rational tangles. -/
theorem not_isMontesinos_leftTrefoil_nil :
    (∃ o : (montesinosOfRat 3 []).Orientation,
      (montesinosOfRat 3 []).IsDiagramOfSphere o Knot.leftTrefoil.toSphere) ∧
    ¬ IsMontesinos Knot.leftTrefoil.toSphere 3 [] :=
  ⟨isDiagramOfSphere_of_iso Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil
    closedRow_three_iso_trefoilLeft.symm, not_isMontesinos_nil _ _⟩

/-- A list with an integer entry is not the list of a Montesinos knot. -/
theorem not_isMontesinos_of_den_eq_one
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (e : ℤ) (r : List ℚ)
    (x : ℚ) (hx : x ∈ r) (h1 : x.den = 1) : ¬ IsMontesinos K e r :=
  fun h => h.2.1 x hx h1

/-- No knot is the Montesinos knot of `1/2`, `3` and `1/3`: the second value is an integer. -/
theorem not_isMontesinos_int
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (e : ℤ) :
    ¬ IsMontesinos K e [1 / 2, 3, 1 / 3] :=
  not_isMontesinos_of_den_eq_one K e _ 3 (by simp) rfl

set_option maxRecDepth 100000 in
/-- The diagram that the value `3` alone would give, the closure of the band of three half
twists, is the standard diagram of the left-handed trefoil. -/
theorem montesinosOfRat_int_iso_trefoilLeft : (montesinosOfRat 0 [3]).Iso trefoilLeft := by
  decide +kernel

/-- The left-handed trefoil is not `M(0; 3)`: the value `3` is an integer, although the closure
of its tangle, the band of three half twists, is a diagram of the trefoil. -/
theorem not_isMontesinos_leftTrefoil_three :
    (∃ o : (montesinosOfRat 0 [3]).Orientation,
      (montesinosOfRat 0 [3]).IsDiagramOfSphere o Knot.leftTrefoil.toSphere) ∧
    ¬ IsMontesinos Knot.leftTrefoil.toSphere 0 [3] :=
  ⟨isDiagramOfSphere_of_iso Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil
    montesinosOfRat_int_iso_trefoilLeft.symm, not_isMontesinos_of_den_eq_one _ _ _ 3 (by simp) rfl⟩

/-- The left-handed trefoil is not the Montesinos knot `M(0; 1/2)`: the diagram of `M(0; 1/2)`
has two crossings, and every diagram of the trefoil has at least three. -/
theorem not_isMontesinos_leftTrefoil_half : ¬ IsMontesinos Knot.leftTrefoil.toSphere 0 [1 / 2] := by
  rintro ⟨-, -, o, ho⟩
  have h3 := Diagram.PD.PresentsSanity.three_le_numCrossings_of_isDiagramOf_leftTrefoil _ o
    (Diagram.PD.isDiagramOfSphere_toSphere_iff.1 ho)
  revert h3
  decide +kernel

/-- No knot is a Montesinos knot `M(0; r)` with the numerator of `r` even: the numerator closure
of the rational tangle of `p/q`, `p` even, has at least two components. -/
theorem not_isMontesinos_of_even_num
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (r : ℚ)
    (hr : Even r.num) : ¬ IsMontesinos K 0 [r] := by
  rintro ⟨-, -, o, ho⟩
  have h := ho.numComponents_eq
  rw [montesinosOfRat_zero] at h
  have hp : Even (Diagram.fraction (continuedFraction r)).1 := by
    rw [← Int.natAbs_even, natAbs_fraction_continuedFraction, Int.natAbs_even]
    exact hr
  have h' := Diagram.one_lt_numComponents_closedRow_of_one _ hp
  simp only [List.map_cons, List.map_nil] at h
  omega

/-- The left-handed trefoil is the Montesinos knot `M(0; -3/2)`, and it is not the Montesinos
knot of the inverse value, `M(0; -2/3)`, which is a link of two components. -/
theorem not_isMontesinos_leftTrefoil_inv : ¬ IsMontesinos Knot.leftTrefoil.toSphere 0 [-2 / 3] :=
  not_isMontesinos_of_even_num _ _ (by
    have h : (-2 / 3 : ℚ).num = -2 := by norm_num
    rw [h]
    decide)

set_option maxRecDepth 100000 in
/-- The left-handed trefoil is the Montesinos knot `M(-1; -1/2)`, and it is not `M(1; -1/2)`,
with the half twist in the other direction: every diagram of `M(1; -1/2)` has another Jones
polynomial than the trefoil. -/
theorem not_isMontesinos_leftTrefoil_one : ¬ IsMontesinos Knot.leftTrefoil.toSphere 1 [-1 / 2] := by
  rintro ⟨-, -, o, ho⟩
  have hj := (Diagram.PD.PresentsSanity.jones_eq_of_isDiagramOfSphere _ _ o trefoilLeftOrientation
    _ _ ho Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil (Knot.Link.IsotopicB.refl _)).2
  have hw : (montesinosOfRat 1 [-1 / 2]).writhe o = -1 :=
    LinkPoly.KauffmanBracketSanity.writhe_of_table _ (· = -1) (by decide +kernel) o
  have h1 := LinkPoly.writhe_eq_sub (montesinosOfRat 1 [-1 / 2]) o
  have h2 := LinkPoly.card_pos_add_card_neg (montesinosOfRat 1 [-1 / 2]) o
  have hn : (montesinosOfRat 1 [-1 / 2]).numCrossings = 3 := by decide +kernel
  have hp : (Finset.univ.filter fun c => (montesinosOfRat 1 [-1 / 2]).sign o c = 1).card = 1 := by
    omega
  have hm : (Finset.univ.filter fun c => (montesinosOfRat 1 [-1 / 2]).sign o c = -1).card = 2 := by
    omega
  have h3 := congrArg (fun p => LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101))
    LinkPoly.KauffmanBracketSanity.two p) hj
  simp only [LinkPoly.JonesSanity.eval₂_jones] at h3
  unfold LinkPoly.jonesAt at h3
  rw [hp, hm] at h3
  revert h3
  decide +kernel

/-! ### Properties -/

/-- A knot isotopic to the Montesinos knot `M(e; r₁, …, rₖ)` is the Montesinos knot
`M(e; r₁, …, rₖ)`. -/
theorem isMontesinos_of_isotopic
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {e : ℤ} {r : List ℚ}
    (h : IsMontesinos K e r) (hK : K.IsotopicB K') : IsMontesinos K' e r := by
  obtain ⟨h0, hr, o, ho⟩ := h
  exact ⟨h0, hr, o, ho.of_isotopic hK⟩

/-- The diagram of a Montesinos knot `M(e; r₁, …, rₙ)` has exactly one component; it is the
numerator closure of a sum of `n + 1` tangles, `n ≥ 1`, the last of them the band of `e` half
twists, and the values of the others are the `rᵢ`. -/
theorem exists_closedRow_of_isMontesinos
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {e : ℤ} {r : List ℚ}
    (h : IsMontesinos K e r) :
      (montesinosOfRat e r).numComponentsB = 1 ∧ 0 < r.length ∧
      ∃ a : List (List ℤ), a.length = r.length ∧ montesinosOfRat e r = closedRow (a ++ [[e]]) ∧
        List.Forall₂ (fun l x => ((Diagram.fraction l).1 : ℚ) / ((Diagram.fraction l).2 : ℚ) = x)
          a r := by
  obtain ⟨h0, -, o, ho⟩ := h
  refine ⟨ho.numComponents_eq, List.length_pos_iff.2 h0,
    r.map continuedFraction, by simp, rfl, ?_⟩
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.2 fun x _ => fraction_continuedFraction x

/-- A Montesinos knot is a Montesinos link with exactly one component: a knot is the Montesinos
knot `M(e; r₁, …, rₙ)` exactly when the list is not empty, none of its entries is an integer, the
diagram of the Montesinos link `M(e; r₁, …, rₙ)` has exactly one component, and it is a diagram
of the knot. -/
theorem isMontesinos_iff_numComponentsB_eq_one
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (e : ℤ) (r : List ℚ) :
    IsMontesinos K e r ↔ r ≠ [] ∧ (∀ x ∈ r, x.den ≠ 1) ∧
      (montesinosOfRat e r).numComponentsB = 1 ∧
      ∃ o : (montesinosOfRat e r).Orientation, (montesinosOfRat e r).IsDiagramOfSphere o K :=
  ⟨fun h => ⟨h.1, h.2.1, (exists_closedRow_of_isMontesinos h).1, h.2.2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- A Montesinos link with more than one component is not a Montesinos knot: the diagram of
`M(0; 1/2, 1/2, 2/3)` has two components, and no knot is `M(0; 1/2, 1/2, 2/3)`, although none of
the three values is an integer. -/
theorem not_isMontesinos_two_components
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (montesinosOfRat 0 [1 / 2, 1 / 2, 2 / 3]).numComponentsB = 2 ∧
    (∀ x ∈ [(1 / 2 : ℚ), 1 / 2, 2 / 3], x.den ≠ 1) ∧
    ¬ IsMontesinos K 0 [1 / 2, 1 / 2, 2 / 3] := by
  have h2 : (montesinosOfRat 0 [1 / 2, 1 / 2, 2 / 3]).numComponentsB = 2 :=
    montesinosOfRat_three.2.2.2.2
  refine ⟨h2, ?_, fun h => ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · have h1 := (exists_closedRow_of_isMontesinos h).1
    omega

/-- The inverse of an integer of absolute value at least `2` is not an integer. -/
theorem den_one_div_ne_one (q : ℤ) (hq : 2 ≤ |q|) : ((1 : ℚ) / q).den ≠ 1 := by
  intro h
  have hq0 : (q : ℚ) ≠ 0 := by
    intro h0
    have : q = 0 := by exact_mod_cast h0
    rw [this] at hq
    simp at hq
  have h2 : (((1 : ℚ) / q).num : ℚ) = (1 : ℚ) / q := (Rat.den_eq_one_iff _).1 h
  have h3 : (((1 : ℚ) / q).num : ℚ) * q = 1 := by
    rw [h2]
    field_simp
  have h4 : ((1 : ℚ) / q).num * q = 1 := by exact_mod_cast h3
  have h5 : IsUnit q := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h4)
  rcases Int.isUnit_iff.1 h5 with rfl | rfl <;> simp at hq

/-- A knot with a pretzel diagram `P(q₁, …, qₙ)`, `n ≥ 1` and all `|qᵢ| ≥ 2`, is the Montesinos
knot `M(0; 1/q₁, …, 1/qₙ)`. -/
theorem isMontesinos_of_pretzel
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (q : List ℤ)
    (hne : q ≠ []) (hq : ∀ x ∈ q, 2 ≤ |x|) (o : (Diagram.pretzel q).Orientation)
    (h : (Diagram.pretzel q).IsDiagramOfSphere o K) :
    IsMontesinos K 0 (q.map fun x : ℤ => (1 : ℚ) / (x : ℚ)) := by
  refine ⟨by simpa using hne, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact den_one_div_ne_one y (hq y hy)
  · rw [montesinosOfRat_pretzel q hq]
    exact ⟨o, h⟩

/-- Pretzel knots are Montesinos knots: for `n ≥ 1` integers `q₁, …, qₙ` of absolute value at
least `2`, a knot is the pretzel knot `P(q₁, …, qₙ)` exactly when it is the Montesinos knot
`M(0; 1/q₁, …, 1/qₙ)`. -/
theorem isPretzel_iff_isMontesinos
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (q : List ℤ)
    (hne : q ≠ []) (hq : ∀ x ∈ q, 2 ≤ |x|) :
    IsPretzel q K ↔ IsMontesinos K 0 (q.map fun x : ℤ => (1 : ℚ) / (x : ℚ)) := by
  constructor
  · rintro ⟨o, ho⟩
    exact isMontesinos_of_pretzel K q hne hq o ho
  · rintro ⟨-, -, ho⟩
    rw [montesinosOfRat_pretzel q hq] at ho
    exact ho

/-- A knot with the pretzel diagram `P(-2, 3, 7)` is the Montesinos knot `M(0; -1/2, 1/3, 1/7)`,
with three rational tangles. -/
theorem isMontesinos_of_pretzel_237
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : (Diagram.pretzel [-2, 3, 7]).Orientation)
    (h : (Diagram.pretzel [-2, 3, 7]).IsDiagramOfSphere o K) :
    IsMontesinos K 0 [-1 / 2, 1 / 3, 1 / 7] := by
  have := isMontesinos_of_pretzel K [-2, 3, 7] (by simp) (by decide) o h
  norm_num at this
  convert this using 2
  norm_num

/-! ### A Montesinos knot with three rational tangles -/

/-- The knot `Knot.pretzelBraid`, the closed curve `t ↦ (r t cos 3t, r t sin 3t, r' t)` with
`r t = 3 + √3 cos 2t + cos 4t`, whose vertical projection is the pretzel diagram `P(-2, 3, 3)`,
seen in the 3-sphere, is the Montesinos knot `M(0; -1/2, 1/3, 1/3)`: a Montesinos knot with
three rational tangles. -/
theorem isMontesinos_pretzelBraid :
    IsMontesinos Knot.pretzelBraid.toSphere 0 [-1 / 2, 1 / 3, 1 / 3] := by
  have := isMontesinos_of_pretzel Knot.pretzelBraid.toSphere [-2, 3, 3] (by simp) (by decide)
    Knot.pretzelBraidOrientation Knot.isDiagramOfSphere_pretzelBraid
  norm_num at this
  convert this using 2
  norm_num

/-- An explicit Montesinos knot with three rational tangles, with nothing assumed: the closed
curve `t ↦ (r t cos 3t, r t sin 3t, -(2√3 sin 2t) - 4 sin 4t)`, `r t = 3 + √3 cos 2t + cos 4t`,
is a knot in `ℝ³`, and its image in the 3-sphere is the Montesinos knot
`M(0; -1/2, 1/3, 1/3)`. -/
theorem exists_isMontesinos_three :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, L 0 t =
        !₂[(3 + √3 * Real.cos (2 * t) + Real.cos (4 * t)) * Real.cos (3 * t),
          (3 + √3 * Real.cos (2 * t) + Real.cos (4 * t)) * Real.sin (3 * t),
          -(2 * √3 * Real.sin (2 * t)) - 4 * Real.sin (4 * t)]) ∧
      IsMontesinos L.toSphere 0 [-1 / 2, 1 / 3, 1 / 3] :=
  ⟨Knot.pretzelBraid, fun _ => rfl, isMontesinos_pretzelBraid⟩

/-- A knot with the standard pretzel diagram `P(-2, 3, p)`, `|p| ≥ 2`, is the Montesinos knot
`M(0; -1/2, 1/3, 1/p)`. -/
theorem isMontesinos_of_pretzel_neg_two_three (p : ℤ) (hp : 2 ≤ |p|)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : (Diagram.pretzel [-2, 3, p]).Orientation)
    (h : (Diagram.pretzel [-2, 3, p]).IsDiagramOfSphere o K) :
    IsMontesinos K 0 [-1 / 2, 1 / 3, 1 / (p : ℚ)] := by
  have := isMontesinos_of_pretzel K [-2, 3, p] (by simp) (by simpa using hp) o h
  norm_num at this
  rw [show ([-1 / 2, 1 / 3, 1 / (p : ℚ)] : List ℚ) = [-(1 / 2), 1 / 3, (p : ℚ)⁻¹] by norm_num]
  exact this

/-! ### Three rational tangles -/

/-- For a list of three values the notion says: none of the three values is an integer, and the
numerator closure of the sum of the three rational tangles of their continued fractions and of
the band of `e` half twists is a diagram of the knot. -/
theorem isMontesinos_three_iff
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (e : ℤ) (r₁ r₂ r₃ : ℚ) :
    IsMontesinos K e [r₁, r₂, r₃] ↔ (r₁.den ≠ 1 ∧ r₂.den ≠ 1 ∧ r₃.den ≠ 1) ∧
      ∃ o : (Diagram.numerator (Diagram.tangleSum (Diagram.rationalTangle (continuedFraction r₁))
          (Diagram.tangleSum (Diagram.rationalTangle (continuedFraction r₂))
            (Diagram.tangleSum (Diagram.rationalTangle (continuedFraction r₃))
              (Diagram.rationalTangle [e]))))).Orientation,
        (Diagram.numerator (Diagram.tangleSum (Diagram.rationalTangle (continuedFraction r₁))
          (Diagram.tangleSum (Diagram.rationalTangle (continuedFraction r₂))
            (Diagram.tangleSum (Diagram.rationalTangle (continuedFraction r₃))
              (Diagram.rationalTangle [e]))))).IsDiagramOfSphere o K := by
  have hd : montesinosOfRat e [r₁, r₂, r₃] =
      Diagram.numerator (Diagram.tangleSum (Diagram.rationalTangle (continuedFraction r₁))
        (Diagram.tangleSum (Diagram.rationalTangle (continuedFraction r₂))
          (Diagram.tangleSum (Diagram.rationalTangle (continuedFraction r₃))
            (Diagram.rationalTangle [e])))) := by
    simp [montesinosOfRat, closedRow, tangleSum_zeroTangle_right]
  constructor
  · rintro ⟨-, hden, ho⟩
    rw [hd] at ho
    exact ⟨⟨hden r₁ (by simp), hden r₂ (by simp), hden r₃ (by simp)⟩, ho⟩
  · rintro ⟨⟨h1, h2, h3⟩, ho⟩
    refine ⟨by simp, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hd]
      exact ho

end MontesinosSanity

end Knot
