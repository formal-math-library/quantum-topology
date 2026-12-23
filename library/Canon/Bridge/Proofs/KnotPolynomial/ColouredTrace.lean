/-
The quantum trace of a coloured braid word and the state sum in integral colours.
-/
import Canon.Bridge.Proofs.KnotPolynomial.BraidWeights
import Canon.ColoredJones.StateSum
import Canon.Lemmas.ColoredJones.BraidingInverse
import Canon.Lemmas.ColoredJones.StateSumMultisum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidValue

/-!
# The quantum trace of a braid word with several colours in the two parts of the library

The braiding operators `B₊(n₁, n₂)` and `B₋(n₁, n₂)` of Garoufalidis and Lê in the variable `T` and
the braiding of two irreducible weight modules of the other part of the library in `A = T⁻¹` differ by a change
of basis: the label `a` of a strand of colour `n` becomes `n - 1 - a` and is rescaled by
`A ^ (2 a (a - (n - 1))) [a]!`.  So the quantum trace of a word whose strands carry the colours of
their components is the state sum in integral colours.

## Main results

* `ColoredJones.wordMatrix_colourWeight_mul_colourGauge`: the operators of a coloured word are
  conjugate.
* `ColoredJones.intLaurentToRatFunc_braidValue`: the state sum is the quantum trace.
-/

noncomputable section

open LaurentPolynomial

namespace ColoredJones

open Canon.QHolonomicity (bracketUnit quantumUnit raisingScalar transitionEntry entryExponent)

/-- The product `{N}_k` is `braceFactorial`. -/
theorem braceProduct_eq_braceFactorial_apply (N : ℤ) (k : ℕ) :
    braceProduct N k = braceFactorial N k :=
  rfl

/-- The gauge at the label `x` of a strand of colour `n`: `A ^ (2 x (x - (n - 1))) [x]!`. -/
def colourGauge (n x : ℕ) : RatFunc ℚ :=
  ((bracketUnit ^ (2 * (x : ℤ) * ((x : ℤ) - ((n : ℤ) - 1))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
    Canon.qFactorial (quantumUnit bracketUnit) x

/-- The gauge never vanishes. -/
theorem colourGauge_ne_zero (n x : ℕ) : colourGauge n x ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (qFactorial_bracketUnit_ne_zero x)

/-- The entry of a positive crossing of two colours, conjugate by the gauge. -/
theorem toA_crossingPlus {n₁ n₂ a b c d : ℕ} (ha : a < n₁) (hb : b < n₂) (hc : c < n₂)
    (hd : d < n₁) :
    toA (crossingPlus n₁ n₂ a b c d) * (colourGauge n₁ a * colourGauge n₂ b) =
      colourGauge n₂ c * colourGauge n₁ d *
        transitionEntry bracketUnit true ((n₁ : ℤ) - 1) ((n₂ : ℤ) - 1)
          ((n₁ - 1 - d : ℕ) : ℤ) ((n₂ - 1 - c : ℕ) : ℤ) ((n₁ - 1 - a : ℕ) : ℤ)
          ((n₂ - 1 - b : ℕ) : ℤ) := by
  rw [transitionEntry]
  by_cases hs : c + d = a + b
  swap
  · rw [crossingPlus, if_neg fun h => hs h.2, if_neg (by omega), map_zero]
    ring
  rw [if_pos (show ((n₂ - 1 - b : ℕ) : ℤ) - (n₂ - 1 - c : ℕ) =
    ((n₁ - 1 - d : ℕ) : ℤ) - (n₁ - 1 - a : ℕ) by omega)]
  by_cases hbc : b ≤ c
  swap
  · rw [crossingPlus, if_neg fun h => hbc h.1, map_zero, zero_mul]
    by_cases h0 : Canon.QHolonomicity.irreducibleEntry bracketUnit true ((n₁ : ℤ) - 1)
        ((n₂ : ℤ) - 1) ((n₁ - 1 - d : ℕ) : ℤ) ((n₂ - 1 - c : ℕ) : ℤ)
        (((n₁ - 1 - d : ℕ) : ℤ) - (n₁ - 1 - a : ℕ)) = 0
    · rw [h0, mul_zero]
    · have := Canon.QHolonomicity.range_of_irreducibleEntry_ne_zero bracketUnit h0
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbc
  obtain rfl : a = d + k := by omega
  obtain ⟨r, rfl⟩ : ∃ r, n₁ = d + k + r + 1 := ⟨n₁ - (d + k) - 1, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, n₂ = M + 1 := ⟨n₂ - 1, by omega⟩
  rw [crossingPlus, if_pos ⟨by omega, hs⟩, Nat.add_sub_cancel_left, coeffPlus,
    show ((d + k + r + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - ((d + k : ℕ) : ℤ) = ((r + k : ℕ) : ℤ) by
      push_cast; ring]
  simp only [map_mul, map_pow, map_neg, map_one, toA_T, toA_qBinomial,
    braceProduct_eq_braceFactorial_apply, toA_braceFactorial, Nat.add_sub_cancel]
  rw [show ((d + k + r + 1 : ℕ) : ℤ) - 1 = ((d + k + r : ℕ) : ℤ) by push_cast; ring,
    show ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) by push_cast; ring,
    show ((d + k + r - d : ℕ) : ℤ) - (d + k + r - (d + k) : ℕ) = (k : ℤ) by omega,
    Canon.QHolonomicity.irreducibleEntry_natCast bracketUnit (by omega) (by omega) (by omega),
    show d + k + r - d - k = r by omega,
    show d + k + r - (d + k + r - d) + k = d + k by omega,
    show d + k + r - (d + k + r - d) = d by omega,
    show d + k + r - d = r + k by omega]
  have hexp : bracketUnit ^ (- -((((d + k + r : ℕ) : ℤ) - 2 * ((d + k : ℕ) : ℤ)) *
        ((M : ℤ) - 2 * (b : ℤ)) + (k : ℤ) * ((k : ℤ) - 1))) *
      (bracketUnit ^ (2 * ((d + k : ℕ) : ℤ) * (((d + k : ℕ) : ℤ) - ((d + k + r : ℕ) : ℤ))) *
        bracketUnit ^ (2 * (b : ℤ) * ((b : ℤ) - (M : ℤ)))) =
      bracketUnit ^ (2 * ((b + k : ℕ) : ℤ) * (((b + k : ℕ) : ℤ) - (M : ℤ))) *
        bracketUnit ^ (2 * (d : ℤ) * ((d : ℤ) - ((d + k + r : ℕ) : ℤ))) *
        bracketUnit ^ entryExponent true ((d + k + r : ℕ) : ℤ) (M : ℤ) ((r + k : ℕ) : ℤ)
          ((M - (b + k) : ℕ) : ℤ) (k : ℤ) := by
    simp only [← zpow_add]
    congr 1
    rw [entryExponent, if_pos rfl,
      show ((M - (b + k) : ℕ) : ℤ) = (M : ℤ) - ((b + k : ℕ) : ℤ) by omega]
    push_cast
    ring
  have hsign : (-1 : RatFunc ℚ) ^ (k * 2) = 1 := by rw [mul_comm, pow_mul]; simp
  have hexp' := congrArg Units.val hexp
  simp only [Units.val_mul] at hexp'
  simp only [colourGauge, show ((d + k + r + 1 : ℕ) : ℤ) - 1 = ((d + k + r : ℕ) : ℤ) by
    push_cast; ring, show ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) by push_cast; ring]
  have := qFactorial_bracketUnit_ne_zero k
  have := qFactorial_bracketUnit_ne_zero b
  have := qFactorial_bracketUnit_ne_zero r
  have := qFactorial_bracketUnit_ne_zero d
  field_simp
  linear_combination
    (raisingScalar bracketUnit true ^ k * (-1) ^ (k * 2) *
      Canon.qFactorial (quantumUnit bracketUnit) (b + k) *
      Canon.qFactorial (quantumUnit bracketUnit) (r + k) *
      Canon.qFactorial (quantumUnit bracketUnit) (d + k)) * hexp' +
    (raisingScalar bracketUnit true ^ k *
      Canon.qFactorial (quantumUnit bracketUnit) (b + k) *
      Canon.qFactorial (quantumUnit bracketUnit) (r + k) *
      Canon.qFactorial (quantumUnit bracketUnit) (d + k) *
      ((bracketUnit ^ (2 * ((b + k : ℕ) : ℤ) * (((b + k : ℕ) : ℤ) - (M : ℤ))) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      ((bracketUnit ^ (2 * (d : ℤ) * ((d : ℤ) - ((d + k + r : ℕ) : ℤ))) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) *
      ((bracketUnit ^ entryExponent true ((d + k + r : ℕ) : ℤ) (M : ℤ) ((r + k : ℕ) : ℤ)
          ((M - (b + k) : ℕ) : ℤ) (k : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) * hsign

/-- The entry of a negative crossing of two colours, conjugate by the gauge. -/
theorem toA_crossingMinus {n₁ n₂ a b c d : ℕ} (ha : a < n₁) (hb : b < n₂) (hc : c < n₂)
    (hd : d < n₁) :
    toA (crossingMinus n₁ n₂ a b c d) * (colourGauge n₁ a * colourGauge n₂ b) =
      colourGauge n₂ c * colourGauge n₁ d *
        transitionEntry bracketUnit false ((n₂ : ℤ) - 1) ((n₁ : ℤ) - 1)
          ((n₂ - 1 - c : ℕ) : ℤ) ((n₁ - 1 - d : ℕ) : ℤ) ((n₂ - 1 - b : ℕ) : ℤ)
          ((n₁ - 1 - a : ℕ) : ℤ) := by
  rw [transitionEntry]
  by_cases hs : c + d = a + b
  swap
  · rw [crossingMinus, if_neg fun h => hs h.2, if_neg (by omega), map_zero]
    ring
  rw [if_pos (show ((n₁ - 1 - a : ℕ) : ℤ) - (n₁ - 1 - d : ℕ) =
    ((n₂ - 1 - c : ℕ) : ℤ) - (n₂ - 1 - b : ℕ) by omega)]
  by_cases hcb : c ≤ b
  swap
  · rw [crossingMinus, if_neg fun h => hcb h.1, map_zero, zero_mul]
    by_cases h0 : Canon.QHolonomicity.irreducibleEntry bracketUnit false ((n₂ : ℤ) - 1)
        ((n₁ : ℤ) - 1) ((n₂ - 1 - c : ℕ) : ℤ) ((n₁ - 1 - d : ℕ) : ℤ)
        (((n₂ - 1 - c : ℕ) : ℤ) - (n₂ - 1 - b : ℕ)) = 0
    · rw [h0, mul_zero]
    · have := Canon.QHolonomicity.range_of_irreducibleEntry_ne_zero bracketUnit h0
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcb
  obtain rfl : d = a + k := by omega
  obtain ⟨r, rfl⟩ : ∃ r, n₂ = c + k + r + 1 := ⟨n₂ - (c + k) - 1, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, n₁ = M + 1 := ⟨n₁ - 1, by omega⟩
  rw [crossingMinus, if_pos ⟨by omega, hs⟩, Nat.add_sub_cancel_left, coeffMinus,
    show ((c + k + r + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - ((c + k : ℕ) : ℤ) = ((r + k : ℕ) : ℤ) by
      push_cast; ring]
  simp only [map_mul, toA_T, toA_qBinomial, braceProduct_eq_braceFactorial_apply, toA_braceFactorial,
    Nat.add_sub_cancel]
  rw [show ((c + k + r + 1 : ℕ) : ℤ) - 1 = ((c + k + r : ℕ) : ℤ) by push_cast; ring,
    show ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) by push_cast; ring,
    show ((c + k + r - c : ℕ) : ℤ) - (c + k + r - (c + k) : ℕ) = (k : ℤ) by omega,
    Canon.QHolonomicity.irreducibleEntry_natCast bracketUnit (by omega) (by omega) (by omega),
    show c + k + r - c - k = r by omega,
    show c + k + r - (c + k + r - c) + k = c + k by omega,
    show c + k + r - (c + k + r - c) = c by omega,
    show c + k + r - c = r + k by omega]
  have hexp : bracketUnit ^ (-(((M : ℤ) - 2 * (a : ℤ) - 2 * (k : ℤ)) *
        (((c + k + r : ℕ) : ℤ) - 2 * ((c + k : ℕ) : ℤ) + 2 * (k : ℤ)) +
          (k : ℤ) * ((k : ℤ) - 1))) *
      (bracketUnit ^ (2 * (a : ℤ) * ((a : ℤ) - (M : ℤ))) *
        bracketUnit ^ (2 * ((c + k : ℕ) : ℤ) * (((c + k : ℕ) : ℤ) - ((c + k + r : ℕ) : ℤ)))) =
      bracketUnit ^ (2 * (c : ℤ) * ((c : ℤ) - ((c + k + r : ℕ) : ℤ))) *
        bracketUnit ^ (2 * ((a + k : ℕ) : ℤ) * (((a + k : ℕ) : ℤ) - (M : ℤ))) *
        bracketUnit ^ entryExponent false ((c + k + r : ℕ) : ℤ) (M : ℤ) ((r + k : ℕ) : ℤ)
          ((M - (a + k) : ℕ) : ℤ) (k : ℤ) := by
    simp only [← zpow_add]
    congr 1
    rw [entryExponent, if_neg Bool.false_ne_true,
      show ((M - (a + k) : ℕ) : ℤ) = (M : ℤ) - ((a + k : ℕ) : ℤ) by omega]
    push_cast
    ring
  have hneg : raisingScalar bracketUnit false ^ k =
      (-1) ^ k * raisingScalar bracketUnit true ^ k := by
    rw [← mul_pow]
    simp [raisingScalar]
  have hexp' := congrArg Units.val hexp
  simp only [Units.val_mul] at hexp'
  simp only [colourGauge, hneg, show ((c + k + r + 1 : ℕ) : ℤ) - 1 = ((c + k + r : ℕ) : ℤ) by
    push_cast; ring, show ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) by push_cast; ring]
  have := qFactorial_bracketUnit_ne_zero k
  have := qFactorial_bracketUnit_ne_zero a
  have := qFactorial_bracketUnit_ne_zero r
  have := qFactorial_bracketUnit_ne_zero c
  field_simp
  linear_combination
    (raisingScalar bracketUnit true ^ k *
      Canon.qFactorial (quantumUnit bracketUnit) (a + k) *
      Canon.qFactorial (quantumUnit bracketUnit) (r + k) *
      Canon.qFactorial (quantumUnit bracketUnit) (c + k)) * hexp'

/-- The colours at the end of a word, moved by the permutation of the word, are those at the
start. -/
theorem colourAfter_comp_toPerm {α : Type*} {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (κ : Fin m → α) :
    colourAfter w κ ∘ Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = κ := by
  induction w with
  | nil => funext p; simp [colourAfter]
  | cons g w ih =>
    funext p
    rw [colourAfter, Function.comp_apply, Canon.BraidWord.toPerm_ofWord_cons_apply]
    exact (congrArg (colourAfter w κ) (Equiv.swap_apply_self _ _ _)).trans (congrFun ih p)

variable {m : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (n : C → ℕ)

/-- The labels of a labelling by basis vectors of the coloured modules, counted from the other
end. -/
abbrev revLabels (s : Fin m → Σ j, Fin (n j)) : Fin m → ℕ := fun p => ((s p).2.rev : ℕ)

/-- The crossing weight keeps the colours and is a transition entry on each pair of colours. -/
theorem colourWeight_eq_transitionEntry (pos : Bool) (u l u' l' : Σ j, Fin (n j)) :
    Canon.BraidWord.colourWeight bracketUnit n pos u l u' l' =
      if u'.1 = u.1 ∧ l'.1 = l.1 then
        transitionEntry bracketUnit pos ((n u.1 : ℤ) - 1) ((n l.1 : ℤ) - 1) (u.2 : ℕ) (l.2 : ℕ)
          (u'.2 : ℕ) (l'.2 : ℕ)
      else 0 := by
  obtain ⟨j, a⟩ := u
  obtain ⟨i, b⟩ := l
  obtain ⟨j', a'⟩ := u'
  obtain ⟨i', b'⟩ := l'
  rw [Canon.BraidWord.colourWeight, Canon.QHolonomicity.WeightModule.braiding_sum]
  by_cases h : j' = j ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := h
    rw [dif_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, Canon.QHolonomicity.WeightModule.braiding_irreducible
      Canon.QHolonomicity.bracketUnit_zpow_inj]
  · rw [dif_neg h, if_neg h]

/-- The matrix of one coloured letter, conjugate by the gauge of all positions. -/
theorem colourGauge_mul_letterMatrix (g : Fin (m - 1) × Bool)
    (s t : Fin m → Σ j, Fin (n j)) :
    (∏ p, colourGauge (n (s p).1) (revLabels n s p)) *
        Canon.MelvinMorton.letterMatrix (Canon.BraidWord.colourWeight bracketUnit n) g s t =
      if (fun p => (s p).1) = (fun p => (t p).1) ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1)
      then toA (letterEntry g (n ∘ fun p => (t p).1) (revLabels n t) (revLabels n s)) *
        ∏ p, colourGauge (n (t p).1) (revLabels n t p)
      else 0 := by
  obtain ⟨i, pos⟩ := g
  set l := leftStrand i with hl
  set r := rightStrand i with hr
  have hne : l ≠ r := fun h => by simp [hl, hr, leftStrand, rightStrand, Fin.ext_iff] at h
  have hL : Canon.BraidGroup.left i = l := rfl
  have hR : Canon.BraidGroup.right i = r := rfl
  by_cases hcol : (fun p => (s p).1) = (fun p => (t p).1) ∘ Equiv.swap l r
  swap
  · rw [if_neg hcol, Canon.MelvinMorton.letterMatrix, Matrix.of_apply]
    by_cases h : ∀ p, p ≠ Canon.BraidGroup.left i → p ≠ Canon.BraidGroup.right i → t p = s p
    swap
    · rw [if_neg h, mul_zero]
    have hno : ¬ ((t l).1 = (s r).1 ∧ (t r).1 = (s l).1) := fun h' => hcol <| funext fun p => by
      rcases eq_or_ne p l with rfl | hp
      · rw [Function.comp_apply, Equiv.swap_apply_left, h'.2]
      rcases eq_or_ne p r with rfl | hq
      · rw [Function.comp_apply, Equiv.swap_apply_right, h'.1]
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hp hq, h p hp hq]
    rw [if_pos h]
    cases pos <;>
      simp only [colourWeight_eq_transitionEntry, hL, hR, Bool.false_eq_true, if_false, if_true,
        mul_ite, mul_zero] <;>
      exact if_neg fun h' => hno ⟨by tauto, by tauto⟩
  rw [if_pos hcol]
  have h₁ : (s l).1 = (t r).1 := by simpa using congrFun hcol l
  have h₂ : (s r).1 = (t l).1 := by simpa using congrFun hcol r
  have hkeep : ∀ p, p ≠ l → p ≠ r → (t p = s p ↔ revLabels n s p = revLabels n t p) := by
    intro p hp hq
    have hc : (t p).1 = (s p).1 := by
      simpa [Equiv.swap_apply_of_ne_of_ne hp hq] using (congrFun hcol p).symm
    refine ⟨fun h => congrArg (fun u : Σ j, Fin (n j) => (u.2.rev : ℕ)) h.symm, fun h => ?_⟩
    refine Sigma.ext hc ((Fin.heq_ext_iff (congrArg n hc)).2 ?_)
    simp only [revLabels, Fin.val_rev] at h
    have := congrArg n hc
    omega
  by_cases hall : ∀ p, p ≠ l → p ≠ r → revLabels n s p = revLabels n t p
  swap
  · rw [letterEntry, if_neg hall, map_zero, zero_mul, Canon.MelvinMorton.letterMatrix,
      Matrix.of_apply, if_neg, mul_zero]
    exact fun h => hall fun p hp hq => (hkeep p hp hq).1 (h p hp hq)
  have hts : ∀ p, p ≠ l → p ≠ r → t p = s p := fun p hp hq => (hkeep p hp hq).2 (hall p hp hq)
  have hsplit : ∀ f : Fin m → RatFunc ℚ,
      ∏ p, f p = f l * (f r * ∏ p ∈ (Finset.univ.erase l).erase r, f p) := fun f => by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  have hrest : ∏ p ∈ (Finset.univ.erase l).erase r, colourGauge (n (s p).1) (revLabels n s p) =
      ∏ p ∈ (Finset.univ.erase l).erase r, colourGauge (n (t p).1) (revLabels n t p) :=
    Finset.prod_congr rfl fun p hp => by
      simp only [Finset.mem_erase] at hp
      rw [revLabels, revLabels, hts p hp.2.1 hp.1]
  rw [letterEntry, if_pos hall, Canon.MelvinMorton.letterMatrix, Matrix.of_apply, hL, hR,
    if_pos hts, hsplit fun p => colourGauge (n (s p).1) (revLabels n s p),
    hsplit fun p => colourGauge (n (t p).1) (revLabels n t p), hrest]
  set P := ∏ p ∈ (Finset.univ.erase l).erase r, colourGauge (n (t p).1) (revLabels n t p)
  set a := revLabels n t l with ha'
  set b := revLabels n t r with hb'
  set c := revLabels n s l with hc'
  set d := revLabels n s r with hd'
  have hback : ∀ u : Σ j, Fin (n j), ((u.2 : ℕ) : ℤ) =
      ((n u.1 - 1 - (u.2.rev : ℕ) : ℕ) : ℤ) := fun u => by
    rw [Fin.val_rev]; omega
  have lta : a < n (t l).1 := (t l).2.rev.isLt
  have ltb : b < n (t r).1 := (t r).2.rev.isLt
  have ltc : c < n (t r).1 := h₁ ▸ (s l).2.rev.isLt
  have ltd : d < n (t l).1 := h₂ ▸ (s r).2.rev.isLt
  cases pos <;>
    simp only [colourWeight_eq_transitionEntry, Bool.false_eq_true, if_false, if_true, hback,
      h₁, h₂, and_self, Function.comp_apply, ← ha', ← hb', ← hc', ← hd', ← hl, ← hr]
  · linear_combination -P * toA_crossingMinus lta ltb ltc ltd
  · linear_combination -P * toA_crossingPlus lta ltb ltc ltd

/-- The matrix of a coloured word, conjugate by the gauge of all positions, is the operator of
the word. -/
theorem wordMatrix_colourWeight_mul_colourGauge (w : List (Fin (m - 1) × Bool))
    (s t : Fin m → Σ j, Fin (n j)) :
    (∏ p, colourGauge (n (s p).1) (revLabels n s p)) *
        Canon.MelvinMorton.wordMatrix w (Canon.BraidWord.colourWeight bracketUnit n) s t =
      if (fun p => (s p).1) = colourAfter w (fun p => (t p).1) then
        toA (tau w (n ∘ fun p => (t p).1) (revLabels n t) (revLabels n s)) *
          ∏ p, colourGauge (n (t p).1) (revLabels n t p)
      else 0 := by
  induction w generalizing s with
  | nil =>
    rw [Canon.MelvinMorton.wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply]
    simp only [tau]
    by_cases h : s = t
    · subst h
      rw [if_pos rfl]
      exact Eq.trans (by simp) (if_pos rfl).symm
    rw [if_neg h, mul_zero]
    by_cases h₁ : (fun p => (s p).1) = fun p => (t p).1
    · refine Eq.trans ?_ (if_pos h₁).symm
      rw [if_neg, map_zero, zero_mul]
      intro h₂
      refine h (funext fun p => Sigma.ext (congrFun h₁ p)
        ((Fin.heq_ext_iff (congrArg n (congrFun h₁ p))).2 ?_))
      have h' := congrFun h₂ p
      simp only [revLabels, Fin.val_rev] at h'
      have := congrArg n (congrFun h₁ p)
      omega
    · exact (if_neg h₁).symm
  | cons g w ih =>
    rw [Canon.MelvinMorton.wordMatrix, List.map_cons, List.prod_cons, Matrix.mul_apply,
      Finset.mul_sum]
    simp only [show (w.map (Canon.MelvinMorton.letterMatrix
        (Canon.BraidWord.colourWeight bracketUnit n))).prod =
      Canon.MelvinMorton.wordMatrix w (Canon.BraidWord.colourWeight bracketUnit n) from rfl,
      ← mul_assoc, colourGauge_mul_letterMatrix, ite_mul, zero_mul]
    simp only [mul_assoc, ih, mul_ite, mul_zero]
    set κ := colourAfter w (fun p => (t p).1) with hκ
    set S := Equiv.swap (leftStrand g.1) (rightStrand g.1)
    simp only [← ite_and]
    by_cases hs : (fun p => (s p).1) = κ ∘ S
    swap
    · exact (Finset.sum_eq_zero fun q _ => if_neg fun h => hs (h.1.trans (congrArg (· ∘ ⇑S) h.2))).trans
        (if_neg hs).symm
    refine Eq.trans ?_ (if_pos hs).symm
    rw [tau, map_sum, Finset.sum_mul, colourAfter_comp, ← hκ]
    refine (Finset.sum_congr rfl fun q _ => if_congr (Q := (fun p => (q p).1) = κ)
      ⟨And.right, fun h => ⟨hs.trans (congrArg (· ∘ ⇑S) h.symm), h⟩⟩ rfl rfl).trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun q _ => revLabels n q) (fun q hq => ?_) ?_ ?_ ?_
    · rw [Finset.mem_filter] at hq
      refine Fintype.mem_piFinset.2 fun p => Finset.mem_range.2 ?_
      rw [Function.comp_apply, ← congrFun hq.2 p]
      exact (q p).2.rev.isLt
    · intro q hq q' hq' h
      rw [Finset.mem_filter] at hq hq'
      have e := hq.2.trans hq'.2.symm
      funext p
      refine Sigma.ext (congrFun e p) ((Fin.heq_ext_iff (congrArg n (congrFun e p))).2 ?_)
      have h' := congrFun h p
      simp only [revLabels, Fin.val_rev] at h'
      have := congrArg n (congrFun e p)
      omega
    · intro x hx
      have hx' : ∀ p, x p < n (κ p) := fun p => Finset.mem_range.1 (Fintype.mem_piFinset.1 hx p)
      refine ⟨fun p => ⟨κ p, (⟨x p, hx' p⟩ : Fin (n (κ p))).rev⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, funext fun p => ?_⟩
      simp [revLabels]
    · intro q hq
      rw [(Finset.mem_filter.1 hq).2, map_mul]
      ring

/-- **The state sum of a closed word in integral colours is the quantum trace**, read at
`A = T⁻¹`. -/
theorem intLaurentToRatFunc_braidValue (w : List (Fin (m - 1) × Bool)) (c : Fin m → C)
    (hc : colourAfter w c = c) :
    Canon.intLaurentToRatFunc (Canon.BraidWord.braidValue Canon.laurentVariable w c n) =
      toA (quantumTraceB w (n ∘ c)) := by
  have hA : ∀ k : ℤ, bracketUnit ^ k = 1 → k = 0 := Canon.QHolonomicity.bracketUnit_zpow_inj
  have hperm : c ∘ Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = c := by
    conv_lhs => rw [← hc]
    exact colourAfter_comp_toPerm w c
  rw [Canon.BraidWord.map_braidValue, Canon.QHolonomicity.map_laurentVariable, Canon.BraidWord.braidValue,
    ← Canon.BraidWord.sum_mul_wordMatrix_colourWeight hA w c hperm
      (fun x => ∏ q, Canon.BraidWord.pivot bracketUnit (n (c q)) (x q)),
    quantumTraceB_eq_sum_tau w (n ∘ c) (by rw [colourAfter_comp, hc]), map_sum]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ => revLabels n s) (fun s hs => ?_) ?_ ?_ ?_
  · rw [Finset.mem_filter] at hs
    refine Fintype.mem_piFinset.2 fun p => Finset.mem_range.2 ?_
    rw [Function.comp_apply, ← congrFun hs.2 p]
    exact (s p).2.rev.isLt
  · intro q hq q' hq' h
    rw [Finset.mem_filter] at hq hq'
    have e := hq.2.trans hq'.2.symm
    funext p
    refine Sigma.ext (congrFun e p) ((Fin.heq_ext_iff (congrArg n (congrFun e p))).2 ?_)
    have h' := congrFun h p
    simp only [revLabels, Fin.val_rev] at h'
    have := congrArg n (congrFun e p)
    omega
  · intro x hx
    have hx' : ∀ p, x p < n (c p) := fun p => Finset.mem_range.1 (Fintype.mem_piFinset.1 hx p)
    refine ⟨fun p => ⟨c p, (⟨x p, hx' p⟩ : Fin (n (c p))).rev⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, funext fun p => ?_⟩
    simp [revLabels]
  · intro s hs
    obtain rfl := (Finset.mem_filter.1 hs).2
    have h := wordMatrix_colourWeight_mul_colourGauge n w s s
    rw [if_pos hc.symm, mul_comm] at h
    rw [mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun p _ => colourGauge_ne_zero _ _) h,
      map_mul, toA_T, mul_comm]
    congr 1
    simp only [Canon.BraidWord.pivot]
    rw [Canon.MelvinMorton.prod_val_zpow, neg_neg]
    congr 1
    rw [show (bracketUnit ^ 2 : (RatFunc ℚ)ˣ) = bracketUnit ^ (2 : ℤ) from (zpow_ofNat _ _).symm,
      ← zpow_mul, Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Function.comp_apply, revLabels, Fin.val_rev]
    have := (s q).2.isLt
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

end ColoredJones

end
