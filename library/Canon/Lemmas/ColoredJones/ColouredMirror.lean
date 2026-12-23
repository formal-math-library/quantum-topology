import Canon.Lemmas.ColoredJones.BraidingInverse
import Canon.Lemmas.ColoredJones.Mirror

/-!
# The quantum trace of the mirror image of a coloured braid word

Exchanging every generator of a braid word with its inverse replaces the closure of the word by
its mirror image.  For strands of arbitrary colours which come back to their places at the end of
the word, this changes the quantum trace `ColoredJones.quantumTraceB` by the substitution
`T ↦ T⁻¹`, that is `q ↦ q⁻¹` (`ColoredJones.quantumTraceB_mirror`).

As for strands of one colour (`Canon.Lemmas.ColoredJones.Mirror`), the proof replaces the label
`a j` of the strand in position `j`, of colour `n j`, by `n j - 1 - a j`.  The entries of the two
braiding operators are then exchanged, up to a power of `T` that is a quotient of a function of
the labels of the target by the same function of the labels of the source.
-/

open LaurentPolynomial QuantumGroup

namespace ColoredJones

/-- The products `{M}_k` of the two files on the state sum are the same. -/
theorem braceProduct_eq_braceFactorial_of_natCast (M k : ℕ) :
    braceProduct (M : ℤ) k = braceFactorial (M : ℤ) k := rfl

/-- The coefficient `f₋(n₁, n₂; ā, b̄, k)` at the reversed labels `ā = n₁ - 1 - a`,
`b̄ = n₂ - 1 - b` is a power of `T` times the image of `f₊(n₁, n₂; a, b, k)` under `T ↦ T⁻¹`. -/
theorem coeffMinus_rev {n₁ n₂ a b : ℕ} (k : ℕ) (ha : a < n₁) (hb : b < n₂) :
    coeffMinus n₁ n₂ (n₁ - (a + 1)) (n₂ - (b + 1)) k =
      T (2 * ((k : ℤ) * ((n₂ : ℤ) - n₁)) + 4 * ((k : ℤ) * ((a : ℤ) - b - k))) *
        invert (coeffPlus n₁ n₂ a b k) := by
  have hA : ((n₁ - (a + 1) : ℕ) : ℤ) = (n₁ : ℤ) - 1 - a := by omega
  have hB : ((n₂ - (b + 1) : ℕ) : ℤ) = (n₂ : ℤ) - 1 - b := by omega
  unfold coeffMinus coeffPlus
  have e1 : (n₂ : ℤ) - 1 + (k : ℤ) - ((n₂ - (b + 1) : ℕ) : ℤ) = ((b + k : ℕ) : ℤ) := by
    rw [hB]
    push_cast
    ring
  have e2 : (n₁ : ℤ) - 1 + (k : ℤ) - (a : ℤ) = ((n₁ - (a + 1) + k : ℕ) : ℤ) := by
    push_cast
    rw [hA]
    ring
  rw [e1, e2, braceProduct_eq_braceFactorial_of_natCast, braceProduct_eq_braceFactorial_of_natCast,
    map_mul, map_mul, map_mul, map_pow, map_neg, map_one, invert_T, invert_qBinomial,
    invert_braceFactorial_natCast, braceFactorial_natCast, braceFactorial_natCast, neg_neg]
  have hT : (T ((((n₁ : ℤ) - 1 - 2 * ((n₁ - (a + 1) : ℕ) : ℤ) - 2 * (k : ℤ)) *
        ((n₂ : ℤ) - 1 - 2 * ((n₂ - (b + 1) : ℕ) : ℤ) + 2 * (k : ℤ))) + (k : ℤ) * ((k : ℤ) - 1)) :
        LaurentPolynomial ℤ) =
      T (2 * ((k : ℤ) * ((n₂ : ℤ) - n₁)) + 4 * ((k : ℤ) * ((a : ℤ) - b - k))) *
        T (((n₁ : ℤ) - 1 - 2 * (a : ℤ)) * ((n₂ : ℤ) - 1 - 2 * (b : ℤ)) +
          (k : ℤ) * ((k : ℤ) - 1)) := by
    rw [← T_add, hA, hB]
    congr 1
    ring
  have hsign : ((-1 : LaurentPolynomial ℤ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    simp
  rw [hT]
  linear_combination
    (-(T (2 * ((k : ℤ) * ((n₂ : ℤ) - n₁)) + 4 * ((k : ℤ) * ((a : ℤ) - b - k))) *
      T (((n₁ : ℤ) - 1 - 2 * (a : ℤ)) * ((n₂ : ℤ) - 1 - 2 * (b : ℤ)) + (k : ℤ) * ((k : ℤ) - 1)) *
      qBinomial v (n₁ - (a + 1) + k) k * (T 2 - T (-2)) ^ k * qFactorial v k *
      qBinomial v (b + k) k)) * hsign

/-- The coefficient `f₊(n₁, n₂; ā, b̄, k)` at the reversed labels `ā = n₁ - 1 - a`,
`b̄ = n₂ - 1 - b` is a power of `T` times the image of `f₋(n₁, n₂; a, b, k)` under `T ↦ T⁻¹`. -/
theorem coeffPlus_rev {n₁ n₂ a b : ℕ} (k : ℕ) (ha : a < n₁) (hb : b < n₂) :
    coeffPlus n₁ n₂ (n₁ - (a + 1)) (n₂ - (b + 1)) k =
      T (2 * ((k : ℤ) * ((n₁ : ℤ) - n₂)) + 4 * ((k : ℤ) * ((b : ℤ) - a - k))) *
        invert (coeffMinus n₁ n₂ a b k) := by
  have hA : ((n₁ - (a + 1) : ℕ) : ℤ) = (n₁ : ℤ) - 1 - a := by omega
  have hB : ((n₂ - (b + 1) : ℕ) : ℤ) = (n₂ : ℤ) - 1 - b := by omega
  unfold coeffMinus coeffPlus
  have e1 : (n₁ : ℤ) - 1 + (k : ℤ) - ((n₁ - (a + 1) : ℕ) : ℤ) = ((a + k : ℕ) : ℤ) := by
    rw [hA]
    push_cast
    ring
  have e2 : (n₂ : ℤ) - 1 + (k : ℤ) - (b : ℤ) = ((n₂ - (b + 1) + k : ℕ) : ℤ) := by
    push_cast
    rw [hB]
    ring
  rw [e1, e2, braceProduct_eq_braceFactorial_of_natCast, braceProduct_eq_braceFactorial_of_natCast,
    map_mul, map_mul, invert_T, invert_qBinomial,
    invert_braceFactorial_natCast, braceFactorial_natCast, braceFactorial_natCast]
  have hT : (T (-((((n₁ : ℤ) - 1 - 2 * ((n₁ - (a + 1) : ℕ) : ℤ)) *
        ((n₂ : ℤ) - 1 - 2 * ((n₂ - (b + 1) : ℕ) : ℤ))) + (k : ℤ) * ((k : ℤ) - 1))) :
        LaurentPolynomial ℤ) =
      T (2 * ((k : ℤ) * ((n₁ : ℤ) - n₂)) + 4 * ((k : ℤ) * ((b : ℤ) - a - k))) *
        T (-((((n₁ : ℤ) - 1 - 2 * (a : ℤ) - 2 * (k : ℤ)) *
          ((n₂ : ℤ) - 1 - 2 * (b : ℤ) + 2 * (k : ℤ))) +
          (k : ℤ) * ((k : ℤ) - 1))) := by
    rw [← T_add, hA, hB]
    congr 1
    ring
  rw [hT]
  ring

/-- The entry of `B₋(n₁, n₂)` at the reversed labels is a power of `T` times the image under
`T ↦ T⁻¹` of the entry of `B₊(n₁, n₂)`. -/
theorem crossingMinus_rev {n₁ n₂ a b c d : ℕ} (ha : a < n₁) (hb : b < n₂) (hc : c < n₂)
    (hd : d < n₁) :
    crossingMinus n₁ n₂ (n₁ - (a + 1)) (n₂ - (b + 1)) (n₂ - (c + 1)) (n₁ - (d + 1)) =
      T (2 * (((n₂ : ℤ) * c - (c : ℤ) ^ 2) + ((n₁ : ℤ) * d - (d : ℤ) ^ 2) -
          ((n₁ : ℤ) * a - (a : ℤ) ^ 2) - ((n₂ : ℤ) * b - (b : ℤ) ^ 2))) *
        invert (crossingPlus n₁ n₂ a b c d) := by
  unfold crossingMinus crossingPlus
  by_cases h : b ≤ c ∧ c + d = a + b
  · have h' : n₂ - (c + 1) ≤ n₂ - (b + 1) ∧
        n₂ - (c + 1) + (n₁ - (d + 1)) = n₁ - (a + 1) + (n₂ - (b + 1)) := by
      omega
    have e1 : n₂ - (b + 1) - (n₂ - (c + 1)) = c - b := by omega
    have hk : ((c - b : ℕ) : ℤ) = (c : ℤ) - b := by omega
    have hd' : (d : ℤ) = a + b - c := by omega
    rw [if_pos h, if_pos h', e1, coeffMinus_rev _ ha hb, hk, hd']
    congr 2
    ring
  · have h' : ¬ (n₂ - (c + 1) ≤ n₂ - (b + 1) ∧
        n₂ - (c + 1) + (n₁ - (d + 1)) = n₁ - (a + 1) + (n₂ - (b + 1))) := by
      omega
    rw [if_neg h, if_neg h', map_zero, mul_zero]

/-- The entry of `B₊(n₁, n₂)` at the reversed labels is a power of `T` times the image under
`T ↦ T⁻¹` of the entry of `B₋(n₁, n₂)`. -/
theorem crossingPlus_rev {n₁ n₂ a b c d : ℕ} (ha : a < n₁) (hb : b < n₂) (hc : c < n₂)
    (hd : d < n₁) :
    crossingPlus n₁ n₂ (n₁ - (a + 1)) (n₂ - (b + 1)) (n₂ - (c + 1)) (n₁ - (d + 1)) =
      T (2 * (((n₂ : ℤ) * c - (c : ℤ) ^ 2) + ((n₁ : ℤ) * d - (d : ℤ) ^ 2) -
          ((n₁ : ℤ) * a - (a : ℤ) ^ 2) - ((n₂ : ℤ) * b - (b : ℤ) ^ 2))) *
        invert (crossingMinus n₁ n₂ a b c d) := by
  unfold crossingMinus crossingPlus
  by_cases h : c ≤ b ∧ c + d = a + b
  · have h' : n₂ - (b + 1) ≤ n₂ - (c + 1) ∧
        n₂ - (c + 1) + (n₁ - (d + 1)) = n₁ - (a + 1) + (n₂ - (b + 1)) := by
      omega
    have e1 : n₂ - (c + 1) - (n₂ - (b + 1)) = b - c := by omega
    have hk : ((b - c : ℕ) : ℤ) = (b : ℤ) - c := by omega
    have hd' : (d : ℤ) = a + b - c := by omega
    rw [if_pos h, if_pos h', e1, coeffPlus_rev _ ha hb, hk, hd']
    congr 2
    ring
  · have h' : ¬ (n₂ - (b + 1) ≤ n₂ - (c + 1) ∧
        n₂ - (c + 1) + (n₁ - (d + 1)) = n₁ - (a + 1) + (n₂ - (b + 1))) := by
      omega
    rw [if_neg h, if_neg h', map_zero, mul_zero]

section Word

variable {m : ℕ}

/-- The labels with `a j` replaced by `n j - 1 - a j`, for the colours `n`. -/
def reversedLabels (n a : Fin m → ℕ) : Fin m → ℕ := fun j => n j - (a j + 1)

/-- The exponent `∑ j, (n j * a j - a j ^ 2)` of the labels `a` of strands of colours `n`. -/
def labelWeight (n a : Fin m → ℕ) : ℤ := ∑ j, ((n j : ℤ) * a j - (a j : ℤ) ^ 2)

/-- Reversed labels of a state are a state. -/
theorem reversedLabels_mem_states {n a : Fin m → ℕ} (ha : a ∈ states n) :
    reversedLabels n a ∈ states n := by
  rw [mem_states_iff] at ha ⊢
  intro j
  have := ha j
  unfold reversedLabels
  omega

/-- Reversing the labels of a state twice gives the state back. -/
theorem reversedLabels_reversedLabels {n a : Fin m → ℕ} (ha : a ∈ states n) :
    reversedLabels n (reversedLabels n a) = a := by
  rw [mem_states_iff] at ha
  funext j
  have := ha j
  unfold reversedLabels
  omega

/-- A sum over the states of the colours `n` may be taken over the reversed labels. -/
theorem sum_states_reversedLabels (n : Fin m → ℕ) (f : (Fin m → ℕ) → LaurentPolynomial ℤ) :
    ∑ c ∈ states n, f (reversedLabels n c) = ∑ c ∈ states n, f c :=
  Finset.sum_nbij' (reversedLabels n) (reversedLabels n)
    (fun _ h => reversedLabels_mem_states h) (fun _ h => reversedLabels_mem_states h)
    (fun _ h => reversedLabels_reversedLabels h) (fun _ h => reversedLabels_reversedLabels h)
    fun _ _ => rfl

/-- The entry of the inverse of a letter at the reversed labels is a power of `T` times the image
under `T ↦ T⁻¹` of the entry of the letter. -/
theorem letterEntry_rev (g : Fin (m - 1) × Bool) {n a b : Fin m → ℕ} (ha : a ∈ states n)
    (hb : b ∈ states (n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1))) :
    letterEntry (g.1, !g.2) n (reversedLabels n a)
        (reversedLabels (n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1)) b) =
      T (2 * (labelWeight (n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1)) b -
          labelWeight n a)) * invert (letterEntry g n a b) := by
  obtain ⟨i, s⟩ := g
  dsimp only at hb ⊢
  set l := leftStrand i with hl
  set r := rightStrand i with hr
  have hlr : l ≠ r := leftStrand_ne_rightStrand i
  rw [mem_states_iff] at ha hb
  have hbl : b l < n r := by simpa using hb l
  have hbr : b r < n l := by simpa using hb r
  have hoff : ∀ j, j ≠ l → j ≠ r → (n ∘ Equiv.swap l r) j = n j := fun j h1 h2 => by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  unfold letterEntry
  dsimp only
  by_cases h : ∀ j : Fin m, j ≠ l → j ≠ r → b j = a j
  · have h' : ∀ j : Fin m, j ≠ l → j ≠ r →
        reversedLabels (n ∘ Equiv.swap l r) b j = reversedLabels n a j := fun j h1 h2 => by
      unfold reversedLabels
      rw [hoff j h1 h2, h j h1 h2]
    have hw : labelWeight (n ∘ Equiv.swap l r) b - labelWeight n a =
        ((n r : ℤ) * b l - (b l : ℤ) ^ 2) + ((n l : ℤ) * b r - (b r : ℤ) ^ 2) -
          ((n l : ℤ) * a l - (a l : ℤ) ^ 2) - ((n r : ℤ) * a r - (a r : ℤ) ^ 2) := by
      unfold labelWeight
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add l r hlr fun j hj => by
        rw [hoff j hj.1 hj.2, h j hj.1 hj.2, sub_self]]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    have el : reversedLabels (n ∘ Equiv.swap l r) b l = n r - (b l + 1) := by
      simp [reversedLabels]
    have er : reversedLabels (n ∘ Equiv.swap l r) b r = n l - (b r + 1) := by
      simp [reversedLabels]
    rw [if_pos h, if_pos h', hw, el, er]
    cases s
    · exact crossingPlus_rev (ha l) (ha r) hbl hbr
    · exact crossingMinus_rev (ha l) (ha r) hbl hbr
  · have h' : ¬ ∀ j : Fin m, j ≠ l → j ≠ r →
        reversedLabels (n ∘ Equiv.swap l r) b j = reversedLabels n a j := by
      intro hh
      refine h fun j h1 h2 => ?_
      have h3 := hh j h1 h2
      have h4 := ha j
      have h5 := hb j
      unfold reversedLabels at h3
      rw [hoff j h1 h2] at h3 h5
      omega
    rw [if_neg h, if_neg h', map_zero, mul_zero]

/-- The colours at the end of the mirror image of a word are those at the end of the word. -/
theorem colourAfter_mirror {α : Type*} (w : List (Fin (m - 1) × Bool)) (n : Fin m → α) :
    colourAfter (w.map fun x => (x.1, !x.2)) n = colourAfter w n := by
  induction w with
  | nil => rfl
  | cons g w ih => exact congrArg (· ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1)) ih

/-- **The operator of the mirror image of a coloured braid word.**  Its entry at the reversed
labels is a power of `T`, a quotient of a function of the target by the same function of the
source, times the image under `T ↦ T⁻¹` of the entry of the word. -/
theorem tau_mirror (w : List (Fin (m - 1) × Bool)) {n a b : Fin m → ℕ} (ha : a ∈ states n)
    (hb : b ∈ states (colourAfter w n)) :
    tau (w.map fun x => (x.1, !x.2)) n (reversedLabels n a)
        (reversedLabels (colourAfter w n) b) =
      T (2 * (labelWeight (colourAfter w n) b - labelWeight n a)) * invert (tau w n a b) := by
  induction w generalizing b with
  | nil =>
    change b ∈ states n at hb
    change (if reversedLabels n a = reversedLabels n b then (1 : LaurentPolynomial ℤ) else 0) =
      T (2 * (labelWeight n b - labelWeight n a)) * invert (if a = b then 1 else 0)
    by_cases h : a = b
    · rw [h, if_pos rfl, if_pos rfl, sub_self, mul_zero, T_zero, map_one, mul_one]
    · have h' : reversedLabels n a ≠ reversedLabels n b := fun hh => h (by
        rw [← reversedLabels_reversedLabels ha, hh, reversedLabels_reversedLabels hb])
      rw [if_neg h, if_neg h', map_zero, mul_zero]
  | cons g w ih =>
    rw [List.map_cons, tau, tau, colourAfter_mirror, map_sum, Finset.mul_sum,
      ← sum_states_reversedLabels]
    refine Finset.sum_congr rfl fun c hc => ?_
    have h1 := letterEntry_rev g hc hb
    have hT : (T (2 * (labelWeight (colourAfter w n) c - labelWeight n a)) :
          LaurentPolynomial ℤ) *
        T (2 * (labelWeight (colourAfter (g :: w) n) b - labelWeight (colourAfter w n) c)) =
        T (2 * (labelWeight (colourAfter (g :: w) n) b - labelWeight n a)) := by
      rw [← T_add]
      congr 1
      ring
    change tau (w.map fun x => (x.1, !x.2)) n (reversedLabels n a)
        (reversedLabels (colourAfter w n) c) *
      letterEntry (g.1, !g.2) (colourAfter w n) (reversedLabels (colourAfter w n) c)
        (reversedLabels (colourAfter (g :: w) n) b) = _
    rw [ih hc, map_mul, ← hT]
    refine (congrArg (_ * ·) h1).trans ?_
    change _ * (T (2 * (labelWeight (colourAfter (g :: w) n) b -
      labelWeight (colourAfter w n) c)) * _) = _
    ring

/-- **The quantum trace of a mirror image.**  Let the colours `n` of the strands come back to
their places at the end of the word `w`, as for colours that are constant along the components of
the closed braid.  Exchanging every generator of `w` with its inverse, which replaces the closure
by its mirror image, changes the quantum trace by the substitution `T ↦ T⁻¹`. -/
theorem quantumTraceB_mirror (w : List (Fin (m - 1) × Bool)) {n : Fin m → ℕ}
    (h : colourAfter w n = n) :
    quantumTraceB (w.map fun x => (x.1, !x.2)) n = invert (quantumTraceB w n) := by
  rw [quantumTraceB_eq_sum_tau w n h,
    quantumTraceB_eq_sum_tau _ n ((colourAfter_mirror w n).trans h), map_sum,
    ← sum_states_reversedLabels]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 := tau_mirror w ha (b := a) (by rw [h]; exact ha)
  rw [h, sub_self, mul_zero, T_zero, one_mul] at h1
  rw [h1, map_mul, invert_T, neg_neg]
  congr 2
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := mem_states_iff.1 ha j
  unfold reversedLabels
  omega

end Word

end ColoredJones
