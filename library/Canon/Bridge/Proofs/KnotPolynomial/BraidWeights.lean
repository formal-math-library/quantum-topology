/-
The braiding operators of the two parts of the library on the modules of quantum sl(2).
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.BraidStateSum

/-!
# The state sums of a braid word in the two parts of the library

The coloured Jones polynomials of a braid word use the braiding operators of Garoufalidis and Lê
in the variable `T`.  The other part of the library computes brackets of closed braids with the braiding of
weight modules in the bracket variable `A = T⁻¹`, in labels counted from the other end.  The two
operators are conjugate by the diagonal matrix with the entries `A ^ (2 a²) [a]!`, so the state
sums agree.

## Main results

* `ColoredJones.toA_braidMatrix_mul_labelGauge`: the matrices of a word are conjugate.
* `ColoredJones.toA_braidMatrix_diag`: their diagonal entries agree.
* `ColoredJones.sum_closingWeight_wordMatrix`: the weighted trace is the framed polynomial of the
  word, up to the sign `(-1) ^ ((n - 1) m)`.
-/

noncomputable section

open LaurentPolynomial

namespace ColoredJones

open Canon.QHolonomicity (bracketUnit quantumUnit raisingScalar)

/-- The reading of a polynomial in `T` as a rational function of the bracket variable
`A = T⁻¹`. -/
def toA : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  Canon.intLaurentToRatFunc.comp
    ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])

/-- The reading in `A` is the inversion followed by the inclusion in the rational functions. -/
theorem toA_apply (p : ℤ[T;T⁻¹]) : toA p = Canon.intLaurentToRatFunc (invert p) :=
  rfl

/-- A power of `T` becomes the opposite power of `A`. -/
theorem toA_T (z : ℤ) : toA (T z) = ((bracketUnit ^ (-z) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  rw [toA_apply, invert_T, Canon.QHolonomicity.intLaurentToRatFunc_T]

/-- The image of the unit `v` under the reading in `A` is `A⁻²`. -/
theorem units_map_toA_v :
    Units.map (toA : ℤ[T;T⁻¹] →* RatFunc ℚ) v = (quantumUnit bracketUnit)⁻¹ := by
  refine Units.ext ((toA_T 2).trans ?_)
  rw [zpow_neg, zpow_ofNat]

/-- The quantum factorials read in `A`. -/
theorem toA_qFactorial (k : ℕ) :
    toA (QuantumGroup.qFactorial v k) = Canon.qFactorial (quantumUnit bracketUnit) k := by
  rw [QuantumGroup.map_qFactorial, units_map_toA_v, QuantumGroup.qFactorial_inv,
    QuantumGroup.otherQFactorial_eq]

/-- No quantum factorial of `A²` vanishes. -/
theorem qFactorial_bracketUnit_ne_zero (k : ℕ) :
    Canon.qFactorial (quantumUnit bracketUnit) k ≠ 0 :=
  Canon.QHolonomicity.qFactorial_quantumUnit_ne_zero Canon.QHolonomicity.bracketUnit_zpow_inj k

/-- The Gaussian binomial coefficients read in `A` are quotients of factorials. -/
theorem toA_qBinomial (j k : ℕ) :
    toA (QuantumGroup.qBinomial v (j + k) k) =
      Canon.qFactorial (quantumUnit bracketUnit) (j + k) *
        ((Canon.qFactorial (quantumUnit bracketUnit) k)⁻¹ *
          (Canon.qFactorial (quantumUnit bracketUnit) j)⁻¹) := by
  have h := congrArg toA (QuantumGroup.qBinomial_mul_qFactorial v (Nat.le_add_left k j))
  rw [Nat.add_sub_cancel] at h
  simp only [map_mul, toA_qFactorial] at h
  have hk := qFactorial_bracketUnit_ne_zero k
  have hj := qFactorial_bracketUnit_ne_zero j
  rw [← h]
  field_simp

/-- The product `{j + k}_k` read in `A`. -/
theorem toA_braceFactorial (j k : ℕ) :
    toA (braceFactorial ((j + k : ℕ) : ℤ) k) =
      (-1) ^ k * raisingScalar bracketUnit true ^ k *
        (Canon.qFactorial (quantumUnit bracketUnit) (j + k) *
          (Canon.qFactorial (quantumUnit bracketUnit) j)⁻¹) := by
  have hs : toA (T 2 - T (-2)) = -raisingScalar bracketUnit true := by
    rw [map_sub, toA_T, toA_T, raisingScalar, if_pos rfl, quantumUnit,
      ← zpow_natCast bracketUnit 2, ← zpow_neg, neg_sub]
    simp
  rw [braceFactorial_natCast, map_mul, map_mul, map_pow, hs, toA_qFactorial, toA_qBinomial,
    neg_eq_neg_one_mul, mul_pow]
  have hk := qFactorial_bracketUnit_ne_zero k
  field_simp

/-- The gauge between the labels of the two operators: `A ^ (2 x²) [x]!`. -/
def labelGauge (x : ℕ) : RatFunc ℚ :=
  ((bracketUnit ^ (2 * (x : ℤ) ^ 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
    Canon.qFactorial (quantumUnit bracketUnit) x

/-- The gauge never vanishes. -/
theorem labelGauge_ne_zero (x : ℕ) : labelGauge x ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (qFactorial_bracketUnit_ne_zero x)

/-- The entry of a positive crossing in the two parts of the library, conjugate by the gauge. -/
theorem toA_bPlus {n a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    toA (bPlus n n a b c d) * (labelGauge a * labelGauge b) =
      labelGauge c * labelGauge d *
        Canon.QHolonomicity.transitionEntry bracketUnit true ((n : ℤ) - 1) ((n : ℤ) - 1)
          ((n - 1 - d : ℕ) : ℤ) ((n - 1 - c : ℕ) : ℤ) ((n - 1 - a : ℕ) : ℤ)
          ((n - 1 - b : ℕ) : ℤ) := by
  rw [Canon.QHolonomicity.transitionEntry]
  by_cases hs : c + d = a + b
  swap
  · rw [bPlus, if_neg fun h => hs h.2, if_neg (by omega), map_zero]
    ring
  rw [if_pos (show ((n - 1 - b : ℕ) : ℤ) - (n - 1 - c : ℕ) =
    ((n - 1 - d : ℕ) : ℤ) - (n - 1 - a : ℕ) by omega)]
  by_cases hbc : b ≤ c
  swap
  · rw [bPlus, if_neg fun h => hbc h.1, map_zero, zero_mul]
    by_cases h0 : Canon.QHolonomicity.irreducibleEntry bracketUnit true ((n : ℤ) - 1)
        ((n : ℤ) - 1) ((n - 1 - d : ℕ) : ℤ) ((n - 1 - c : ℕ) : ℤ)
        (((n - 1 - d : ℕ) : ℤ) - (n - 1 - a : ℕ)) = 0
    · rw [h0, mul_zero]
    · have := Canon.QHolonomicity.range_of_irreducibleEntry_ne_zero bracketUnit h0
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbc
  obtain rfl : a = d + k := by omega
  obtain ⟨r, rfl⟩ : ∃ r, n = d + k + r + 1 := ⟨n - (d + k) - 1, by omega⟩
  rw [bPlus, if_pos ⟨by omega, hs⟩, Nat.add_sub_cancel_left, fPlus,
    show ((d + k + r + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - ((d + k : ℕ) : ℤ) = ((r + k : ℕ) : ℤ) by
      push_cast; ring]
  simp only [map_mul, map_pow, map_neg, map_one, toA_T, toA_qBinomial, toA_braceFactorial]
  rw [show ((d + k + r + 1 : ℕ) : ℤ) - 1 = ((d + k + r : ℕ) : ℤ) by push_cast; ring,
    show ((d + k + r + 1 - 1 - d : ℕ) : ℤ) - (d + k + r + 1 - 1 - (d + k) : ℕ) = (k : ℤ) by omega,
    Canon.QHolonomicity.irreducibleEntry_natCast bracketUnit (by omega) (by omega) (by omega),
    show d + k + r + 1 - 1 - d - k = r by omega,
    show d + k + r - (d + k + r + 1 - 1 - d) + k = d + k by omega,
    show d + k + r - (d + k + r + 1 - 1 - d) = d by omega,
    show d + k + r + 1 - 1 - d = r + k by omega]
  have hexp : bracketUnit ^ (- -((((d + k + r : ℕ) : ℤ) - 2 * ((d + k : ℕ) : ℤ)) *
        (((d + k + r : ℕ) : ℤ) - 2 * (b : ℤ)) + (k : ℤ) * ((k : ℤ) - 1))) *
      (bracketUnit ^ (2 * ((d + k : ℕ) : ℤ) ^ 2) * bracketUnit ^ (2 * (b : ℤ) ^ 2)) =
      bracketUnit ^ (2 * ((b + k : ℕ) : ℤ) ^ 2) * bracketUnit ^ (2 * (d : ℤ) ^ 2) *
        bracketUnit ^ Canon.QHolonomicity.entryExponent true ((d + k + r : ℕ) : ℤ)
          ((d + k + r : ℕ) : ℤ) ((r + k : ℕ) : ℤ)
          ((d + k + r + 1 - 1 - (b + k) : ℕ) : ℤ) (k : ℤ) := by
    simp only [← zpow_add]
    congr 1
    rw [Canon.QHolonomicity.entryExponent, if_pos rfl,
      show ((d + k + r + 1 - 1 - (b + k) : ℕ) : ℤ) = ((d + k + r : ℕ) : ℤ) - ((b + k : ℕ) : ℤ) by
        omega]
    push_cast
    ring
  have hsign : (-1 : RatFunc ℚ) ^ (k * 2) = 1 := by rw [mul_comm, pow_mul]; simp
  have hexp' := congrArg Units.val hexp
  simp only [Units.val_mul] at hexp'
  simp only [labelGauge]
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
      ((bracketUnit ^ (2 * ((b + k : ℕ) : ℤ) ^ 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      ((bracketUnit ^ (2 * (d : ℤ) ^ 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      ((bracketUnit ^ Canon.QHolonomicity.entryExponent true ((d + k + r : ℕ) : ℤ)
          ((d + k + r : ℕ) : ℤ) ((r + k : ℕ) : ℤ)
          ((d + k + r + 1 - 1 - (b + k) : ℕ) : ℤ) (k : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) * hsign

/-- The entry of a negative crossing in the two parts of the library, conjugate by the gauge. -/
theorem toA_bMinus {n a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    toA (bMinus n n a b c d) * (labelGauge a * labelGauge b) =
      labelGauge c * labelGauge d *
        Canon.QHolonomicity.transitionEntry bracketUnit false ((n : ℤ) - 1) ((n : ℤ) - 1)
          ((n - 1 - c : ℕ) : ℤ) ((n - 1 - d : ℕ) : ℤ) ((n - 1 - b : ℕ) : ℤ)
          ((n - 1 - a : ℕ) : ℤ) := by
  rw [Canon.QHolonomicity.transitionEntry]
  by_cases hs : c + d = a + b
  swap
  · rw [bMinus, if_neg fun h => hs h.2, if_neg (by omega), map_zero]
    ring
  rw [if_pos (show ((n - 1 - a : ℕ) : ℤ) - (n - 1 - d : ℕ) =
    ((n - 1 - c : ℕ) : ℤ) - (n - 1 - b : ℕ) by omega)]
  by_cases hcb : c ≤ b
  swap
  · rw [bMinus, if_neg fun h => hcb h.1, map_zero, zero_mul]
    by_cases h0 : Canon.QHolonomicity.irreducibleEntry bracketUnit false ((n : ℤ) - 1)
        ((n : ℤ) - 1) ((n - 1 - c : ℕ) : ℤ) ((n - 1 - d : ℕ) : ℤ)
        (((n - 1 - c : ℕ) : ℤ) - (n - 1 - b : ℕ)) = 0
    · rw [h0, mul_zero]
    · have := Canon.QHolonomicity.range_of_irreducibleEntry_ne_zero bracketUnit h0
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcb
  obtain rfl : d = a + k := by omega
  obtain ⟨r, rfl⟩ : ∃ r, n = c + k + r + 1 := ⟨n - (c + k) - 1, by omega⟩
  rw [bMinus, if_pos ⟨by omega, hs⟩, Nat.add_sub_cancel_left, fMinus,
    show ((c + k + r + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - ((c + k : ℕ) : ℤ) = ((r + k : ℕ) : ℤ) by
      push_cast; ring]
  simp only [map_mul, toA_T, toA_qBinomial, toA_braceFactorial]
  rw [show ((c + k + r + 1 : ℕ) : ℤ) - 1 = ((c + k + r : ℕ) : ℤ) by push_cast; ring,
    show ((c + k + r + 1 - 1 - c : ℕ) : ℤ) - (c + k + r + 1 - 1 - (c + k) : ℕ) = (k : ℤ) by omega,
    Canon.QHolonomicity.irreducibleEntry_natCast bracketUnit (by omega) (by omega) (by omega),
    show c + k + r + 1 - 1 - c - k = r by omega,
    show c + k + r - (c + k + r + 1 - 1 - c) + k = c + k by omega,
    show c + k + r - (c + k + r + 1 - 1 - c) = c by omega,
    show c + k + r + 1 - 1 - c = r + k by omega]
  have hexp : bracketUnit ^ (-((((c + k + r : ℕ) : ℤ) - 2 * (a : ℤ) - 2 * (k : ℤ)) *
        (((c + k + r : ℕ) : ℤ) - 2 * ((c + k : ℕ) : ℤ) + 2 * (k : ℤ)) +
          (k : ℤ) * ((k : ℤ) - 1))) *
      (bracketUnit ^ (2 * (a : ℤ) ^ 2) * bracketUnit ^ (2 * ((c + k : ℕ) : ℤ) ^ 2)) =
      bracketUnit ^ (2 * (c : ℤ) ^ 2) * bracketUnit ^ (2 * ((a + k : ℕ) : ℤ) ^ 2) *
        bracketUnit ^ Canon.QHolonomicity.entryExponent false ((c + k + r : ℕ) : ℤ)
          ((c + k + r : ℕ) : ℤ) ((r + k : ℕ) : ℤ)
          ((c + k + r + 1 - 1 - (a + k) : ℕ) : ℤ) (k : ℤ) := by
    simp only [← zpow_add]
    congr 1
    rw [Canon.QHolonomicity.entryExponent, if_neg Bool.false_ne_true,
      show ((c + k + r + 1 - 1 - (a + k) : ℕ) : ℤ) = ((c + k + r : ℕ) : ℤ) - ((a + k : ℕ) : ℤ) by
        omega]
    push_cast
    ring
  have hneg : raisingScalar bracketUnit false ^ k =
      (-1) ^ k * raisingScalar bracketUnit true ^ k := by
    rw [← mul_pow]
    simp [raisingScalar]
  have hexp' := congrArg Units.val hexp
  simp only [Units.val_mul] at hexp'
  simp only [labelGauge, hneg]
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

/-- The matrix of one letter in the two parts of the library, conjugate by the gauge of all positions. -/
theorem toA_letterMatrix {n m : ℕ} (x : Fin (m - 1) × Bool) (r c : Fin m → Fin n) :
    toA (YangBaxter.letterMatrix (rPlus n) (rMinus n) m x r c) * ∏ p, labelGauge (c p) =
      (∏ p, labelGauge (r p)) * Canon.MelvinMorton.letterMatrix
        (Canon.MelvinMorton.irreducibleWeight bracketUnit n) x
        (fun p => (r p).rev) fun p => (c p).rev := by
  obtain ⟨i, pos⟩ := x
  set l := Canon.BraidGroup.left i with hl
  set e := Canon.BraidGroup.right i with he
  have hne : l ≠ e := Canon.BraidWord.left_ne_right i
  have hsplit : ∀ f : Fin m → RatFunc ℚ,
      ∏ p, f p = f l * (f e * ∏ p ∈ (Finset.univ.erase l).erase e, f p) := fun f => by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  by_cases h : ∀ p, p ≠ l → p ≠ e → r p = c p
  swap
  · rw [YangBaxter.letterMatrix, if_neg, map_zero, zero_mul, Canon.MelvinMorton.letterMatrix,
      Matrix.of_apply, if_neg, mul_zero]
    · exact fun h' => h fun p h₁ h₂ => (Fin.rev_injective (h' p h₁ h₂)).symm
    · exact fun h' => h fun p h₁ h₂ => h' p (fun e' => h₁ (Fin.ext e')) fun e' => h₂ (Fin.ext e')
  have hrest : ∏ p ∈ (Finset.univ.erase l).erase e, labelGauge (r p) =
      ∏ p ∈ (Finset.univ.erase l).erase e, labelGauge (c p) :=
    Finset.prod_congr rfl fun p hp => by
      simp only [Finset.mem_erase] at hp
      rw [h p hp.2.1 hp.1]
  rw [YangBaxter.letterMatrix, if_pos, Canon.MelvinMorton.letterMatrix, Matrix.of_apply, if_pos]
  rotate_left
  · exact fun p h₁ h₂ => congrArg Fin.rev (h p h₁ h₂).symm
  · exact fun p h₁ h₂ => h p (fun e' => h₁ (congrArg Fin.val e')) fun e' => h₂ (congrArg Fin.val e')
  rw [hsplit fun p => labelGauge (c p), hsplit fun p => labelGauge (r p), hrest]
  have hrev : ∀ y : Fin n, ((y.rev : Fin n) : ℕ) = n - 1 - y := fun y => by
    rw [Fin.val_rev]; omega
  set P := ∏ p ∈ (Finset.univ.erase l).erase e, labelGauge (c p)
  simp only [Canon.MelvinMorton.irreducibleWeight,
    Canon.QHolonomicity.WeightModule.braiding_irreducible
      Canon.QHolonomicity.bracketUnit_zpow_inj]
  have hfl : ∀ p : i.val < m, (⟨i.val, p⟩ : Fin m) = l := fun _ => rfl
  have hfe : ∀ p : i.val + 1 < m, (⟨i.val + 1, p⟩ : Fin m) = e := fun _ => rfl
  cases pos
  · simp only [cond_false, Bool.false_eq_true, if_false, rMinus, hfl, hfe, ← hl, ← he, hrev]
    linear_combination P * toA_bMinus (c l).isLt (c e).isLt (r l).isLt (r e).isLt
  · simp only [cond_true, if_true, rPlus, hfl, hfe, ← hl, ← he, hrev]
    linear_combination P * toA_bPlus (c l).isLt (c e).isLt (r l).isLt (r e).isLt

/-- The matrix of a word in the two parts of the library, conjugate by the gauge of all positions. -/
theorem toA_braidMatrix_mul_labelGauge {n m : ℕ} (w : List (Fin (m - 1) × Bool))
    (r c : Fin m → Fin n) :
    toA (braidMatrix n m w r c) * ∏ p, labelGauge (c p) =
      (∏ p, labelGauge (r p)) * Canon.MelvinMorton.wordMatrix w
        (Canon.MelvinMorton.irreducibleWeight bracketUnit n)
        (fun p => (r p).rev) fun p => (c p).rev := by
  induction w generalizing r with
  | nil =>
    simp only [braidMatrix, YangBaxter.wordMatrix, Canon.MelvinMorton.wordMatrix, List.map_nil,
      List.prod_nil, Matrix.one_apply]
    by_cases h : r = c
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (funext fun p => Fin.rev_injective (congrFun h' p))]
      simp
  | cons x w ih =>
    simp only [braidMatrix, YangBaxter.wordMatrix, Canon.MelvinMorton.wordMatrix, List.map_cons,
      List.prod_cons, Matrix.mul_apply, map_sum, map_mul] at ih ⊢
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Fin.revPerm) _ _ fun j => ?_
    rw [show (Equiv.piCongrRight fun _ : Fin m => (Fin.revPerm : Equiv.Perm (Fin n))) j =
      fun p => (j p).rev from rfl, mul_assoc, ih, ← mul_assoc, toA_letterMatrix, mul_assoc]

/-- The diagonal entries of the matrices of a word agree. -/
theorem toA_braidMatrix_diag {n m : ℕ} (w : List (Fin (m - 1) × Bool)) (a : Fin m → Fin n) :
    toA (braidMatrix n m w a a) = Canon.MelvinMorton.wordMatrix w
      (Canon.MelvinMorton.irreducibleWeight bracketUnit n)
      (fun p => (a p).rev) fun p => (a p).rev :=
  mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => labelGauge_ne_zero _)
    ((toA_braidMatrix_mul_labelGauge w a a).trans (mul_comm _ _))

/-- The trace weighted on the edges round the axis is the framed polynomial of the word, up to
the sign `(-1) ^ ((n - 1) m)`. -/
theorem sum_closingWeight_wordMatrix {n m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    ∑ t : Fin m → Fin n, (∏ q, Canon.MelvinMorton.closingWeight bracketUnit n (t q)) *
        Canon.MelvinMorton.wordMatrix w (Canon.MelvinMorton.irreducibleWeight bracketUnit n) t t =
      (((-1 : (RatFunc ℚ)ˣ) ^ (((n : ℤ) - 1) * m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        toA (framed n m w) := by
  rw [framed, map_sum, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ => Fin.revPerm) _ _ fun a => ?_).symm
  rw [show (Equiv.piCongrRight fun _ : Fin m => (Fin.revPerm : Equiv.Perm (Fin n))) a =
      fun p => (a p).rev from rfl, map_mul, toA_braidMatrix_diag, toA_T]
  simp only [Canon.MelvinMorton.closingWeight, Canon.MelvinMorton.prod_val_zpow]
  rw [mul_comm _ ((_ : (RatFunc ℚ)ˣ) : RatFunc ℚ), ← mul_assoc, ← Units.val_mul]
  congr 2
  have hwt : ∀ p, -(Canon.QHolonomicity.WeightModule.irreducible bracketUnit n).wt (a p).rev =
      ((n : ℤ) - 1) - 2 * (a p : ℕ) := fun p => by
    simp only [Canon.QHolonomicity.WeightModule.irreducible, Fin.val_rev]
    omega
  simp only [hwt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [show (-bracketUnit ^ 2 : (RatFunc ℚ)ˣ) = (-1) * bracketUnit ^ (2 : ℤ) by
    rw [neg_one_mul, zpow_ofNat], mul_zpow, ← zpow_mul]
  congr 1
  · rw [zpow_sub, zpow_mul (-1 : (RatFunc ℚ)ˣ) 2, show ((-1 : (RatFunc ℚ)ˣ) ^ (2 : ℤ)) = 1 by simp,
      one_zpow, inv_one, mul_one]
    ring_nf
  · ring_nf

end ColoredJones

end
