/-
Tests for the shifted direct sum of a 1-morphism.
-/
import Canon.CategoryTheory.Bicategory.ShiftedSum
import Canon.CategoryTheory.Shift.QuantumSum.Sanity
import Canon.Lemmas.CategoryTheory.Bicategory.ComplexSumBicategory
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Tests for `CategoryTheory.Bicategory.shiftedDirectSum`

For a 1-morphism `x : a ⟶ b` of a bicategory whose hom categories are preadditive, have finite
direct sums and carry a shift:

* `⊕[n] x` is the direct sum attached to the quantum integer `[n]`, formed in the category
  `a ⟶ b` (`shiftedDirectSum_eq_quantumSum`);
* small cases: `⊕[0] x` is a zero 1-morphism (`isZero_shiftedDirectSum_zero`), `⊕[1] x` is `x`
  (`nonempty_shiftedDirectSum_one_iso`) and `⊕[2] x` is `x{1} ⊕ x{-1}`
  (`nonempty_shiftedDirectSum_two_iso`);
* every direct sum of the 1-morphisms `x{n - 1 - 2k}` is isomorphic to `⊕[n] x`
  (`nonempty_iso_shiftedDirectSum_of_isBilimit`), and so is the direct sum of the `x{1 - n + 2k}`,
  read upwards (`nonempty_shiftedDirectSum_iso_rev`);
* shifting commutes with the sum: `(⊕[n] x){t}` is `⊕[n] (x{t})`
  (`nonempty_shift_shiftedDirectSum_iso`).

In the bicategory `ComplexBicategory` with one object, whose 1-morphisms are the complexes of
vector spaces over `ℚ`, with the shift `(x⟦t⟧).X d = x.X (d + t)`:

* for the 1-morphism `line`, the complex `ℚ` in degree `0`, the 1-morphism `⊕[n] line` has
  dimension `1` in the `n` degrees `n - 1, n - 3, …, 1 - n` and `0` in all others
  (`finrank_shiftedDirectSum_line_X`, with the cases `n = 2`, `n = 3` in
  `finrank_shiftedDirectSum_two_line_X` and `finrank_shiftedDirectSum_three_line_X`), so that
  its total dimension is `n` (`sum_finrank_shiftedDirectSum_line`);
* the sum of a sum: `⊕[2] (⊕[2] line)` has the dimensions `1`, `2`, `1` in the degrees `2`, `0`,
  `-2`, as `[2] [2] = [3] + [1]` says (`finrank_shiftedDirectSum_two_shiftedDirectSum_two_line_X`);
* the dimensions of `⊕[n] x` satisfy the identity `(q - q⁻¹) [n] = qⁿ - q⁻ⁿ` of the quantum
  integer `[n]`, read degree by degree (`finrank_shiftedDirectSum_succ_sub_pred`);
* the shifts matter: `⊕[2] line` is neither `line ⊕ line` nor `⊕[3] line`
  (`not_nonempty_shiftedDirectSum_two_iso_biprod`, `not_nonempty_shiftedDirectSum_two_iso_three`).
-/

namespace CategoryTheory.Bicategory

universe w v u

open Limits ShiftSum ShiftSum.ComplexBicategory

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section General

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [∀ a b : B, HasShift (a ⟶ b) ℤ] {a b : B}

/-- The 1-morphism `⊕[n] x` is the direct sum attached to the quantum integer `[n]`, formed in
the category `a ⟶ b` of 1-morphisms. -/
theorem shiftedDirectSum_eq_quantumSum (n : ℕ) (x : a ⟶ b) :
    shiftedDirectSum n x = quantumSum n x :=
  rfl

/-- For `n = 0` the sum `⊕[0] x` has no summand: it is a zero 1-morphism. -/
theorem isZero_shiftedDirectSum_zero (x : a ⟶ b) : IsZero (shiftedDirectSum 0 x) :=
  isZero_quantumSum_zero x

/-- For `n = 1` the sum `⊕[1] x` is `x` itself. -/
theorem nonempty_shiftedDirectSum_one_iso (x : a ⟶ b) : Nonempty (shiftedDirectSum 1 x ≅ x) :=
  nonempty_quantumSum_one_iso x

/-- For `n = 2` the sum `⊕[2] x` is `x{1} ⊕ x{-1}`. -/
theorem nonempty_shiftedDirectSum_two_iso (x : a ⟶ b) :
    Nonempty (shiftedDirectSum 2 x ≅ x⟦(1 : ℤ)⟧ ⊞ x⟦(-1 : ℤ)⟧) :=
  nonempty_quantumSum_two_iso x

/-- The choice of a direct sum does not matter: the point of every bilimit bicone over the
1-morphisms `x{n - 1 - 2k}`, `k = 0, …, n - 1`, is isomorphic to `⊕[n] x`. -/
theorem nonempty_iso_shiftedDirectSum_of_isBilimit (n : ℕ) (x : a ⟶ b)
    {c : Bicone fun k : Fin n => x⟦(n : ℤ) - 1 - 2 * (k : ℤ)⟧} (hc : c.IsBilimit) :
    Nonempty (c.pt ≅ shiftedDirectSum n x) :=
  nonempty_iso_quantumSum_of_isBilimit n x hc

/-- The shifts of `⊕[n] x` are symmetric: it is also the direct sum of the 1-morphisms
`x{1 - n + 2k}`, `k = 0, …, n - 1`. -/
theorem nonempty_shiftedDirectSum_iso_rev (n : ℕ) (x : a ⟶ b) :
    Nonempty (shiftedDirectSum n x ≅ ⨁ fun k : Fin n => x⟦(1 : ℤ) - n + 2 * (k : ℤ)⟧) :=
  nonempty_quantumSum_iso_rev n x

/-- Shifting commutes with the sum: `(⊕[n] x){t}` is `⊕[n] (x{t})`. -/
theorem nonempty_shift_shiftedDirectSum_iso (n : ℕ) (x : a ⟶ b) (t : ℤ) :
    Nonempty ((shiftedDirectSum n x)⟦t⟧ ≅ shiftedDirectSum n (x⟦t⟧)) := by
  have : PreservesBiproduct (fun k : Fin n => x⟦(n : ℤ) - 1 - 2 * (k : ℤ)⟧)
      (shiftFunctor (a ⟶ b) t) := preservesBiproduct_of_preservesProduct _
  exact ⟨(shiftFunctor (a ⟶ b) t).mapBiproduct _ ≪≫ biproduct.mapIso fun k => shiftComm x _ t⟩

end General

section Complexes

attribute [local instance] finite_line_X

/-- For the 1-morphism `line` of `ComplexBicategory`, the complex `ℚ` in degree `0`, the
1-morphism `⊕[n] line` has dimension `1` in the degrees `d` with `|d| < n` and `d ≡ n - 1` modulo
`2`, which are `n - 1, n - 3, …, 1 - n`, and dimension `0` in every other degree. -/
theorem finrank_shiftedDirectSum_line_X (n : ℕ) (d : ℤ) :
    Module.finrank ℚ ((complex (shiftedDirectSum n line)).X d) =
      if |d| < (n : ℤ) ∧ Even (d + n + 1) then 1 else 0 :=
  finrank_quantumSum_rationalLine_X n d

/-- The 1-morphism `⊕[2] line` has dimension `1` in the degrees `1` and `-1` and `0`
elsewhere. -/
theorem finrank_shiftedDirectSum_two_line_X (d : ℤ) :
    Module.finrank ℚ ((complex (shiftedDirectSum 2 line)).X d) = if d = 1 ∨ d = -1 then 1 else 0 :=
  finrank_quantumSum_two_rationalLine_X d

/-- The 1-morphism `⊕[3] line` has dimension `1` in the degrees `2`, `0` and `-2` and `0`
elsewhere. -/
theorem finrank_shiftedDirectSum_three_line_X (d : ℤ) :
    Module.finrank ℚ ((complex (shiftedDirectSum 3 line)).X d) =
      if d = 2 ∨ d = 0 ∨ d = -2 then 1 else 0 :=
  finrank_quantumSum_three_rationalLine_X d

/-- The 1-morphism `⊕[n] line` has total dimension `n`: it has `n` summands. -/
theorem sum_finrank_shiftedDirectSum_line (n : ℕ) :
    ∑ d ∈ Finset.Icc (-(n : ℤ)) n, Module.finrank ℚ ((complex (shiftedDirectSum n line)).X d) = n :=
  sum_finrank_quantumSum_rationalLine n

/-- The sum of a sum, as the product `[2] [2] = [3] + [1]` of quantum integers says: the
1-morphism `⊕[2] (⊕[2] line)` has dimension `2` in degree `0`, dimension `1` in the degrees `2`
and `-2`, and dimension `0` elsewhere. -/
theorem finrank_shiftedDirectSum_two_shiftedDirectSum_two_line_X (d : ℤ) :
    Module.finrank ℚ ((complex (shiftedDirectSum 2 (shiftedDirectSum 2 line))).X d) =
      if d = 0 then 2 else if d = 2 ∨ d = -2 then 1 else 0 := by
  have : ∀ (k : Fin 2) (i : ℤ),
      Module.Finite ℚ ((complex (line⟦((2 : ℕ) : ℤ) - 1 - 2 * (k : ℤ)⟧)).X i) := fun _ i =>
    finite_line_X (i + _)
  have : ∀ i, Module.Finite ℚ ((complex (shiftedDirectSum 2 line)).X i) := fun i =>
    finite_biproduct_complex (fun k : Fin 2 => line⟦((2 : ℕ) : ℤ) - 1 - 2 * (k : ℤ)⟧) i
  have key : Module.finrank ℚ ((complex (shiftedDirectSum 2 (shiftedDirectSum 2 line))).X d) =
      ∑ k : Fin 2, Module.finrank ℚ
        ((complex (shiftedDirectSum 2 line)).X (d + (((2 : ℕ) : ℤ) - 1 - 2 * (k : ℤ)))) :=
    finrank_biproduct_shift_complex _ (shiftedDirectSum 2 line) d
  rw [key, Fin.sum_univ_two, finrank_shiftedDirectSum_two_line_X,
    finrank_shiftedDirectSum_two_line_X]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  split_ifs <;> omega

/-- The identity `(q - q⁻¹) [n] = qⁿ - q⁻ⁿ` of the quantum integer `[n]`, read degree by degree:
for a 1-morphism `x` of `ComplexBicategory` with finite-dimensional parts, the dimensions of
`⊕[n] x` in the degrees `d + 1` and `d - 1` differ by the difference of the dimensions of `x` in
the degrees `d + n` and `d - n`. -/
theorem finrank_shiftedDirectSum_succ_sub_pred (n : ℕ) {a b : ComplexBicategory} (x : a ⟶ b)
    [∀ i, Module.Finite ℚ ((complex x).X i)] (d : ℤ) :
    (Module.finrank ℚ ((complex (shiftedDirectSum n x)).X (d + 1)) : ℤ) -
        Module.finrank ℚ ((complex (shiftedDirectSum n x)).X (d - 1)) =
      Module.finrank ℚ ((complex x).X (d + n)) - Module.finrank ℚ ((complex x).X (d - n)) := by
  set r : ℤ → ℤ := fun i => (Module.finrank ℚ ((complex x).X i) : ℤ) with hr
  have key : ∀ e : ℤ, (Module.finrank ℚ ((complex (shiftedDirectSum n x)).X e) : ℤ) =
      ∑ k : Fin n, r (e + ((n : ℤ) - 1 - 2 * (k : ℤ))) := fun e => by
    have h : Module.finrank ℚ ((complex (shiftedDirectSum n x)).X e) =
        ∑ k : Fin n, Module.finrank ℚ ((complex x).X (e + ((n : ℤ) - 1 - 2 * (k : ℤ)))) :=
      finrank_biproduct_shift_complex _ x e
    rw [h, Nat.cast_sum]
  rw [key, key, ← Finset.sum_sub_distrib,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => r (d + 1 + ((n : ℤ) - 1 - 2 * (k : ℤ))) -
      r (d - 1 + ((n : ℤ) - 1 - 2 * (k : ℤ)))) n]
  have h := Finset.sum_range_sub' (fun k : ℕ => r (d + n - 2 * (k : ℤ))) n
  have e₀ : r (d + n - 2 * ((0 : ℕ) : ℤ)) = r (d + n) := congrArg r (by push_cast; ring)
  have e₁ : r (d + n - 2 * ((n : ℕ) : ℤ)) = r (d - n) := congrArg r (by ring)
  rw [e₀, e₁] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show d + 1 + ((n : ℤ) - 1 - 2 * (k : ℤ)) = d + n - 2 * (k : ℤ) by ring,
    show d - 1 + ((n : ℤ) - 1 - 2 * (k : ℤ)) = d + n - 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring]

/-- The shifts matter: `⊕[2] line` is not isomorphic to `line ⊕ line`, which has dimension `2`
in degree `0`. -/
theorem not_nonempty_shiftedDirectSum_two_iso_biprod :
    ¬ Nonempty (shiftedDirectSum 2 line ≅ line ⊞ line) :=
  not_nonempty_quantumSum_two_iso_biprod

/-- The 1-morphisms `⊕[2] line` and `⊕[3] line` are not isomorphic: in degree `0` the first has
dimension `0` and the second has dimension `1`. -/
theorem not_nonempty_shiftedDirectSum_two_iso_three :
    ¬ Nonempty (shiftedDirectSum 2 line ≅ shiftedDirectSum 3 line) := fun ⟨e⟩ => by
  have h := finrank_complex_X_eq_of_iso e 0
  rw [finrank_shiftedDirectSum_two_line_X, finrank_shiftedDirectSum_three_line_X] at h
  exact absurd h (by decide)

end Complexes

end CategoryTheory.Bicategory
