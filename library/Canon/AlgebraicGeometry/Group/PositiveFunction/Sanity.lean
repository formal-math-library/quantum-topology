import Canon.AlgebraicGeometry.Group.LatticeTorus.Sanity
import Canon.AlgebraicGeometry.Group.PositiveFunction
import Canon.Lemmas.AlgebraicGeometry.TorusPositive

/-!
# Tests for positive rational functions on a split torus

* The rational function of a character is the value of the character at the generic point of
  the torus.
* The positive rational functions are the quotients of two non-empty sums of characters:
  `f` is positive if and only if `f · b = a` for two non-zero elements `a`, `b` of `ℕ[Λ]`.
  In particular the positive integers and the powers of a positive function are positive, a
  positive function is not zero, and the opposite of a positive function is not positive.
* Examples on the multiplicative group, with coordinate `x`: `x + 1` and `1 / (x + 1)` are
  positive.
* Non-examples: zero; the difference of two characters, such as `x - 1` on the multiplicative
  group.
-/

namespace AlgebraicGeometry.torusOfLattice.PositiveSanity

open AddMonoidAlgebra CategoryTheory

section General

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]

/-- The rational function `toFunctionField Λ (single v 1)` is the character `X_v` as a rational
function: the value of the character at the generic point of the torus, the point with values
in the field of rational functions given by `toFunctionField Λ`, is the point of the
multiplicative group with this coordinate. -/
theorem character_generic (v : Λ) :
    (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra ℤ ℤ))
      (S := CommRingCat.of (torusOfLattice Λ).X.left.functionField)
      (Spec.map (CommRingCat.ofHom (toFunctionField Λ)) ≫
        (latticeTorusDatum.character v).hom.hom.left)).hom
        (single 1 1) = toFunctionField Λ (single v 1) :=
  TorusOfLattice.character_apply _ (toFunctionField Λ) v

/-- The constant function `1`, the trivial character, is positive. -/
theorem isPositive_one : IsPositive (1 : (torusOfLattice Λ).X.left.functionField) := by
  have h := IsPositive.character (0 : Λ)
  rwa [← AddMonoidAlgebra.one_def, map_one] at h

/-- A homomorphism of semirings from `ℕ[M]` to the rational functions which sends the basis
elements to positive functions sends every non-zero element to a positive function. -/
theorem isPositive_map_of_forall_single {M : Type} [AddMonoid M]
    (ρ : AddMonoidAlgebra ℕ M →+* (torusOfLattice Λ).X.left.functionField)
    (h : ∀ m, IsPositive (ρ (single m 1))) {a : AddMonoidAlgebra ℕ M} (ha : a ≠ 0) :
    IsPositive (ρ a) := by
  have key : ∀ a : AddMonoidAlgebra ℕ M, a = 0 ∨ IsPositive (ρ a) := by
    intro a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact Or.inl rfl
    | add x y hx hy =>
      rcases hx with rfl | hx
      · rwa [zero_add]
      rcases hy with rfl | hy
      · rw [add_zero]
        exact Or.inr hx
      · right
        rw [map_add]
        exact hx.add hy
    | single v n =>
      induction n with
      | zero => exact Or.inl (single_zero v)
      | succ n ih =>
        right
        rw [single_add, map_add]
        rcases ih with h0 | h1
        · rw [h0, map_zero, zero_add]
          exact h v
        · exact h1.add (h v)
  exact (key a).resolve_left ha

/-- A non-empty sum of characters is positive. -/
theorem isPositive_natSum {a : AddMonoidAlgebra ℕ Λ} (ha : a ≠ 0) : IsPositive (natSum Λ a) :=
  isPositive_map_of_forall_single (natSum Λ)
    (fun v => by rw [natSum_single_one]; exact .character v) ha

/-- The positive rational functions are the quotients of two non-empty sums of characters:
`f` is positive if and only if `f · b = a` for two non-zero elements `a` and `b` of `ℕ[Λ]`,
sums of characters with natural numbers as coefficients. -/
theorem isPositive_iff_exists_div (f : (torusOfLattice Λ).X.left.functionField) :
    IsPositive f ↔ ∃ a b : AddMonoidAlgebra ℕ Λ, a ≠ 0 ∧ b ≠ 0 ∧
      f * natSum Λ b = natSum Λ a := by
  constructor
  · intro h
    induction h with
    | character v =>
      exact ⟨single v 1, 1, single_ne_zero.2 one_ne_zero, one_ne_zero, by
        rw [map_one, mul_one, natSum_single_one]⟩
    | add _ _ ihf ihg =>
      obtain ⟨a, b, ha, hb, h1⟩ := ihf
      obtain ⟨c, d, hc, hd, h2⟩ := ihg
      exact ⟨a * d + c * b, b * d,
        fun h => mul_ne_zero_nat ha hd (eq_zero_of_add_eq_zero h), mul_ne_zero_nat hb hd, by
          rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h2]
          ring⟩
    | mul _ _ ihf ihg =>
      obtain ⟨a, b, ha, hb, h1⟩ := ihf
      obtain ⟨c, d, hc, hd, h2⟩ := ihg
      exact ⟨a * c, b * d, mul_ne_zero_nat ha hc, mul_ne_zero_nat hb hd, by
        rw [map_mul, map_mul, ← h1, ← h2]
        ring⟩
    | @inv f _ ih =>
      obtain ⟨a, b, ha, hb, h1⟩ := ih
      have hf : f ≠ 0 := by
        rintro rfl
        rw [zero_mul] at h1
        exact natSum_ne_zero ha h1.symm
      exact ⟨b, a, hb, ha, by rw [← h1, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]⟩
  · rintro ⟨a, b, ha, hb, h⟩
    have hf : f = natSum Λ a * (natSum Λ b)⁻¹ := by
      rw [← h, mul_assoc, mul_inv_cancel₀ (natSum_ne_zero hb), mul_one]
    rw [hf]
    exact (isPositive_natSum ha).mul (isPositive_natSum hb).inv

/-- The positive integers are positive rational functions. -/
theorem isPositive_natCast (n : ℕ) :
    IsPositive ((n + 1 : ℕ) : (torusOfLattice Λ).X.left.functionField) := by
  have h : ((n + 1 : ℕ) : (torusOfLattice Λ).X.left.functionField) =
      natSum Λ ((n + 1 : ℕ) : AddMonoidAlgebra ℕ Λ) := (map_natCast _ _).symm
  rw [h]
  refine isPositive_natSum fun h0 => ?_
  have h1 := congrArg (count Λ) h0
  rw [map_natCast, map_zero] at h1
  exact absurd h1 (Nat.succ_ne_zero n)

/-- The powers of a positive rational function, with integers as exponents, are positive. -/
theorem isPositive_zpow {f : (torusOfLattice Λ).X.left.functionField} (h : IsPositive f)
    (n : ℤ) : IsPositive (f ^ n) := by
  have hpow : ∀ k : ℕ, IsPositive (f ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact isPositive_one
    | succ k ih => rw [pow_succ]; exact ih.mul h
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow k
  | negSucc k => rw [zpow_negSucc]; exact (hpow (k + 1)).inv

/-- A positive rational function is not zero. -/
theorem ne_zero_of_isPositive {f : (torusOfLattice Λ).X.left.functionField}
    (h : IsPositive f) : f ≠ 0 := by
  obtain ⟨a, b, ha, -, h1⟩ := (isPositive_iff_exists_div f).1 h
  rintro rfl
  rw [zero_mul] at h1
  exact natSum_ne_zero ha h1.symm

/-- **Non-example.** Zero is not positive. -/
theorem not_isPositive_zero : ¬ IsPositive (0 : (torusOfLattice Λ).X.left.functionField) :=
  fun h => ne_zero_of_isPositive h rfl

/-- The opposite of a positive rational function is not positive: there is no subtraction. -/
theorem not_isPositive_neg {f : (torusOfLattice Λ).X.left.functionField} (h : IsPositive f) :
    ¬ IsPositive (-f) := fun h' =>
  not_isPositive_zero (by simpa using h.add h')

/-- **Non-example.** The difference of two characters is not positive: it vanishes at the unit
point of the torus, where a positive function has a positive value. -/
theorem not_isPositive_character_sub_character (u v : Λ) :
    ¬ IsPositive (toFunctionField Λ (single u 1) - toFunctionField Λ (single v 1)) := fun h => by
  obtain ⟨a, b, ha, -, h1⟩ := (isPositive_iff_exists_div _).1 h
  rw [← natSum_single_one, ← natSum_single_one, sub_mul, sub_eq_iff_eq_add, ← map_mul,
    ← map_mul, ← map_add] at h1
  have h2 := congrArg (count Λ) (natSum_injective Λ h1)
  rw [map_mul, map_add, map_mul, count_single, count_single, one_mul] at h2
  exact ha (eq_zero_of_count_eq_zero (by omega))

end General

section MultiplicativeGroup

/-- **Example.** On the multiplicative group, with coordinate `x`, the function `x + 1` is
positive. -/
theorem isPositive_coordinate_add_one :
    IsPositive (toFunctionField ℤ (single 1 1) + 1) :=
  (IsPositive.character 1).add isPositive_one

/-- **Example.** On the multiplicative group, the function `1 / (x + 1)` is positive. -/
theorem isPositive_inv_coordinate_add_one :
    IsPositive (toFunctionField ℤ (single 1 1) + 1)⁻¹ :=
  isPositive_coordinate_add_one.inv

/-- **Non-example.** On the multiplicative group, the function `x - 1` is not positive. -/
theorem not_isPositive_coordinate_sub_one :
    ¬ IsPositive (toFunctionField ℤ (single 1 1) - 1) := by
  have h := not_isPositive_character_sub_character (1 : ℤ) 0
  rwa [← AddMonoidAlgebra.one_def, map_one] at h

/-- **Non-example.** On the multiplicative group, zero is not positive. -/
theorem not_isPositive_zero_multiplicativeGroup :
    ¬ IsPositive (0 : (torusOfLattice ℤ).X.left.functionField) :=
  not_isPositive_zero

end MultiplicativeGroup

end AlgebraicGeometry.torusOfLattice.PositiveSanity
