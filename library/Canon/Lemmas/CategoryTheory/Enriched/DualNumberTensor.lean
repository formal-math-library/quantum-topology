import Canon.Lemmas.CategoryTheory.Enriched.DualNumberDG

/-!
# The dual numbers as a graded commutative algebra

The dual numbers `k[ε]`, with `ε` of degree `1`, are graded commutative: elements of odd degrees
have product zero, so that `x y = (-1) ^ (p q) y x` for `x` of degree `p` and `y` of degree `q`.
Hence the differential graded category of the dual numbers, with its one object, is differential
graded symmetric monoidal, the tensor product of morphisms being their product.
-/

universe u

namespace CategoryTheory

namespace EnrichedDGCategory

variable {k : Type u} [CommRing k]

/-- The dual number `1`, of degree `0`. -/
def dualNumberOne : dualNumberDeg k 0 :=
  ⟨1, fun h ↦ absurd rfl h, fun _ ↦ rfl⟩

/-- The underlying dual number of `dualNumberOne`. -/
@[simp]
theorem coe_dualNumberOne : ((dualNumberOne : dualNumberDeg k 0) : DualNumber k) = 1 :=
  rfl

/-- The underlying dual number of a product of graded pieces. -/
@[simp]
theorem coe_dualNumberComp {p q n : ℤ} (h : p + q = n) (g : dualNumberDeg k p)
    (f : dualNumberDeg k q) : (dualNumberComp h g f : DualNumber k) = g * f :=
  rfl

/-- The dual number `1` is closed. -/
theorem dualNumberDif_one (c : k) (n : ℤ) : dualNumberDif c 0 n dualNumberOne = 0 := by
  by_cases h : n + 1 = 0
  · exact Subtype.ext ((dualNumberDif_apply c h _).trans (dualNumberD_inl c 1))
  · rw [dualNumberDif_eq_zero c h, LinearMap.zero_apply]

/-- Two dual numbers of odd degrees have product zero. -/
theorem dualNumber_mul_eq_zero_of_odd {p q : ℤ} (hp : Odd p) (hq : Odd q) {x y : DualNumber k}
    (hx : x ∈ dualNumberDeg k p) (hy : y ∈ dualNumberDeg k q) : x * y = 0 := by
  have hx₀ : x.fst = 0 := hx.1 fun h ↦ by simp [h] at hp
  have hy₀ : y.fst = 0 := hy.1 fun h ↦ by simp [h] at hq
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, hx₀, zero_mul]
    rfl
  · rw [TrivSqZeroExt.snd_mul, hx₀, hy₀]
    simp

/-- The underlying dual number of a multiple by a sign. -/
theorem coe_negOnePow_smul_dualNumber {m : ℤ} (n : ℤ) (x : dualNumberDeg k m) :
    ((n.negOnePow • x : dualNumberDeg k m) : DualNumber k) =
      ((n.negOnePow : ℤ) : DualNumber k) * x := by
  rw [Units.smul_def, Submodule.coe_smul_of_tower, zsmul_eq_mul]

/-- The interchange law of the dual numbers:
`(f g) (f' g') = (-1) ^ (|g| |f'|) (f f') (g g')`. -/
theorem dualNumberComp_interchange {p q p' q' m m' n₁ n₂ n : ℤ} (hm : p + p' = m)
    (hm' : q + q' = m') (h₁ : p + q = n₁) (h₂ : p' + q' = n₂) (h : n₁ + n₂ = n) (h' : m + m' = n)
    (f : dualNumberDeg k p) (g : dualNumberDeg k q) (f' : dualNumberDeg k p')
    (g' : dualNumberDeg k q') :
    dualNumberComp h (dualNumberComp h₁ f g) (dualNumberComp h₂ f' g') =
      (q * p').negOnePow •
        dualNumberComp h' (dualNumberComp hm f f') (dualNumberComp hm' g g') := by
  refine Subtype.ext ?_
  rw [coe_negOnePow_smul_dualNumber]
  simp only [coe_dualNumberComp]
  rcases Int.even_or_odd (q * p') with he | ho
  · rw [Int.negOnePow_even _ he]
    simp only [Units.val_one, Int.cast_one, one_mul]
    ring
  · have h₀ : (g : DualNumber k) * f' = 0 :=
      dualNumber_mul_eq_zero_of_odd (Int.odd_mul.1 ho).1 (Int.odd_mul.1 ho).2 g.2 f'.2
    linear_combination ((f : DualNumber k) * g' -
      ((q * p').negOnePow : ℤ) * ((f : DualNumber k) * g')) * h₀

/-- The dual numbers are graded commutative: `f g = (-1) ^ (|f| |g|) g f`. -/
theorem dualNumberComp_comm {p q n : ℤ} (h : p + q = n) (h' : q + p = n) (f : dualNumberDeg k p)
    (g : dualNumberDeg k q) :
    dualNumberComp h f g = (p * q).negOnePow • dualNumberComp h' g f := by
  refine Subtype.ext ?_
  rw [coe_negOnePow_smul_dualNumber]
  simp only [coe_dualNumberComp]
  rcases Int.even_or_odd (p * q) with he | ho
  · rw [Int.negOnePow_even _ he]
    simp only [Units.val_one, Int.cast_one, one_mul]
    ring
  · have h₀ : (f : DualNumber k) * g = 0 :=
      dualNumber_mul_eq_zero_of_odd (Int.odd_mul.1 ho).1 (Int.odd_mul.1 ho).2 f.2 g.2
    linear_combination (1 - (((p * q).negOnePow : ℤ) : DualNumber k)) * h₀

/-- The product of graded pieces of the dual numbers is associative. -/
theorem dualNumberOne_comp_assoc {p q r m m' n : ℤ} (hm : p + q = m) (hm' : q + r = m')
    (h : m + r = n) (h' : p + m' = n) (f : dualNumberDeg k p) (g : dualNumberDeg k q)
    (e : dualNumberDeg k r) :
    dualNumberComp (zero_add n) dualNumberOne (dualNumberComp h (dualNumberComp hm f g) e) =
      dualNumberComp (add_zero n) (dualNumberComp h' f (dualNumberComp hm' g e)) dualNumberOne :=
  Subtype.ext ((one_mul _).trans ((mul_assoc _ _ _).trans (mul_one _).symm))

/-- Graded commutativity of the dual numbers, in the form of the naturality of the symmetry `1`
up to the Koszul sign. -/
theorem dualNumberOne_comp_comm {p q n : ℤ} (h : p + q = n) (h' : q + p = n)
    (f : dualNumberDeg k p) (g : dualNumberDeg k q) :
    dualNumberComp (zero_add n) dualNumberOne (dualNumberComp h f g) =
      (p * q).negOnePow • dualNumberComp (add_zero n) (dualNumberComp h' g f) dualNumberOne := by
  refine Subtype.ext ?_
  have key := congrArg Subtype.val (dualNumberComp_comm h h' f g)
  rw [coe_negOnePow_smul_dualNumber] at key ⊢
  simp only [coe_dualNumberComp, coe_dualNumberOne, one_mul, mul_one] at key ⊢
  exact key

/-- The pentagon axiom for the associativity isomorphism `1` of the dual numbers. -/
theorem dualNumberOne_pentagon :
    dualNumberComp (zero_add 0) (dualNumberOne (k := k)) dualNumberOne =
      dualNumberComp (zero_add 0) (dualNumberComp (zero_add 0) dualNumberOne dualNumberOne)
        (dualNumberComp (zero_add 0) dualNumberOne
          (dualNumberComp (zero_add 0) dualNumberOne dualNumberOne)) :=
  Subtype.ext (by simp)

/-- The hexagon axiom for the associativity and symmetry isomorphisms `1` of the dual numbers. -/
theorem dualNumberOne_hexagon :
    dualNumberComp (zero_add 0) (dualNumberOne (k := k))
        (dualNumberComp (zero_add 0) dualNumberOne dualNumberOne) =
      dualNumberComp (zero_add 0) (dualNumberComp (zero_add 0) dualNumberOne dualNumberOne)
        (dualNumberComp (zero_add 0) dualNumberOne
          (dualNumberComp (zero_add 0) dualNumberOne dualNumberOne)) :=
  Subtype.ext (by simp)

end EnrichedDGCategory

end CategoryTheory
