/-
Tests for positive changes of coordinates.
-/
import Canon.AlgebraicGeometry.Group.PositiveRationalMap.Sanity
import Canon.FockGoncharov.HigherTeichmuller.PositiveTransition
import Canon.Lemmas.FockGoncharov.TorusPolynomial
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Tests for positive changes of coordinates

* The source's example: `x = a + b, y = b` is positive and its inverse `a = x - y, b = y` is not.
* The sign change and the constant zero map are not positive.
* A positive change keeps positive real points positive.
* The empty set of pairs is not positive: a change of coordinates is defined at the general point.
* On the graph of a rational function the notion says that the function is positive, and on the
  graph of a rational map of tori that the map is positive.
-/

namespace FockGoncharov.PositiveTransitionSanity

open AlgebraicGeometry MvPolynomial torusOfLattice

variable {I J : Type}

/-- A coordinate character is the function of its variable. -/
theorem natPolynomial_X (i : I) : natPolynomial I (X i) =
    toFunctionField _ (AddMonoidAlgebra.single (Finsupp.single i 1) 1) := by
  rw [natPolynomial, RingHom.comp_apply, map_X, torusPolynomial_X]

/-- Values of polynomials with natural coefficients. -/
theorem aeval_map {K : Type} [Field K] (x : I → K) (p : MvPolynomial I ℕ) :
    aeval x (MvPolynomial.map (Nat.castRingHom ℤ) p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- A non-zero polynomial with natural coefficients is positive at positive points. -/
theorem aeval_pos {x : I → ℝ} (hx : ∀ i, 0 < x i) {p : MvPolynomial I ℕ} (hp : p ≠ 0) :
    0 < aeval x p := by
  have key : ∀ p : MvPolynomial I ℕ, p = 0 ∨ 0 < aeval x p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n =>
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact Or.inl C_0
      · exact Or.inr (by simpa using h)
    | add p q hp hq =>
      rcases hp with rfl | hp
      · rwa [zero_add]
      rcases hq with rfl | hq
      · rw [add_zero]; exact Or.inr hp
      · exact Or.inr (by rw [map_add]; exact add_pos hp hq)
    | mul_X p i hp =>
      rcases hp with rfl | hp
      · exact Or.inl (zero_mul _)
      · exact Or.inr (by rw [map_mul, aeval_X]; exact mul_pos hp (hx i))
  exact (key p).resolve_left hp

/-- The product of two non-zero polynomials with natural coefficients is not zero. -/
theorem natPoly_mul_ne_zero {p q : MvPolynomial I ℕ} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 :=
  fun h => by
    have := congrArg (natPolynomial I) h
    rw [map_mul, map_zero] at this
    exact mul_ne_zero (PositiveSanity.ne_zero_of_isPositive (isPositive_natPolynomial hp))
      (PositiveSanity.ne_zero_of_isPositive (isPositive_natPolynomial hq)) this

/-- The positive rational functions on the torus are the ratios of two non-zero polynomials with
coefficients `0, 1, 2, …` in its coordinates. -/
theorem exists_ratio {f : (torusOfLattice (I →₀ ℤ)).X.left.functionField} (hf : IsPositive f) :
    ∃ p q : MvPolynomial I ℕ, p ≠ 0 ∧ q ≠ 0 ∧ f * natPolynomial I q = natPolynomial I p := by
  have hne : ∀ {p : MvPolynomial I ℕ}, p ≠ 0 → natPolynomial I p ≠ 0 := fun h =>
    PositiveSanity.ne_zero_of_isPositive (isPositive_natPolynomial h)
  induction hf with
  | character v =>
    induction v using Finsupp.induction_linear with
    | zero =>
      exact ⟨1, 1, one_ne_zero, one_ne_zero, by
        rw [map_one, mul_one, ← AddMonoidAlgebra.one_def, map_one]⟩
    | add v w hv hw =>
      obtain ⟨p, q, hp, hq, h⟩ := hv
      obtain ⟨p', q', hp', hq', h'⟩ := hw
      refine ⟨p * p', q * q', natPoly_mul_ne_zero hp hp', natPoly_mul_ne_zero hq hq', ?_⟩
      rw [show (AddMonoidAlgebra.single (v + w) (1 : ℤ)) =
          AddMonoidAlgebra.single v 1 * AddMonoidAlgebra.single w 1 by
        rw [AddMonoidAlgebra.single_mul_single, mul_one], map_mul, map_mul, map_mul, ← h, ← h']
      ring
    | single i n =>
      induction n using Int.induction_on with
      | zero =>
        exact ⟨1, 1, one_ne_zero, one_ne_zero, by
          rw [Finsupp.single_zero, map_one, mul_one, ← AddMonoidAlgebra.one_def, map_one]⟩
      | succ n ih =>
        obtain ⟨p, q, hp, hq, h⟩ := ih
        refine ⟨p * X i, q, natPoly_mul_ne_zero hp (X_ne_zero i), hq, ?_⟩
        rw [Finsupp.single_add, show (AddMonoidAlgebra.single (Finsupp.single i (n : ℤ) +
            Finsupp.single i 1) (1 : ℤ)) = AddMonoidAlgebra.single (Finsupp.single i (n : ℤ)) 1 *
              AddMonoidAlgebra.single (Finsupp.single i 1) 1 by
          rw [AddMonoidAlgebra.single_mul_single, mul_one], map_mul, map_mul, ← h, natPolynomial_X]
        ring
      | pred n ih =>
        obtain ⟨p, q, hp, hq, h⟩ := ih
        refine ⟨p, q * X i, hp, natPoly_mul_ne_zero hq (X_ne_zero i), ?_⟩
        rw [map_mul, ← h, natPolynomial_X, ← mul_assoc, mul_right_comm, ← map_mul,
          AddMonoidAlgebra.single_mul_single, mul_one, ← Finsupp.single_add, sub_add_cancel]
  | add _ _ ihf ihg =>
    obtain ⟨a, b, ha, hb, h1⟩ := ihf
    obtain ⟨c, d, hc, hd, h2⟩ := ihg
    refine ⟨a * d + c * b, b * d, fun h => natPoly_mul_ne_zero ha hd ?_,
      natPoly_mul_ne_zero hb hd, by rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h2]; ring⟩
    ext e
    have := congrArg (coeff e) h
    rw [coeff_add, coeff_zero] at this
    rw [coeff_zero]
    omega
  | mul _ _ ihf ihg =>
    obtain ⟨a, b, ha, hb, h1⟩ := ihf
    obtain ⟨c, d, hc, hd, h2⟩ := ihg
    exact ⟨a * c, b * d, natPoly_mul_ne_zero ha hc, natPoly_mul_ne_zero hb hd, by
      rw [map_mul, map_mul, ← h1, ← h2]; ring⟩
  | @inv f hf ih =>
    obtain ⟨a, b, ha, hb, h1⟩ := ih
    exact ⟨b, a, hb, ha, by
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ (PositiveSanity.ne_zero_of_isPositive hf), one_mul]⟩

/-- A positive change of coordinates keeps positive real points positive. -/
theorem pos_of_isPositiveTransition {R : ∀ (K : Type) [Field K], (I → K) → (J → K) → Prop}
    (h : IsPositiveTransition R) {x : I → ℝ} {y : J → ℝ} (hR : R ℝ x y) (hx : ∀ i, 0 < x i)
    (j : J) : 0 < y j := by
  obtain ⟨f, hf, hfR⟩ := h.1 j
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_ratio hf
  have e := hfR _ _ hpq ℝ x y hR
  rw [aeval_map, aeval_map] at e
  exact pos_of_mul_pos_left (e ▸ aeval_pos hx hp) (aeval_pos hx hq).le

/-- Ratios of polynomials with natural coefficients, defined everywhere on the pairs, give
positive changes. -/
theorem isPositiveTransition_of_polynomial {R : ∀ (K : Type) [Field K], (I → K) → (J → K) → Prop}
    (p : J → MvPolynomial I ℕ) (hp : ∀ j, p j ≠ 0)
    (hR : ∀ (K : Type) [Field K] [CharZero K] (x : I → K) (y : J → K),
      R K x y ↔ ∀ j, y j = aeval x (p j)) : IsPositiveTransition R := by
  refine ⟨fun j => ?_, 1, one_ne_zero, fun K _ _ x _ _ => ⟨fun j => aeval x (p j),
    (hR K x _).2 fun _ => rfl, fun y hy => funext ((hR K x y).1 hy)⟩⟩
  refine ⟨natPolynomial I (p j), isPositive_natPolynomial (hp j), fun a b hab K _ _ x y h => ?_⟩
  have hpoly : MvPolynomial.map (Nat.castRingHom ℤ) (p j) * b = a :=
    torusPolynomial_injective (by rw [map_mul]; exact hab)
  rw [← hpoly, map_mul, aeval_map, (hR K x y).1 h j]

/-- **Example of the source.** The map `x = a + b, y = b` is positive. -/
theorem isPositiveTransition_sum : IsPositiveTransition
    (fun K (_ : Field K) (x y : Fin 2 → K) => y = ![x 0 + x 1, x 1]) := by
  refine isPositiveTransition_of_polynomial ![X 0 + X 1, X 1] ?_ ?_
  · intro j
    fin_cases j
    · intro h
      have := congrArg (aeval fun _ => (1 : ℝ)) h
      norm_num at this
    · exact X_ne_zero 1
  · refine fun K _ _ x y => ⟨?_, fun h => funext fun j => ?_⟩
    · rintro rfl j
      fin_cases j <;> simp
    · rw [h j]
      fin_cases j <;> simp

/-- **Non-example of the source.** Its inverse `a = x - y, b = y` is not positive. -/
theorem not_isPositiveTransition_sub : ¬ IsPositiveTransition
    (fun K (_ : Field K) (x y : Fin 2 → K) => y = ![x 0 - x 1, x 1]) := fun h => by
  have := pos_of_isPositiveTransition h (x := ![1, 2]) (y := ![1 - 2, 2]) (by simp)
    (by intro i; fin_cases i <;> norm_num) 0
  norm_num at this

/-- **Non-example.** The change of sign is not positive, though its square is. -/
theorem not_isPositiveTransition_neg : ¬ IsPositiveTransition
    (fun K (_ : Field K) (x y : Fin 1 → K) => y = fun i => -x i) := fun h => by
  have := pos_of_isPositiveTransition h (x := fun _ => 1) (y := fun _ => -1) rfl
    (fun _ => one_pos) 0
  norm_num at this

/-- **Non-example.** The empty set of pairs is no change of coordinates: it is nowhere defined. -/
theorem not_isPositiveTransition_empty : ¬ IsPositiveTransition
    (fun K (_ : Field K) (_ : Fin 1 → K) (_ : Fin 1 → K) => False) := fun ⟨_, Δ, hΔ, h⟩ => by
  obtain ⟨x, hx⟩ : ∃ x : Fin 1 → ℚ, aeval x (Δ * X 0) ≠ 0 := by
    by_contra! hc
    refine mul_ne_zero hΔ (X_ne_zero (0 : Fin 1))
      (map_injective (Int.castRingHom ℚ) Int.cast_injective ?_)
    rw [map_zero]
    refine MvPolynomial.funext fun x => ?_
    rw [map_zero, eval_map]
    simpa [aeval_def] using hc x
  rw [map_mul, mul_ne_zero_iff, aeval_X] at hx
  obtain ⟨_, hy, -⟩ := h ℚ x (fun i => by rw [Subsingleton.elim i 0]; exact hx.2) hx.1
  exact hy

/-- **Non-example.** Zero is not a positive function. -/
theorem not_isPositiveTransition_zero : ¬ IsPositiveTransition
    (fun K (_ : Field K) (_ y : Fin 1 → K) => y = 0) := fun h =>
  lt_irrefl _ (pos_of_isPositiveTransition h (x := fun _ => 1) (y := 0) rfl (fun _ => one_pos) 0)

/-- The pairs of a point and the value there of the rational functions `g j`. -/
def graph (g : J → (torusOfLattice (I →₀ ℤ)).X.left.functionField) (K : Type) [Field K]
    (x : I → K) (y : J → K) : Prop :=
  ∀ j (a b : MvPolynomial I ℤ), g j * torusPolynomial I b = torusPolynomial I a →
    y j * aeval x b = aeval x a

/-- The field of rational functions of the torus has characteristic zero. -/
theorem charZero_functionField :
    CharZero (torusOfLattice (I →₀ ℤ)).X.left.functionField :=
  charZero_of_inj_zero fun n hn => by
    rcases n with _ | n
    · rfl
    · exact absurd hn
        (PositiveSanity.ne_zero_of_isPositive (PositiveSanity.isPositive_natCast (Λ := I →₀ ℤ) n))

/-- Finitely many positive rational functions have values off the zeros of one polynomial. -/
theorem exists_graph_generic [Finite J] {g : J → (torusOfLattice (I →₀ ℤ)).X.left.functionField}
    (h : ∀ j, IsPositive (g j)) : ∃ Δ : MvPolynomial I ℤ, Δ ≠ 0 ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) → aeval x Δ ≠ 0 →
        ∃! y, graph g K x y := by
  have := Fintype.ofFinite J
  choose p q _ hq hpq using fun j => exists_ratio (h j)
  refine ⟨∏ j, MvPolynomial.map (Nat.castRingHom ℤ) (q j), Finset.prod_ne_zero_iff.2 fun j _ =>
    fun e => hq j (map_injective (Nat.castRingHom ℤ) Nat.cast_injective (e.trans (map_zero _).symm)),
    fun K _ _ x _ hx => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hx
  have hne := fun j => hx j (Finset.mem_univ j)
  refine ⟨fun j => aeval x (MvPolynomial.map (Nat.castRingHom ℤ) (p j)) /
    aeval x (MvPolynomial.map (Nat.castRingHom ℤ) (q j)), fun j a b hab => ?_, fun y hy => ?_⟩
  · have e : MvPolynomial.map (Nat.castRingHom ℤ) (p j) * b =
        a * MvPolynomial.map (Nat.castRingHom ℤ) (q j) := torusPolynomial_injective (by
      rw [map_mul, map_mul, ← hab]
      show natPolynomial I (p j) * _ = _ * natPolynomial I (q j)
      rw [← hpq j]
      ring)
    have := congrArg (aeval x) e
    rw [map_mul, map_mul] at this
    rw [div_mul_eq_mul_div, div_eq_iff (hne j)]
    linear_combination this
  · exact funext fun j => eq_div_of_mul_eq (hne j) (hy j _ _ (hpq j))

/-- **Comparison with positive rational functions.** On the graphs of rational functions the
notion says exactly that every one of them is positive: the generic point of the torus is one of
the points compared. -/
theorem isPositiveTransition_graph_iff [Finite J]
    (g : J → (torusOfLattice (I →₀ ℤ)).X.left.functionField) :
    IsPositiveTransition (graph g) ↔ ∀ j, IsPositive (g j) := by
  refine ⟨fun h j => ?_, fun h => ⟨fun j => ⟨g j, h j, fun a b hab K _ _ x y hR => hR j a b hab⟩,
    exists_graph_generic h⟩⟩
  obtain ⟨f, hf, hfR⟩ := h.1 j
  obtain ⟨p, q, -, hq, hpq⟩ := exists_ratio hf
  have := charZero_functionField (I := I)
  let x : I → (torusOfLattice (I →₀ ℤ)).X.left.functionField := fun i => torusPolynomial I (X i)
  have hx : ∀ b : MvPolynomial I ℤ, aeval x b = torusPolynomial I b := fun b => by
    induction b using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, x]
  have e := hfR _ _ hpq _ x g fun j a b hab => by rw [hx, hx]; exact hab
  rw [hx, hx] at e
  have : g j * natPolynomial I q = f * natPolynomial I q := e.trans hpq.symm
  rw [mul_right_cancel₀ (PositiveSanity.ne_zero_of_isPositive (isPositive_natPolynomial hq)) this]
  exact hf

/-- **Comparison with positive rational maps.** A rational map between the tori is positive
exactly when the change of coordinates given by it is. -/
theorem isPositiveTransition_map_iff [Finite J]
    (f : (torusOfLattice (I →₀ ℤ)).X.left ⤏ (torusOfLattice (J →₀ ℤ)).X.left) :
    IsPositiveTransition
        (graph fun j => pullbackHom f (AddMonoidAlgebra.single (Finsupp.single j 1) 1)) ↔
      IsPositiveRationalMap f := by
  rw [isPositiveTransition_graph_iff, PositiveRationalMapSanity.isPositiveRationalMap_iff]
  refine ⟨fun h v => ?_, fun h j => h _⟩
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [← AddMonoidAlgebra.one_def, map_one]
    exact PositiveSanity.isPositive_one
  | add v w hv hw =>
    rw [show (AddMonoidAlgebra.single (v + w) (1 : ℤ)) =
        AddMonoidAlgebra.single v 1 * AddMonoidAlgebra.single w 1 by
      rw [AddMonoidAlgebra.single_mul_single, mul_one], map_mul]
    exact hv.mul hw
  | single j n =>
    have h1 : ∀ k : ℕ, IsPositive (pullbackHom f
        (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) 1)) := by
      intro k
      induction k with
      | zero =>
        rw [Nat.cast_zero, Finsupp.single_zero, ← AddMonoidAlgebra.one_def, map_one]
        exact PositiveSanity.isPositive_one
      | succ k ih =>
        rw [Nat.cast_succ, Finsupp.single_add,
          show (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ) + Finsupp.single j 1) (1 : ℤ)) =
            AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) 1 *
              AddMonoidAlgebra.single (Finsupp.single j 1) 1 by
          rw [AddMonoidAlgebra.single_mul_single, mul_one], map_mul]
        exact ih.mul (h j)
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact h1 k
    · have hmul : pullbackHom f (AddMonoidAlgebra.single (Finsupp.single j (-(k : ℤ))) 1) *
          pullbackHom f (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) 1) = 1 := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one, ← Finsupp.single_add,
          neg_add_cancel, Finsupp.single_zero, ← AddMonoidAlgebra.one_def, map_one]
      rw [eq_inv_of_mul_eq_one_left hmul]
      exact (h1 k).inv

end FockGoncharov.PositiveTransitionSanity
