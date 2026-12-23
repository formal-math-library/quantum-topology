/-
Tests for the Magnus expansion of the free group on `m` generators.
-/
import Canon.GroupTheory.MagnusHom
import Canon.GroupTheory.MagnusExpansion.Sanity
import Canon.Lemmas.GroupTheory.MagnusExpansion

/-!
# Tests for the Magnus expansion of the free group on `m` generators

* The expansion is the case of integer coefficients and of the generators `x_0, …, x_{m-1}` of
  `FreeGroup.magnus`.
* Values: a generator goes to `1 + X_i`, its inverse to the alternating geometric series, a
  product of two generators to `1 + X_i + X_j + X_i X_j`; the series of `x_i ^ 2 * x_j ^ (-3)`
  contains the word `X_i X_j` with the coefficient `-6`; the linear term counts the exponent
  sums.
* Every series in the image has constant term `1`; the expansion is injective (Magnus), and it
  tells `x_0 x_1` from `x_1 x_0`, which no homomorphism to a commutative group does.
-/

namespace FreeGroup.magnusHom.Sanity

open GradedCompletion

/-- The expansion is the Magnus expansion `FreeGroup.magnus` with integer coefficients of the
free group on the set `Fin m`. -/
theorem eq_magnus (m : ℕ) : magnusHom m = magnus ℤ (Fin m) :=
  rfl

/-! ### Values -/

/-- Value: the expansion of the generator `x_i` is `1 + X_i`: its term of degree zero is `1`,
its term of degree one is the variable `X_i`, and the other terms vanish. -/
theorem component_of (m : ℕ) (i : Fin m) (d : ℕ) :
    component (FreeAlgebra.gradedPart ℤ (Fin m)) d
        (magnusHom m (of i) : (GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m)))ˣ) =
      if d = 0 then 1 else if d = 1 then FreeAlgebra.ι ℤ i else 0 :=
  component_magnus_of ℤ (Fin m) i d

/-- Value: the expansion of the inverse of the generator `x_i` is the alternating geometric
series `1 - X_i + X_i ^ 2 - X_i ^ 3 + ⋯`. -/
theorem component_of_inv (m : ℕ) (i : Fin m) (d : ℕ) :
    component (FreeAlgebra.gradedPart ℤ (Fin m)) d
        (magnusHom m (of i)⁻¹ : (GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m)))ˣ) =
      (-FreeAlgebra.ι ℤ i) ^ d :=
  component_magnus_of_inv ℤ (Fin m) i d

/-- Value: the expansion of a product `x_i * x_j` of two generators is
`1 + X_i + X_j + X_i * X_j`, with the variables in the order of the letters. -/
theorem component_of_mul_of (m : ℕ) (i j : Fin m) (d : ℕ) :
    component (FreeAlgebra.gradedPart ℤ (Fin m)) d
        (magnusHom m (of i * of j) : (GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m)))ˣ) =
      if d = 0 then 1 else if d = 1 then FreeAlgebra.ι ℤ i + FreeAlgebra.ι ℤ j
        else if d = 2 then FreeAlgebra.ι ℤ i * FreeAlgebra.ι ℤ j else 0 := by
  have h : ((magnusHom m (of i * of j) : (GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m)))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) =
      1 + magnusVar ℤ (Fin m) i + magnusVar ℤ (Fin m) j +
        magnusVar ℤ (Fin m) i * magnusVar ℤ (Fin m) j := by
    rw [eq_magnus, _root_.map_mul, Units.val_mul, magnus_of, magnus_of, mul_add, mul_one,
      add_mul, one_mul, ← add_assoc]
  rw [h, magnusVar, magnusVar, ofHomogeneous_mul, map_add, map_add, map_add, component_one,
    component_ofHomogeneous, component_ofHomogeneous, component_ofHomogeneous]
  rcases d with _ | _ | _ | d <;> simp

/-- Every series in the image has constant term `1`. -/
theorem component_zero (m : ℕ) (g : FreeGroup (Fin m)) :
    component (FreeAlgebra.gradedPart ℤ (Fin m)) 0
        (magnusHom m g : (GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m)))ˣ) = 1 :=
  FreeGroup.magnus.Sanity.component_zero (R := ℤ) g

/-- The leading coefficient of a reduced word: the expansion of
`x_{a₁} ^ e₁ ⋯ x_{a_k} ^ e_k`, consecutive generators distinct, contains the word
`X_{a₁} ⋯ X_{a_k}` with the coefficient `e₁ ⋯ e_k`.  The coefficient of a word in a
non-commutative polynomial is its coordinate in the basis of the free ring formed by the
words. -/
theorem coeff_component_prod_zpow (m : ℕ) (l : List (Fin m × ℤ))
    (hl : l.IsChain fun a b => a.1 ≠ b.1) :
    (FreeAlgebra.basisFreeMonoid ℤ (Fin m)).repr
        (component (FreeAlgebra.gradedPart ℤ (Fin m)) l.length
          (magnusHom m (l.map fun a => of a.1 ^ a.2).prod :
            (GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m)))ˣ))
        (FreeMonoid.ofList (l.map Prod.fst)) = (l.map Prod.snd).prod := by
  have h := wordCoeff_magnus_prod_zpow (R := ℤ) l hl
  rw [FreeAlgebra.wordCoeff, List.length_map] at h
  rw [eq_magnus, h, Int.cast_id]

/-- Value: in the free group on two generators, the expansion of `x_0 ^ 2 * x_1 ^ (-3)`
contains the word `X_0 X_1` with the coefficient `-6`. -/
theorem coeff_component_zpow_mul_zpow :
    (FreeAlgebra.basisFreeMonoid ℤ (Fin 2)).repr
        (component (FreeAlgebra.gradedPart ℤ (Fin 2)) 2
          (magnusHom 2 (of 0 ^ (2 : ℤ) * of 1 ^ (-3 : ℤ)) :
            (GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin 2)))ˣ))
        (FreeMonoid.ofList [0, 1]) = -6 := by
  have h := coeff_component_prod_zpow 2 [(0, 2), (1, -3)]
    (List.isChain_cons_cons.mpr ⟨by decide, List.isChain_singleton _⟩)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at h
  rw [h]
  norm_num

/-! ### Injectivity -/

/-- Magnus' theorem: the expansion is injective. -/
theorem injective (m : ℕ) : Function.Injective (magnusHom m) :=
  magnus_injective ℤ (Fin m)

/-- Non-example: the expansion of a generator is not the series `1`. -/
theorem of_ne_one (m : ℕ) (i : Fin m) : magnusHom m (of i) ≠ 1 := by
  intro h
  have h1 := component_of m i 1
  rw [h, Units.val_one, component_one] at h1
  simp only [one_ne_zero, if_false, if_true] at h1
  have h2 := congrArg (FreeAlgebra.lift ℤ fun _ : Fin m => (1 : ℤ)) h1
  rw [map_zero, FreeAlgebra.lift_ι_apply] at h2
  exact zero_ne_one h2

/-- The expansions of `x_0 * x_1` and `x_1 * x_0` differ: the variables do not commute. -/
theorem of_mul_of_ne : magnusHom 2 (of 0 * of 1) ≠ magnusHom 2 (of 1 * of 0) := by
  intro h
  have h1 := component_of_mul_of 2 0 1 2
  have h2 := component_of_mul_of 2 1 0 2
  rw [h, h2, if_neg (by decide), if_neg (by decide), if_pos rfl, if_neg (by decide),
    if_neg (by decide), if_pos rfl] at h1
  have h3 := congrArg (FreeAlgebra.lift ℤ fun i : Fin 2 =>
    (if i = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)) h1
  simp only [_root_.map_mul, FreeAlgebra.lift_ι_apply] at h3
  have h4 := congrFun (congrFun h3 0) 0
  revert h4
  simp [Matrix.mul_apply, Fin.sum_univ_two]

end FreeGroup.magnusHom.Sanity
