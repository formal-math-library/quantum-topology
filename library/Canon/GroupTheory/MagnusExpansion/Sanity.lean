import Canon.GroupTheory.MagnusExpansion
import Canon.Algebra.AugmentationIdeal
import Canon.Lemmas.GroupTheory.MagnusExpansion

/-!
# Tests for the Magnus expansion of a free group

The values of the Magnus expansion on generators, their inverses and a product of two
generators; its injectivity; the Taylor formula; Magnus' theorem, which reads off the
powers of the augmentation ideal of the group algebra from the expansion; and the leading
coefficient of a reduced word.
-/

namespace FreeGroup.magnus.Sanity

open GradedCompletion

variable {R : Type*} [CommRing R] {X : Type*}

/-! ### Values -/

/-- Value: the expansion of a generator `x` is `1 + X_x`: its term of degree zero is `1`, its
term of degree one is the variable `X_x`, and the other terms vanish. -/
theorem component_of (x : X) (d : ℕ) :
    component (FreeAlgebra.gradedPart R X) d
        (magnus R X (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      if d = 0 then 1 else if d = 1 then FreeAlgebra.ι R x else 0 :=
  component_magnus_of R X x d

/-- Value: the expansion of the inverse of a generator `x` is the alternating geometric series
`1 - X_x + X_x ^ 2 - X_x ^ 3 + ⋯`. -/
theorem component_of_inv (x : X) (d : ℕ) :
    component (FreeAlgebra.gradedPart R X) d
        (magnus R X (of x)⁻¹ : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      (-FreeAlgebra.ι R x) ^ d :=
  component_magnus_of_inv R X x d

/-- Value: the expansion of a product `x * y` of two generators is
`1 + X_x + X_y + X_x * X_y`, the sum of the subwords of the word. -/
theorem component_of_mul_of (x y : X) (d : ℕ) :
    component (FreeAlgebra.gradedPart R X) d
        (magnus R X (of x * of y) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      if d = 0 then 1 else if d = 1 then FreeAlgebra.ι R x + FreeAlgebra.ι R y
        else if d = 2 then FreeAlgebra.ι R x * FreeAlgebra.ι R y else 0 := by
  have h : ((magnus R X (of x * of y) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart R X)) =
      1 + magnusVar R X x + magnusVar R X y + magnusVar R X x * magnusVar R X y := by
    rw [_root_.map_mul, Units.val_mul, magnus_of, magnus_of, mul_add, mul_one, add_mul, one_mul,
      ← add_assoc]
  rw [h, magnusVar, magnusVar, ofHomogeneous_mul, map_add, map_add, map_add, component_one,
    component_ofHomogeneous, component_ofHomogeneous, component_ofHomogeneous]
  rcases d with _ | _ | _ | d <;> simp

/-- The expansion of every element has constant term `1`. -/
theorem component_zero (g : FreeGroup X) :
    component (FreeAlgebra.gradedPart R X) 0
        (magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 1 := by
  have h := component_zero_magnusAlg R X (MonoidAlgebra.single g 1)
  rwa [magnusAlg_single, one_smul, GroupAlgebra.aug_single, _root_.map_one] at h

/-- The term of degree one of the Magnus expansion is additive on products. -/
theorem component_one_mul (g h : FreeGroup X) :
    component (FreeAlgebra.gradedPart R X) 1
        (magnus R X (g * h) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      component (FreeAlgebra.gradedPart R X) 1
          (magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) +
        component (FreeAlgebra.gradedPart R X) 1
          (magnus R X h : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) := by
  rw [_root_.map_mul, Units.val_mul, component_mul]
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    component_zero, component_zero, one_mul, mul_one, add_comm]

/-- Value: the expansion of a power `x ^ n` of a generator, `n` any integer, contains the
variable `X_x` with the coefficient `n`: its term of degree one is `n • X_x`. -/
theorem component_one_of_zpow (x : X) (n : ℤ) :
    component (FreeAlgebra.gradedPart R X) 1
        (magnus R X (of x ^ n) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      n • FreeAlgebra.ι R x := by
  have hinv : component (FreeAlgebra.gradedPart R X) 1
      (magnus R X (of x)⁻¹ : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      -FreeAlgebra.ι R x := by
    rw [component_of_inv, pow_one]
  have hone : component (FreeAlgebra.gradedPart R X) 1
      (magnus R X (1 : FreeGroup X) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 0 := by
    have h := component_one_mul (R := R) (1 : FreeGroup X) 1
    rw [mul_one] at h
    exact left_eq_add.1 h
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, zero_smul, hone]
  | succ n ih =>
    rw [zpow_add_one, component_one_mul, ih, component_of, if_neg one_ne_zero, if_pos rfl,
      add_smul, one_smul]
  | pred n ih =>
    rw [zpow_sub_one, component_one_mul, ih, hinv, sub_smul, one_smul, sub_eq_add_neg]

/-- For a positive word `x₁ ⋯ xₙ`, the term of degree `d` of the Magnus expansion is the sum of
the subwords of length `d`, with the letters read as variables: the expansion of a positive word
is the sum of all its subwords. -/
theorem component_prod_of (l : List X) (d : ℕ) :
    component (FreeAlgebra.gradedPart R X) d
        (magnus R X (l.map of).prod : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      ((l.sublistsLen d).map fun s => (s.map (FreeAlgebra.ι R)).prod).sum := by
  induction l generalizing d with
  | nil =>
    cases d with
    | zero => simp
    | succ d => simp
  | cons a l ih =>
    cases d with
    | zero => simpa using component_zero (R := R) (List.map of (a :: l)).prod
    | succ d =>
      rw [List.map_cons, List.prod_cons, _root_.map_mul, Units.val_mul,
        component_succ_mul_of_component (component_magnus_of R X a), ih, ih,
        List.sublistsLen_succ_cons, List.map_append, List.sum_append, List.map_map,
        ← List.sum_map_mul_left]
      rfl

/-- Value: the quadratic term of the expansion of `x * x * y` is `X_x ^ 2 + 2 X_x X_y`, one
summand for each subword of length two. -/
theorem component_two_of_mul_of_mul_of (x y : X) :
    component (FreeAlgebra.gradedPart R X) 2
        (magnus R X (of x * of x * of y) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      FreeAlgebra.ι R x * FreeAlgebra.ι R x + 2 * (FreeAlgebra.ι R x * FreeAlgebra.ι R y) := by
  have h := component_prod_of (R := R) [x, x, y] 2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [← mul_assoc] at h
  rw [h]
  simp only [List.sublistsLen, List.sublistsLenAux, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero, id, Function.comp]
  rw [two_mul]
  abel

/-- Non-example: over a nontrivial ring the expansion of a generator is not `1`. -/
theorem of_ne_one [Nontrivial R] (x : X) : magnus R X (of x) ≠ 1 := by
  intro h
  have h1 := component_magnus_of R X x 1
  rw [h, Units.val_one, component_one] at h1
  simp only [one_ne_zero, if_false, if_true] at h1
  have h2 := congrArg (FreeAlgebra.lift R fun _ : X => (1 : R)) h1
  rw [map_zero, FreeAlgebra.lift_ι_apply] at h2
  exact zero_ne_one h2

/-! ### Injectivity -/

/-- The Magnus expansion is injective, over any ring of coefficients of characteristic zero. -/
theorem injective [CharZero R] : Function.Injective (magnus R X) :=
  magnus_injective R X

/-- With integer coefficients and generators `x_1, …, x_m`, the Magnus expansion is
injective. -/
theorem injective_int (m : ℕ) : Function.Injective (magnus ℤ (Fin m)) :=
  magnus_injective ℤ (Fin m)

/-- The expansions of `x * y` and `y * x` differ for two distinct generators. -/
theorem of_mul_of_ne [CharZero R] {x y : X} (hxy : x ≠ y) :
    magnus R X (of x * of y) ≠ magnus R X (of y * of x) := by
  classical
  intro h
  have h1 := magnus_injective R X h
  have h2 := congrArg (FreeGroup.lift fun z : X => if z = x then Equiv.swap (0 : Fin 3) 1
    else Equiv.swap (1 : Fin 3) 2) h1
  simp only [_root_.map_mul, lift_apply_of, if_true, if_neg hxy.symm] at h2
  revert h2
  decide

/-! ### The augmentation ideal -/

/-- The linear extension of the Magnus expansion sends the augmentation ideal of the group
algebra to the power series without constant term, and nothing else. -/
theorem mem_augmentationIdeal_iff (y : MonoidAlgebra R (FreeGroup X)) :
    y ∈ MonoidAlgebra.augmentationIdealB R (FreeGroup X) ↔
      component (FreeAlgebra.gradedPart R X) 0
        (Finsupp.linearCombination R
          (fun g => ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
            GradedCompletion (FreeAlgebra.gradedPart R X))) y.coeff) = 0 := by
  rw [linearCombination_magnus, component_zero_magnusAlg, MonoidAlgebra.mem_augmentationIdeal]
  constructor
  · intro h
    change MonoidAlgebra.lift R R (FreeGroup X) 1 y = 0 at h
    change algebraMap R (FreeAlgebra R X) (MonoidAlgebra.lift R R (FreeGroup X) 1 y) = 0
    rw [h, map_zero]
  · intro h
    exact FreeAlgebra.algebraMap_leftInverse.injective (h.trans (map_zero _).symm)

/-- Magnus' theorem: an element of the group algebra lies in the `n`-th power of the
augmentation ideal exactly when its Magnus expansion has no terms of degree less than `n`. -/
theorem mem_augmentationIdeal_pow_iff (n : ℕ) (y : MonoidAlgebra R (FreeGroup X)) :
    y ∈ MonoidAlgebra.augmentationIdealB R (FreeGroup X) ^ n ↔
      Finsupp.linearCombination R
          (fun g => ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
            GradedCompletion (FreeAlgebra.gradedPart R X))) y.coeff ∈
        degreeGE (FreeAlgebra.gradedPart R X) n := by
  rw [linearCombination_magnus, ← mem_augPow_iff_magnusAlg_mem_degreeGE,
    ← MonoidAlgebra.augmentationIdeal_pow_restrictScalars]
  rfl

/-- For an element `w` of the free group, `w - 1` lies in the `n`-th power of the augmentation
ideal exactly when the series `M(w) - 1` starts in degree `n` or later. -/
theorem single_sub_one_mem_pow_iff (n : ℕ) (w : FreeGroup X) :
    MonoidAlgebra.single w (1 : R) - 1 ∈ MonoidAlgebra.augmentationIdealB R (FreeGroup X) ^ n ↔
      ((magnus R X w : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
        GradedCompletion (FreeAlgebra.gradedPart R X)) - 1 ∈
          degreeGE (FreeAlgebra.gradedPart R X) n := by
  have h := mem_augPow_iff_magnusAlg_mem_degreeGE R X (n := n)
    (y := MonoidAlgebra.single w (1 : R) - 1)
  rw [map_sub, magnusAlg_single, one_smul, _root_.map_one,
    ← MonoidAlgebra.augmentationIdeal_pow_restrictScalars] at h
  exact h

/-- The Taylor formula: modulo the `n`-th power of the augmentation ideal, every element `y`
of the group algebra is the sum of the terms of degree less than `n` of its Magnus expansion,
with each variable `X_x` replaced by `x - 1`. -/
theorem taylor_formula (n : ℕ) (y : MonoidAlgebra R (FreeGroup X)) :
    y - ∑ d ∈ Finset.range n,
        FreeAlgebra.lift R (fun x : X => MonoidAlgebra.single (of x) (1 : R) - 1)
          (component (FreeAlgebra.gradedPart R X) d
            (Finsupp.linearCombination R
              (fun g => ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
                GradedCompletion (FreeAlgebra.gradedPart R X))) y.coeff)) ∈
      MonoidAlgebra.augmentationIdealB R (FreeGroup X) ^ n := by
  have h := truncTaylor_magnusAlg R X n y
  rw [truncTaylor, truncEval_apply, ← linearCombination_magnus] at h
  rw [← Ideal.Quotient.eq, ← h, map_sum]
  rfl

/-- On the `n`-th power of the augmentation ideal, the term of degree `n` of the Magnus
expansion inverts the map `X_{x₁} ⋯ X_{x_n} ↦ (x₁ - 1) ⋯ (x_n - 1)` modulo the next power: an
element `y` of the `n`-th power is congruent to the image of the term of degree `n` of its
expansion. -/
theorem sub_lift_component_mem_pow_succ (n : ℕ) {y : MonoidAlgebra R (FreeGroup X)}
    (hy : y ∈ MonoidAlgebra.augmentationIdealB R (FreeGroup X) ^ n) :
    y - FreeAlgebra.lift R (fun x : X => MonoidAlgebra.single (of x) (1 : R) - 1)
          (component (FreeAlgebra.gradedPart R X) n
            (Finsupp.linearCombination R
              (fun g => ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
                GradedCompletion (FreeAlgebra.gradedPart R X))) y.coeff)) ∈
      MonoidAlgebra.augmentationIdealB R (FreeGroup X) ^ (n + 1) := by
  have h := taylor_formula (n + 1) y
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at h
  · exact h
  · intro d hd
    have hy' := (mem_augmentationIdeal_pow_iff n y).mp hy
    rw [mem_degreeGE.mp hy' d (Finset.mem_range.mp hd), map_zero]

/-- The product `(x₁ - 1) ⋯ (x_n - 1)` of generators minus one has the word
`X_{x₁} ⋯ X_{x_n}` as the term of degree `n` of its expansion. -/
theorem component_prod_of_sub_one (l : List X) :
    component (FreeAlgebra.gradedPart R X) l.length
        (Finsupp.linearCombination R
          (fun g => ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
            GradedCompletion (FreeAlgebra.gradedPart R X)))
          (l.map fun x => MonoidAlgebra.single (of x) (1 : R) - 1).prod.coeff) =
      (l.map (FreeAlgebra.ι R)).prod := by
  rw [linearCombination_magnus]
  exact component_magnusAlg_prod_of_sub_one R X l

/-! ### The leading coefficient of a reduced word -/

/-- The leading coefficient of a reduced word: the expansion of
`x_{a₁} ^ e₁ ⋯ x_{a_k} ^ e_k`, consecutive generators distinct, contains the word
`X_{a₁} ⋯ X_{a_k}` with the coefficient `e₁ ⋯ e_k`. The coefficient of a word in a
non-commutative polynomial is its coordinate in the basis of the free algebra formed by the
words. -/
theorem coeff_component_prod_zpow (l : List (X × ℤ)) (hl : l.IsChain fun a b => a.1 ≠ b.1) :
    (FreeAlgebra.basisFreeMonoid R X).repr
        (component (FreeAlgebra.gradedPart R X) l.length
          (magnus R X (l.map fun a => of a.1 ^ a.2).prod :
            (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ))
        (FreeMonoid.ofList (l.map Prod.fst)) = ((l.map Prod.snd).prod : ℤ) := by
  have h := wordCoeff_magnus_prod_zpow (R := R) l hl
  rwa [FreeAlgebra.wordCoeff, List.length_map] at h

/-- Value: the expansion of `x ^ 2 * y ^ (-3)`, for distinct generators `x` and `y`, contains
the word `X_x X_y` with the coefficient `-6`. -/
theorem coeff_component_zpow_mul_zpow {x y : X} (hxy : x ≠ y) :
    (FreeAlgebra.basisFreeMonoid R X).repr
        (component (FreeAlgebra.gradedPart R X) 2
          (magnus R X (of x ^ (2 : ℤ) * of y ^ (-3 : ℤ)) :
            (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ))
        (FreeMonoid.ofList [x, y]) = -6 := by
  have h := coeff_component_prod_zpow (R := R) [(x, 2), (y, -3)]
    (List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton _⟩)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at h
  rw [h]
  norm_num

end FreeGroup.magnus.Sanity
