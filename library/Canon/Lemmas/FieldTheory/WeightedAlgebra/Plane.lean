/-
A weighted algebra for the plane.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Plane.Contraction
import Canon.Lemmas.FieldTheory.WeightedAlgebra.TranslationGhosts

/-!
# The weighted algebra of the plane

## Main definitions

* `BVTheory.planeAlgebra`: the algebra of dimension 24 with elements of degree one for the two
  coordinates of the plane.
* `BVTheory.planeGhosts`: constants and a derivation that generate the translations.

## Main results

* `BVTheory.linearConst_planeAlgebra`: the products with the elements of the coordinates.
-/

noncomputable section

namespace BVTheory

open InnerTranslations

/-- The coordinates of the elements `t - i s` and `s` of the coordinates of the plane. -/
def planeGen (i : Fin 2) (b : Fin 24) : ℤ :=
  ![(if b = 2 then 1 else 0) - if b = 5 then 1 else 0, if b = 4 then 1 else 0] i

/-- The products with these elements. -/
theorem sum_planeGen_mul (i : Fin 2) (b a : Fin 24) :
    ∑ g, (planeGen i g : ℝ) * (structConst g b a : ℝ) = linearConst i b a := by
  have h : ∑ g, planeGen i g * structConst g b a = linearConst i b a := by
    fin_cases i <;> simp [planeGen, linearConst, sub_mul]
  exact_mod_cast h

/-- The algebra of dimension 24 as a weighted algebra for the plane. -/
abbrev planeAlgebra : WeightedAlgebra 2 where
  size := 24
  degree := degree
  weight b := weight b
  mul b c a := structConst b c a
  one a := if a = 0 then 1 else 0
  gen i b := planeGen i b
  counit a := if a = 22 then 1 else 0
  degree_mul b c a h := by
    have h0 : ∀ b c, mulSign b c ≠ 0 → degree b + degree c = degree (mulIndex b c) := by
      decide +kernel
    have h := Int.cast_ne_zero.1 h
    unfold structConst at h
    split_ifs at h with ha
    · exact ha ▸ h0 b c h
    · exact absurd rfl h
  weight_mul b c a h := by
    have h0 : ∀ b c, mulSign b c ≠ 0 → weight b + weight c + 1 = weight (mulIndex b c) := by
      decide +kernel
    have h := Int.cast_ne_zero.1 h
    unfold structConst at h
    split_ifs at h with ha
    · exact_mod_cast ha ▸ h0 b c h
    · exact absurd rfl h
  mul_swap b c a := by
    rw [structConst_comm, neg_one_zpow_eq_ite]
    push_cast
    rfl
  mul_assoc b c d a := by exact_mod_cast sum_structConst_assoc b c d a
  one_mul b a := by
    have h0 : ∀ b a, structConst 0 b a = if a = b then 1 else 0 := by decide +kernel
    simp [h0]
  degree_one b h := by
    obtain rfl : b = 0 := by_contra fun h0 => h (if_neg h0)
    rfl
  weight_one b h := by
    obtain rfl : b = 0 := by_contra fun h0 => h (if_neg h0)
    simp [weight, element]
  degree_gen i b h := by
    have h0 : ∀ i b, planeGen i b ≠ 0 → degree b = 1 := by decide +kernel
    exact h0 i b (Int.cast_ne_zero.1 h)
  weight_gen i b h := by
    have h0 : ∀ i b, planeGen i b ≠ 0 → weight b = -1 := by decide +kernel
    exact_mod_cast h0 i b (Int.cast_ne_zero.1 h)
  degree_counit a h := by
    obtain rfl : a = 22 := by_contra fun h0 => h (if_neg h0)
    rfl
  weight_counit a h := by
    obtain rfl : a = 22 := by_contra fun h0 => h (if_neg h0)
    simp [weight, element]
  counit_mul a c := by
    have h0 : ∀ a c, ∑ b, structConst b a 22 * structConst b c 22 = if a = c then 1 else 0 := by
      decide +kernel
    have := h0 a c
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact_mod_cast this
  exists_contraction ξ hξ := by
    obtain ⟨K, hK⟩ := exists_contraction hξ
    refine ⟨K, fun v a => ?_⟩
    simp only [sum_planeGen_mul, ← constMap_apply]
    have e (v : Fin 24 → ℝ) : (∑ i, ξ i • constMap (linearConst i) v) =
        fun a => ∑ i, ξ i * constMap (linearConst i) v a :=
      funext fun a => Finset.sum_apply a _ _
    have h := congrFun (hK v) a
    rwa [Pi.add_apply, e, e] at h

/-- **The products with the elements of the coordinates.** -/
theorem linearConst_planeAlgebra (i : Fin 2) (b a : Fin 24) :
    planeAlgebra.linearConst i b a = linearConst i b a :=
  sum_planeGen_mul i b a

/-- The sum over the components of a value of the derivation that takes `s` to one. -/
theorem sum_contractionConst_mul (b : Fin 24) (f : Fin 24 → ℤ) :
    ∑ e, contractionConst 0 b e * f e = contractionSign 0 b * f (contractionIndex 0 b) := by
  simpa [contractionSum, mul_comm] using sum_mul_contractionConst 0 b f

/-- **The product rule** for this derivation. -/
theorem contractionConst_mul (b c a : Fin 24) :
    ∑ e, structConst b c e * contractionConst 0 e a =
      ∑ e, contractionConst 0 b e * structConst e c a +
        (if Even (degree b) then 1 else -1) * ∑ e, contractionConst 0 c e * structConst b e a := by
  have h : ∀ b c,
      let p := mulSign b c * contractionSign 0 (mulIndex b c)
      let q := contractionSign 0 b * mulSign (contractionIndex 0 b) c
      let r := (if Even (degree b) then 1 else -1) *
        (contractionSign 0 c * mulSign b (contractionIndex 0 c))
      let P := contractionIndex 0 (mulIndex b c)
      let Q := mulIndex (contractionIndex 0 b) c
      let R := mulIndex b (contractionIndex 0 c)
      p = q + r ∧ (p = 0 ∨ q = 0 ∨ P = Q) ∧ (p = 0 ∨ r = 0 ∨ P = R) ∧ (q = 0 ∨ r = 0 ∨ Q = R) := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := h b c
  rw [sum_structConst, sum_contractionConst_mul, sum_contractionConst_mul, contractionConst,
    structConst, structConst]
  generalize contractionIndex 0 (mulIndex b c) = P at *
  generalize mulIndex (contractionIndex 0 b) c = Q at *
  generalize mulIndex b (contractionIndex 0 c) = R at *
  simp only [mul_ite_zero]
  generalize mulSign b c * contractionSign 0 (mulIndex b c) = x at *
  generalize contractionSign 0 b * mulSign (contractionIndex 0 b) c = y at *
  generalize (if Even (degree b) then 1 else -1 : ℤ) *
    (contractionSign 0 c * mulSign b (contractionIndex 0 c)) = z at *
  clear h
  grind

/-- The constants `1` and `i` and the derivation that takes `s` to one generate the translations. -/
def planeGhosts : planeAlgebra.TranslationGhosts where
  ghost i a := if a = i.castLE (by norm_num) then 1 else 0
  der i b a := ((if i = 1 then contractionConst 0 b a else 0 : ℤ) : ℝ)
  degree_ghost i a h := by
    have h0 : ∀ i : Fin 2, degree (i.castLE (by norm_num)) = 0 := by decide +kernel
    obtain rfl : a = i.castLE (by norm_num) := by_contra fun h' => h (if_neg h')
    exact h0 i
  weight_ghost i a h := by
    have h0 : ∀ i : Fin 2, weight (i.castLE (by norm_num)) = -1 := by decide +kernel
    obtain rfl : a = i.castLE (by norm_num) := by_contra fun h' => h (if_neg h')
    exact (congrArg (Int.cast (R := ℝ)) (h0 i)).trans (by norm_num)
  degree_der i b a h := by
    have h0 : ∀ (i : Fin 2) b a, (if i = 1 then contractionConst 0 b a else 0) ≠ 0 →
        degree a + 1 = degree b := by decide +kernel
    exact h0 i b a (Int.cast_ne_zero.1 h)
  weight_der i b a h := by
    have h0 : ∀ (i : Fin 2) b a, (if i = 1 then contractionConst 0 b a else 0) ≠ 0 →
        weight a = weight b := by decide +kernel
    exact congrArg Int.cast (h0 i b a (Int.cast_ne_zero.1 h))
  der_mul i b c a := by
    rw [WeightedAlgebra.parity, neg_one_zpow_eq_ite]
    by_cases hi : i = 1
    · simp only [hi, if_true]
      exact_mod_cast contractionConst_mul b c a
    · simp [hi]
  der_ghost i j a := by
    have h0 : ∀ (i : Fin 2) a, contractionConst 0 (i.castLE (by norm_num)) a = 0 := by
      decide +kernel
    simp [h0]
  der_der i j b a := by
    have h0 : ∀ b a, contractionSign 0 b * contractionConst 0 (contractionIndex 0 b) a = 0 := by
      decide +kernel
    have h1 : ∑ e, contractionConst 0 b e * contractionConst 0 e a = 0 :=
      (sum_contractionConst_mul b fun e => contractionConst 0 e a).trans (h0 b a)
    by_cases hi : i = 1
    · by_cases hj : j = 1
      · simp only [hi, hj, if_true]
        exact_mod_cast (congrArg₂ (· + ·) h1 h1).trans (add_zero 0)
      · simp [hj]
    · simp [hi]
  ghost_add_der i j a := by
    have h0 : ∀ (i j : Fin 2) (a : Fin 24),
        (if j = 0 then if a = i.castLE (by norm_num) then 1 else 0 else 0) +
          ∑ b, planeGen j b * (if i = 1 then contractionConst 0 b a else 0) =
            if i = j then if a = 0 then 1 else 0 else 0 := by decide +kernel
    show (if j = 0 then if a = i.castLE (by norm_num) then (1 : ℝ) else 0 else 0) +
      ∑ b, (planeGen j b : ℝ) * ((if i = 1 then contractionConst 0 b a else 0 : ℤ) : ℝ) =
        if i = j then if a = 0 then 1 else 0 else 0
    exact_mod_cast h0 i j a

end BVTheory
