import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The presentation of `SL_2` over a field

Let `k` be a field, `H` a group, `x, y : k → H` homomorphisms from the additive group and
`h : kˣ → H` a homomorphism. Put `n(u) = x(u) y(-1/u) x(u)`. If `h(u) x(a) h(u)⁻¹ = x(u² a)`,
`n(u) = h(u) n(1)`, `n(1) x(a) n(1)⁻¹ = y(-a)` and `n(1) h(u) n(1)⁻¹ = h(1/u)`, then there is
exactly one homomorphism `SL_2(k) → H` that sends the elementary matrices to `x(a)` and `y(a)` and
the diagonal matrices to `h(u)`.
-/

open Matrix MatrixGroups

namespace ComplementaryLemmas.SL2Presentation

variable {k : Type*} [Field k]

/-- The matrix with the given entries. -/
def mat (a b c d : k) (h : a * d - b * c = 1) : SL(2, k) :=
  ⟨!![a, b; c, d], (det_fin_two_of _ _ _ _).trans h⟩

/-- The product of two matrices, by entries. -/
lemma mat_mul {a b c d a' b' c' d' : k} {h : a * d - b * c = 1} {h' : a' * d' - b' * c' = 1} :
    mat a b c d h * mat a' b' c' d' h' = mat (a * a' + b * c') (a * b' + b * d') (c * a' + d * c')
      (c * b' + d * d') (by linear_combination h * (a' * d' - b' * c') + h') :=
  Subtype.ext (Matrix.mul_fin_two _ _ _ _ _ _ _ _)

/-- Matrices with the same entries are equal. -/
lemma mat_congr {a b c d a' b' c' d' : k} {h : a * d - b * c = 1} {h' : a' * d' - b' * c' = 1}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    mat a b c d h = mat a' b' c' d' h' := by
  subst ha hb hc hd
  rfl

/-- The upper triangular elementary matrices, a homomorphism from the additive group. -/
def upper : Multiplicative k →* SL(2, k) where
  toFun a := mat 1 a.toAdd 0 1 (by simp)
  map_one' := Subtype.ext one_fin_two.symm
  map_mul' a b := (mat_congr (by simp) (by simp [add_comm]) (by simp) (by simp)).trans
    mat_mul.symm

/-- The lower triangular elementary matrices, a homomorphism from the additive group. -/
def lower : Multiplicative k →* SL(2, k) where
  toFun a := mat 1 0 a.toAdd 1 (by simp)
  map_one' := Subtype.ext one_fin_two.symm
  map_mul' a b := (mat_congr (by simp) (by simp) (by simp) (by simp)).trans
    mat_mul.symm

/-- The diagonal matrices with entries `u` and `1/u`. -/
def diag : kˣ →* SL(2, k) where
  toFun u := mat u 0 0 (u : k)⁻¹ (by simp)
  map_one' := Subtype.ext (by simp [one_fin_two, mat])
  map_mul' a b := (mat_congr (by simp) (by simp) (by simp) (by simp [mul_comm])).trans
    mat_mul.symm

/-- The entries of an upper triangular elementary matrix. -/
lemma upper_ofAdd (a : k) : upper (.ofAdd a) = mat 1 a 0 1 (by simp) :=
  rfl

/-- The entries of a lower triangular elementary matrix. -/
lemma lower_ofAdd (a : k) : lower (.ofAdd a) = mat 1 0 a 1 (by simp) :=
  rfl

/-- The entries of a diagonal matrix. -/
lemma diag_apply (u : kˣ) : diag u = mat (u : k) 0 0 (u : k)⁻¹ (by simp) :=
  rfl

variable {H : Type*} [Group H] (x y : Multiplicative k →* H) (h : kˣ →* H)

/-- The element `n(u) = x(u) y(-1/u) x(u)`. -/
def weyl (u : kˣ) : H :=
  x (.ofAdd (u : k)) * y (.ofAdd (-(u : k)⁻¹)) * x (.ofAdd (u : k))

/-- The relations of `SL_2(k)` between its elementary and diagonal matrices. -/
structure Relations : Prop where
  diag_conj (u : kˣ) (a : k) : h u * x (.ofAdd a) * (h u)⁻¹ = x (.ofAdd ((u : k) ^ 2 * a))
  weyl_eq (u : kˣ) : weyl x y u = h u * weyl x y 1
  weyl_conj (a : k) : weyl x y 1 * x (.ofAdd a) * (weyl x y 1)⁻¹ = y (.ofAdd (-a))
  weyl_diag (u : kˣ) : weyl x y 1 * h u * (weyl x y 1)⁻¹ = h u⁻¹

/-- The matrix of `n(u)`. -/
lemma weyl_upper_lower (u : kˣ) :
    weyl upper lower u = mat 0 (u : k) (-(u : k)⁻¹) 0 (by simp) := by
  rw [weyl, upper_ofAdd, lower_ofAdd, mat_mul, mat_mul]
  exact mat_congr (by simp) (by simp) (by simp) (by simp)

/-- The elementary and diagonal matrices of `SL_2(k)` satisfy the relations. -/
theorem relations_self : Relations (k := k) upper lower diag where
  diag_conj u a := by
    rw [mul_inv_eq_iff_eq_mul, upper_ofAdd, upper_ofAdd, diag_apply, mat_mul, mat_mul]
    exact mat_congr (by simp) (by simp; field_simp) (by simp) (by simp)
  weyl_eq u := by
    rw [weyl_upper_lower, weyl_upper_lower, diag_apply, mat_mul]
    exact mat_congr (by simp) (by simp) (by simp) (by simp)
  weyl_conj a := by
    rw [mul_inv_eq_iff_eq_mul, weyl_upper_lower, upper_ofAdd, lower_ofAdd, mat_mul, mat_mul]
    exact mat_congr (by simp) (by simp) (by simp) (by simp)
  weyl_diag u := by
    rw [mul_inv_eq_iff_eq_mul, weyl_upper_lower, diag_apply, diag_apply, mat_mul, mat_mul]
    exact mat_congr (by simp) (by simp) (by simp) (by simp)

/-- The homomorphism `h`, extended to `k` by `h(0) = 1`. -/
noncomputable def torus (a : k) : H :=
  open scoped Classical in if ha : a = 0 then 1 else h (Units.mk0 a ha)

variable {x y h}

/-- The extension of `h` on units. -/
lemma torus_coe (u : kˣ) : torus h (u : k) = h u := by
  rw [torus, dif_neg u.ne_zero, Units.mk0_val]

/-- The extension of `h` is multiplicative away from zero. -/
lemma torus_mul {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) : torus h (a * b) = torus h a * torus h b := by
  have h1 := torus_coe (h := h) (Units.mk0 a ha * Units.mk0 b hb)
  rwa [map_mul, ← torus_coe, ← torus_coe] at h1

/-- The extension of `h` at `1`. -/
lemma torus_one : torus h (1 : k) = 1 :=
  (torus_coe 1).trans (map_one h)

namespace Relations

variable (R : Relations x y h)

include R

/-- `h(a) x(t) = x(a² t) h(a)`. -/
lemma torus_mul_x {a : k} (ha : a ≠ 0) (t : k) :
    torus h a * x (.ofAdd t) = x (.ofAdd (a ^ 2 * t)) * torus h a := by
  have h1 := R.diag_conj (Units.mk0 a ha) t
  rwa [mul_inv_eq_iff_eq_mul, ← torus_coe] at h1

/-- `n(1) h(a) = h(1/a) n(1)`. -/
lemma weyl_mul_torus {a : k} (ha : a ≠ 0) :
    weyl x y 1 * torus h a = torus h a⁻¹ * weyl x y 1 := by
  have h1 := R.weyl_diag (Units.mk0 a ha)
  rw [mul_inv_eq_iff_eq_mul, ← torus_coe, ← torus_coe] at h1
  simpa using h1

/-- `n(1)² = h(-1)`. -/
lemma weyl_mul_weyl : weyl x y 1 * weyl x y 1 = torus h (-1) := by
  have h1 : weyl x y (-1) = (weyl x y 1)⁻¹ := by
    simp [weyl, mul_assoc, ofAdd_neg]
  have h2 := R.weyl_eq (-1)
  rw [h1, ← torus_coe, Units.val_neg, Units.val_one] at h2
  have h3 : torus h (-1 : k) * torus h (-1 : k) = 1 := by
    rw [← torus_mul (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 one_ne_zero), neg_mul_neg, one_mul,
      torus_one]
  rw [inv_eq_iff_mul_eq_one, ← mul_assoc, R.weyl_mul_torus (neg_ne_zero.2 one_ne_zero), inv_neg_one,
    mul_assoc] at h2
  exact mul_left_cancel (h2.trans h3.symm)

/-- `n(1) x(t) = x(-1/t) h(1/t) n(1) x(-1/t) n(1)`. -/
lemma weyl_mul_x {t : k} (ht : t ≠ 0) :
    weyl x y 1 * x (.ofAdd t) = x (.ofAdd (-t⁻¹)) * torus h t⁻¹ * weyl x y 1 *
      x (.ofAdd (-t⁻¹)) * weyl x y 1 := by
  have h1 := R.weyl_eq (Units.mk0 t ht)⁻¹
  have h2 := R.weyl_conj t
  rw [mul_inv_eq_iff_eq_mul] at h2
  rw [h2, mul_left_inj, mul_assoc (x _) _ (weyl x y 1)]
  rw [← torus_coe, weyl, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv] at h1
  rw [← h1, show x (.ofAdd (-t⁻¹)) = (x (.ofAdd t⁻¹))⁻¹ by rw [ofAdd_neg, map_inv]]
  group

end Relations

variable (x y h) in
/-- The value of the homomorphism on a matrix with given entries, by the cell that it lies in. -/
noncomputable def cell (a b c d : k) : H :=
  open scoped Classical in if c = 0 then torus h a * x (.ofAdd (b / a)) else
    x (.ofAdd (a / c)) * torus h (-c⁻¹) * weyl x y 1 * x (.ofAdd (d / c))

/-- The value on an upper triangular matrix. -/
lemma cell_zero (a b d : k) : cell x y h a b 0 d = torus h a * x (.ofAdd (b / a)) :=
  if_pos rfl

/-- The value on a matrix that is not upper triangular. -/
lemma cell_of_ne {c : k} (hc : c ≠ 0) (a b d : k) : cell x y h a b c d =
    x (.ofAdd (a / c)) * torus h (-c⁻¹) * weyl x y 1 * x (.ofAdd (d / c)) :=
  if_neg hc

/-- The homomorphism `x` turns sums into products. -/
lemma map_add' (a b : k) : x (.ofAdd (a + b)) = x (.ofAdd a) * x (.ofAdd b) :=
  map_mul x (.ofAdd a) (.ofAdd b)

namespace Relations

variable (R : Relations x y h)

include R

/-- The values on cells are compatible with multiplication by upper triangular matrices. -/
lemma cell_upper_mul (t a b c d : k) (hd : a * d - b * c = 1) :
    cell x y h (a + t * c) (b + t * d) c d = x (.ofAdd t) * cell x y h a b c d := by
  by_cases hc : c = 0
  · subst hc
    have had : a * d = 1 := by simpa using hd
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one had
    rw [cell_zero, cell_zero, mul_zero, add_zero, ← mul_assoc]
    have h1 := R.torus_mul_x ha (t / a ^ 2)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 ha)] at h1
    rw [← h1, mul_assoc, ← map_add']
    congr 3
    rw [eq_div_of_mul_eq ha ((mul_comm _ _).trans had)]
    field_simp
    ring
  · rw [cell_of_ne hc, cell_of_ne hc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_add']
    congr 5
    field_simp
    ring

/-- The values on cells are compatible with multiplication by diagonal matrices. -/
lemma cell_diag_mul (u a b c d : k) (hu : u ≠ 0) (hd : a * d - b * c = 1) :
    cell x y h (u * a) (u * b) (u⁻¹ * c) (u⁻¹ * d) = torus h u * cell x y h a b c d := by
  by_cases hc : c = 0
  · subst hc
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one (b := d) (by simpa using hd)
    rw [mul_zero, cell_zero, cell_zero, ← mul_assoc, torus_mul hu ha, mul_div_mul_left _ _ hu]
  · have hc' : u⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero hu) hc
    rw [cell_of_ne hc', cell_of_ne hc, ← mul_assoc, ← mul_assoc, ← mul_assoc, R.torus_mul_x hu,
      mul_assoc (x _) (torus h u), ← torus_mul hu (neg_ne_zero.2 (inv_ne_zero hc)),
      mul_div_mul_left _ _ (inv_ne_zero hu)]
    congr 4
    · congr 2
      field_simp
    · field_simp

/-- `n(1) h(-1/c) n(1) = h(c)`. -/
lemma weyl_torus_weyl {c : k} (hc : c ≠ 0) :
    weyl x y 1 * torus h (-c⁻¹) * weyl x y 1 = torus h c := by
  have hc' : -c⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
  rw [R.weyl_mul_torus hc', mul_assoc, R.weyl_mul_weyl,
    ← torus_mul (inv_ne_zero hc') (neg_ne_zero.2 one_ne_zero)]
  simp

/-- The values on cells are compatible with multiplication by `n(1)`. -/
lemma cell_weyl_mul (a b c d : k) (hd : a * d - b * c = 1) :
    cell x y h c d (-a) (-b) = weyl x y 1 * cell x y h a b c d := by
  by_cases hc : c = 0
  · subst hc
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one (b := d) (by simpa using hd)
    rw [cell_of_ne (neg_ne_zero.2 ha), cell_zero, ← mul_assoc, R.weyl_mul_torus ha, zero_div,
      ofAdd_zero, map_one, one_mul, neg_div_neg_eq, inv_neg, neg_neg]
  · by_cases ha : a = 0
    · subst ha
      rw [neg_zero, cell_zero, cell_of_ne hc, zero_div, ofAdd_zero, map_one, one_mul, ← mul_assoc,
        ← mul_assoc, R.weyl_torus_weyl hc]
    · have h1 : x (.ofAdd (-(a / c)⁻¹)) * torus h c = torus h c * x (.ofAdd (-(a * c)⁻¹)) := by
        rw [R.torus_mul_x hc]
        congr 3
        field_simp
      calc cell x y h c d (-a) (-b)
        _ = x (.ofAdd (-(a / c)⁻¹)) * torus h ((a / c)⁻¹ * c⁻¹) * weyl x y 1 *
            x (.ofAdd (-(a * c)⁻¹ + d / c)) := by
          rw [cell_of_ne (neg_ne_zero.2 ha)]
          congr 4
          · congr 2
            field_simp
          · field_simp
          · field_simp
            linear_combination -hd
        _ = x (.ofAdd (-(a / c)⁻¹)) * torus h (a / c)⁻¹ * (torus h c⁻¹ * weyl x y 1) *
            x (.ofAdd (-(a * c)⁻¹)) * x (.ofAdd (d / c)) := by
          rw [torus_mul (inv_ne_zero (div_ne_zero ha hc)) (inv_ne_zero hc), map_add']
          simp only [mul_assoc]
        _ = x (.ofAdd (-(a / c)⁻¹)) * torus h (a / c)⁻¹ * weyl x y 1 *
            (x (.ofAdd (-(a / c)⁻¹)) * torus h c) * x (.ofAdd (d / c)) := by
          rw [← R.weyl_mul_torus hc, h1]
          simp only [mul_assoc]
        _ = weyl x y 1 * cell x y h a b c d := by
          rw [cell_of_ne hc, ← R.weyl_torus_weyl hc]
          simp only [← mul_assoc]
          rw [R.weyl_mul_x (div_ne_zero ha hc)]

end Relations

/-- The group `SL_2(k)` is generated by its upper triangular elementary matrices, its diagonal
matrices and `n(1)`. -/
theorem mem_of_generators (S : Submonoid SL(2, k)) (hu : ∀ t, upper t ∈ S) (hd : ∀ u, diag u ∈ S)
    (hw : weyl upper lower 1 ∈ S) (g : SL(2, k)) : g ∈ S := by
  induction g using SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    change mat a b c d hdet ∈ S
    by_cases hc : c = 0
    · subst hc
      have had : a * d = 1 := by simpa using hdet
      have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one had
      have e : diag (Units.mk0 a ha) * upper (.ofAdd (b / a)) = mat a b 0 d hdet := by
        rw [diag_apply, upper_ofAdd, mat_mul]
        refine mat_congr (by simp) ?_ (by simp) ?_
        · simp [mul_div_cancel₀ _ ha]
        · simpa using inv_eq_of_mul_eq_one_right had
      exact e ▸ S.mul_mem (hd _) (hu _)
    · have e : upper (.ofAdd (a / c)) * diag (Units.mk0 (-c⁻¹) (neg_ne_zero.2 (inv_ne_zero hc))) *
          weyl upper lower 1 * upper (.ofAdd (d / c)) = mat a b c d hdet := by
        rw [weyl_upper_lower, diag_apply, upper_ofAdd, upper_ofAdd, mat_mul, mat_mul, mat_mul]
        refine mat_congr ?_ ?_ ?_ ?_
        · simp [div_mul_cancel₀ _ hc]
        · simp
          field_simp
          linear_combination hdet
        · simp
        · simp [mul_div_cancel₀ _ hc]
      exact e ▸ S.mul_mem (S.mul_mem (S.mul_mem (hu _) (hd _)) hw) (hu _)

variable (x y h) in
/-- The value of the homomorphism on a matrix. -/
noncomputable def value (g : SL(2, k)) : H :=
  cell x y h (g 0 0) (g 0 1) (g 1 0) (g 1 1)

/-- The value on a matrix with given entries. -/
lemma value_mat (a b c d : k) (hd : a * d - b * c = 1) :
    value x y h (mat a b c d hd) = cell x y h a b c d :=
  rfl

/-- The value on the identity matrix. -/
lemma value_one : value x y h (1 : SL(2, k)) = 1 := by
  simp [value, cell_zero, torus_one]

/-- The matrices `g` for which the value of `g g'` is the product of the values. -/
noncomputable def multipliers (x y : Multiplicative k →* H) (h : kˣ →* H) :
    Submonoid SL(2, k) where
  carrier := {g | ∀ g', value x y h (g * g') = value x y h g * value x y h g'}
  one_mem' g' := by rw [value_one, one_mul, one_mul]
  mul_mem' {a b} ha hb g' := by rw [mul_assoc, ha, hb, ha, mul_assoc]

namespace Relations

variable (R : Relations x y h)

include R

/-- The value on a product with an upper triangular elementary matrix. -/
lemma value_upper_mul (t : k) (g : SL(2, k)) :
    value x y h (upper (.ofAdd t) * g) = x (.ofAdd t) * value x y h g := by
  induction g using SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    change value x y h (_ * mat a b c d hdet) = _ * value x y h (mat a b c d hdet)
    rw [upper_ofAdd, mat_mul, value_mat, value_mat, ← R.cell_upper_mul t a b c d hdet]
    simp

/-- The value on a product with a diagonal matrix. -/
lemma value_diag_mul (u : kˣ) (g : SL(2, k)) :
    value x y h (diag u * g) = h u * value x y h g := by
  induction g using SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    change value x y h (_ * mat a b c d hdet) = _ * value x y h (mat a b c d hdet)
    rw [diag_apply, mat_mul, value_mat, value_mat, ← torus_coe,
      ← R.cell_diag_mul (u : k) a b c d u.ne_zero hdet]
    simp

/-- The value on a product with `n(1)`. -/
lemma value_weyl_mul (g : SL(2, k)) :
    value x y h (weyl upper lower 1 * g) = weyl x y 1 * value x y h g := by
  induction g using SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    change value x y h (_ * mat a b c d hdet) = _ * value x y h (mat a b c d hdet)
    rw [weyl_upper_lower, mat_mul, value_mat, value_mat, ← R.cell_weyl_mul a b c d hdet]
    simp

/-- The value on an upper triangular elementary matrix. -/
lemma value_upper (t : k) : value x y h (upper (.ofAdd t)) = x (.ofAdd t) := by
  have h1 := R.value_upper_mul t 1
  rwa [value_one, mul_one, mul_one] at h1

/-- The value on a diagonal matrix. -/
lemma value_diag (u : kˣ) : value x y h (diag u) = h u := by
  have h1 := R.value_diag_mul u 1
  rwa [value_one, mul_one, mul_one] at h1

/-- The value on `n(1)`. -/
lemma value_weyl : value x y h (weyl upper lower 1) = weyl x y 1 := by
  have h1 := R.value_weyl_mul 1
  rwa [value_one, mul_one, mul_one] at h1

/-- The homomorphism from `SL_2(k)` that the relations give. -/
noncomputable def toHom : SL(2, k) →* H where
  toFun := value x y h
  map_one' := value_one
  map_mul' g := mem_of_generators (multipliers x y h)
    (fun t g' => (R.value_upper_mul t.toAdd g').trans
      (congrArg (· * _) (R.value_upper t.toAdd).symm))
    (fun u g' => (R.value_diag_mul u g').trans (congrArg (· * _) (R.value_diag u).symm))
    (fun g' => (R.value_weyl_mul g').trans (congrArg (· * _) R.value_weyl.symm)) g

/-- The homomorphism sends the lower triangular elementary matrices to `y`. -/
lemma toHom_lower (t : k) : R.toHom (lower (.ofAdd t)) = y (.ofAdd t) := by
  have h1 := congrArg R.toHom ((relations_self (k := k)).weyl_conj (-t))
  have h2 := R.weyl_conj (-t)
  rw [neg_neg] at h1 h2
  rw [← h1, map_mul, map_mul, map_inv, ← h2]
  exact congrArg₂ (fun a b => a * b * a⁻¹) R.value_weyl (R.value_upper (-t))

/-- The presentation of `SL_2(k)`: exactly one homomorphism has the given values. -/
theorem existsUnique_hom :
    ∃! f : SL(2, k) →* H, f.comp upper = x ∧ f.comp lower = y ∧ f.comp diag = h := by
  refine ⟨R.toHom, ⟨MonoidHom.ext fun t => R.value_upper t.toAdd,
    MonoidHom.ext fun t => R.toHom_lower t.toAdd, MonoidHom.ext R.value_diag⟩, ?_⟩
  rintro f ⟨hx, hy, hh⟩
  refine MonoidHom.ext (mem_of_generators (f.eqLocusM R.toHom) (fun t => ?_) (fun u => ?_) ?_)
  · exact (DFunLike.congr_fun hx t).trans (R.value_upper t.toAdd).symm
  · exact (DFunLike.congr_fun hh u).trans (R.value_diag u).symm
  · refine Eq.trans ?_ R.value_weyl.symm
    rw [weyl, map_mul, map_mul, weyl, ← hx, ← hy]
    rfl

end Relations

end ComplementaryLemmas.SL2Presentation
