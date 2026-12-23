/-
Riley's representation of the group of the figure-eight knot is faithful.
-/
import Canon.Lemmas.APolynomial.Examples
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Riley's representation is faithful

The representation `a ↦ (1, 1; 0, 1)`, `b ↦ (1, 0; -ω, 1)` of the group of the figure-eight knot
over the Eisenstein integers is injective, also after the passage to `PSL₂`.

The proof uses the Farey complex of the Eisenstein integers: its vertices are the primitive pairs
`(p, q)` up to units, its edges the pairs of them with unit determinant, its triangles the
triples of neighbours.  The cosets of the peripheral subgroup, with the translates of the four
elements `rep` as neighbours, form a complex over it, and `norm q` is a height on it: the
neighbours of a vertex that are lower than it are connected by triangles, and so are two
neighbours of the same height with a lower one.  Hence a coset is determined by its vertex, and
only the peripheral subgroup fixes `(1, 0)`, on which the representation is clearly injective.

## Main results

* `FigureEightPresentation.Faithful.eq_one_of_eq_one_or_eq_neg_one`: only the unit element of the
  group has the image `1` or `-1`.
-/

open Matrix
open scoped MatrixGroups QuadraticAlgebra

namespace FigureEightPresentation.Faithful

/-- The Eisenstein integers `r + s ω`, `ω² = -1 - ω`. -/
abbrev EInt : Type := QuadraticAlgebra ℤ (-1) (-1)

/-- The norm `r² - r s + s²`. -/
def nrm (x : EInt) : ℤ := x.re ^ 2 - x.re * x.im + x.im ^ 2

/-- The conjugate `(r - s) - s ω`. -/
def conj (x : EInt) : EInt := ⟨x.re - x.im, -x.im⟩

/-- The norm is multiplicative. -/
theorem nrm_mul (x y : EInt) : nrm (x * y) = nrm x * nrm y := by
  simp [nrm]; ring

/-- The norm is not negative. -/
theorem nrm_nonneg (x : EInt) : 0 ≤ nrm x := by
  unfold nrm; nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

/-- Only zero has norm zero. -/
theorem eq_zero_of_nrm {x : EInt} (h : nrm x = 0) : x = 0 := by
  unfold nrm at h
  have hi : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
  have hr : x.re = 0 := by rw [hi] at h; nlinarith
  exact QuadraticAlgebra.ext hr hi

/-- A number times its conjugate is its norm. -/
theorem mul_conj (x : EInt) : x * conj x = ⟨nrm x, 0⟩ := by
  ext <;> simp [nrm, conj] <;> ring

/-- A number of norm one times its conjugate is one. -/
theorem mul_conj_of_nrm {x : EInt} (h : nrm x = 1) : x * conj x = 1 := by
  rw [mul_conj, h]; rfl

/-- The conjugate has the same norm. -/
theorem nrm_conj (x : EInt) : nrm (conj x) = nrm x := by
  simp [nrm, conj]; ring

/-- Minus a number has the same norm. -/
theorem nrm_neg (x : EInt) : nrm (-x) = nrm x := by
  simp [nrm]

/-- The numbers of norm one. -/
def units : List EInt := [⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩]

/-- A number of norm at most three has small coordinates. -/
theorem bounds_of_nrm_le {x : EInt} (h : nrm x ≤ 3) :
    x.re ∈ Finset.Icc (-2 : ℤ) 2 ∧ x.im ∈ Finset.Icc (-2 : ℤ) 2 := by
  unfold nrm at h
  simp only [Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg (2 * x.im - x.re), sq_nonneg x.re,
      sq_nonneg x.im]

/-- The numbers of norm one are the six units. -/
theorem mem_units {x : EInt} (h : nrm x = 1) : x ∈ units := by
  obtain ⟨hr, hi⟩ := bounds_of_nrm_le (x := x) (by omega)
  obtain ⟨r, i⟩ := x
  simp only [Finset.mem_Icc] at hr hi
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hi1, hi2⟩ := hi
  interval_cases r <;> interval_cases i <;> first | decide | simp [nrm] at h

/-- A number of norm at most three is zero, a unit, or the sum of two neighbouring units. -/
theorem cases_of_nrm_le {x : EInt} (h : nrm x ≤ 3) :
    x = 0 ∨ nrm x = 1 ∨
      ∃ e₁ e₂, nrm e₁ = 1 ∧ nrm e₂ = 1 ∧ nrm (e₁ - e₂) = 1 ∧ nrm x = 3 ∧ x = e₁ + e₂ := by
  obtain ⟨hr, hi⟩ := bounds_of_nrm_le h
  have key : ∀ r ∈ Finset.Icc (-2 : ℤ) 2, ∀ i ∈ Finset.Icc (-2 : ℤ) 2,
      3 < nrm ⟨r, i⟩ ∨ (⟨r, i⟩ : EInt) = 0 ∨ nrm ⟨r, i⟩ = 1 ∨
        ∃ e₁ ∈ units, ∃ e₂ ∈ units, nrm (e₁ - e₂) = 1 ∧ nrm ⟨r, i⟩ = 3 ∧
          (⟨r, i⟩ : EInt) = e₁ + e₂ := by decide +kernel
  rcases key _ hr _ hi with h' | h' | h' | ⟨e₁, he₁, e₂, he₂, hd, h3, he⟩
  · exact absurd h' (not_lt.2 h)
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · have hu : ∀ e ∈ units, nrm e = 1 := by decide
    exact Or.inr (Or.inr ⟨e₁, e₂, hu _ he₁, hu _ he₂, hd, h3, he⟩)

/-! ### The representation and the peripheral subgroup -/

/-- The image of the meridian. -/
def matA : SL(2, EInt) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The image of the second generator. -/
def matB : SL(2, EInt) := ⟨!![1, 0; ⟨0, -1⟩, 1], by simp [Matrix.det_fin_two]⟩

/-- The entries of `matA`. -/
theorem coe_matA : (matA : Matrix (Fin 2) (Fin 2) EInt) = !![1, 1; 0, 1] := rfl

/-- The entries of `matB`. -/
theorem coe_matB : (matB : Matrix (Fin 2) (Fin 2) EInt) = !![1, 0; ⟨0, -1⟩, 1] := rfl

/-- Riley's representation over the Eisenstein integers. -/
def hom : Grp →* SL(2, EInt) := lift matA matB (by decide +kernel)

/-- The element of the peripheral subgroup with the given exponents. -/
def shift (n m : ℤ) : Grp := a ^ n * longitude ^ m

/-- Exponents add. -/
theorem shift_add (n m n' m' : ℤ) : shift n m * shift n' m' = shift (n + n') (m + m') := by
  have h : Commute (longitude ^ m) (a ^ n') := commute_longitude.zpow_zpow m n'
  simp only [shift, _root_.zpow_add]
  rw [mul_assoc (a ^ n), ← mul_assoc (longitude ^ m), h.eq]
  group

/-- No exponents give the unit element. -/
theorem shift_zero : shift 0 0 = 1 := by simp [shift]

/-- Inverse exponents give the inverse element. -/
theorem shift_inv (n m : ℤ) : (shift n m)⁻¹ = shift (-n) (-m) :=
  inv_eq_of_mul_eq_one_right (by rw [shift_add, add_neg_cancel, add_neg_cancel, shift_zero])

/-- The peripheral subgroup. -/
def peripheral : Subgroup Grp where
  carrier := {g | ∃ n m, g = shift n m}
  one_mem' := ⟨0, 0, shift_zero.symm⟩
  mul_mem' := by rintro _ _ ⟨n, m, rfl⟩ ⟨n', m', rfl⟩; exact ⟨_, _, shift_add n m n' m'⟩
  inv_mem' := by rintro _ ⟨n, m, rfl⟩; exact ⟨_, _, shift_inv n m⟩

/-- The cosets of the peripheral subgroup. -/
abbrev Coset : Type := Grp ⧸ peripheral

/-- The translation of the plane by the peripheral element with exponents `n`, `m`. -/
def translation (n m : ℤ) : EInt := ⟨n - 2 * m, -4 * m⟩

/-- A matrix is, up to sign, the translation by `t`. -/
def IsShift (g : SL(2, EInt)) (t : EInt) : Prop :=
  g 1 0 = 0 ∧ g 1 1 = g 0 0 ∧ g 0 1 = g 0 0 * t ∧ (g 0 0 = 1 ∨ g 0 0 = -1)

/-- Translations compose by addition. -/
theorem IsShift.mul {g h : SL(2, EInt)} {s t : EInt} (hg : IsShift g s) (hh : IsShift h t) :
    IsShift (g * h) (s + t) := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  obtain ⟨h1, h2, h3, h4⟩ := hh
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, g1, g2, g3,
      h1, h2, h3]
  · ring
  · ring
  · ring
  · rcases g4 with e | e <;> rcases h4 with e' | e' <;> simp [e, e']

/-- The inverse of a translation. -/
theorem IsShift.inv {g : SL(2, EInt)} {s : EInt} (hg : IsShift g s) : IsShift g⁻¹ (-s) := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, g1, g2, g3, g4]

/-- Powers of a translation. -/
theorem IsShift.zpow {g : SL(2, EInt)} {s : EInt} (hg : IsShift g s) (k : ℤ) :
    IsShift (g ^ k) ((k : EInt) * s) := by
  induction k using Int.induction_on with
  | zero => exact ⟨by simp, by simp, by simp, by simp⟩
  | succ i ih =>
    rw [_root_.zpow_add_one, Int.cast_add, Int.cast_one, add_mul, one_mul]
    exact ih.mul hg
  | pred i ih =>
    rw [_root_.zpow_sub_one, Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg]
    exact ih.mul hg.inv

/-- The peripheral elements act by translations. -/
theorem isShift_shift (n m : ℤ) : IsShift (hom (shift n m)) (translation n m) := by
  have ha : IsShift (hom a) 1 := by rw [hom, lift_a]; unfold IsShift; decide +kernel
  have hl : IsShift (hom longitude) ⟨-2, -4⟩ := by
    simp only [longitude, hom, map_mul, map_inv, lift_a, lift_b]
    unfold IsShift; decide +kernel
  have e : translation n m = (n : EInt) * 1 + (m : EInt) * ⟨-2, -4⟩ := by
    ext <;> simp [translation] <;> ring
  rw [shift, map_mul, map_zpow, map_zpow, e]
  exact (ha.zpow n).mul (hl.zpow m)

/-! ### Neighbours of the base coset -/

/-- The cusp, and the element carrying `(1, 0)` to it, chosen in each of the four classes modulo
the translations; the class is that of the coefficient of `ω` modulo four. -/
def rep (j : ℤ) : EInt × Grp :=
  if j = 0 then (⟨1, 0⟩, b * a * b⁻¹) else if j = 1 then (⟨1, 1⟩, b) else
    if j = 2 then (⟨1, 2⟩, b * a⁻¹ * b⁻¹) else (⟨-1, -1⟩, b⁻¹)

/-- The element carrying the base coset to its neighbour over `(k, 1)`. -/
def toNeighbour (k : EInt) : Grp :=
  let r := rep (k.im % 4)
  let m := (r.1.im - k.im) / 4
  shift (k.re - r.1.re + 2 * m) m * r.2

/-- The cusp of a representative is in its class. -/
theorem four_dvd_rep (x : ℤ) : (4 : ℤ) ∣ (rep (x % 4)).1.im - x := by
  have h0 := Int.emod_nonneg x (show (4 : ℤ) ≠ 0 by norm_num)
  have h4 := Int.emod_lt_of_pos x (show (0 : ℤ) < 4 by norm_num)
  unfold rep
  split_ifs <;> simp only <;> omega

/-- Every element is a translate of the representative of its class. -/
theorem exists_translation (k : EInt) : ∃ n m, k = translation n m + (rep (k.im % 4)).1 ∧
    toNeighbour k = shift n m * (rep (k.im % 4)).2 := by
  refine ⟨_, _, ?_, rfl⟩
  obtain ⟨c, hc⟩ := four_dvd_rep k.im
  rw [hc, Int.mul_ediv_cancel_left _ (by norm_num)]
  ext <;> simp [translation]
  omega

/-- Neighbours of translates. -/
theorem toNeighbour_translation (n m : ℤ) (k : EInt) :
    toNeighbour (translation n m + k) = shift n m * toNeighbour k := by
  obtain ⟨c, hc⟩ := four_dvd_rep k.im
  have hmod : (translation n m + k).im % 4 = k.im % 4 := by simp [translation]; omega
  simp only [toNeighbour, hmod]
  rw [← mul_assoc, shift_add, hc, Int.mul_ediv_cancel_left _ (by norm_num),
    show (rep (k.im % 4)).1.im - (translation n m + k).im = 4 * (c + m) by
      simp [translation]; omega,
    Int.mul_ediv_cancel_left _ (by norm_num)]
  congr 2 <;> first | ring1 | (simp [translation]; ring)

/-- The relator is one. -/
theorem relator_eq_one : a⁻¹ * b * a * b⁻¹ * a * b * a⁻¹ * b⁻¹ * a * b⁻¹ = 1 := by
  have h := rel
  generalize a = x at h ⊢
  generalize b = y at h ⊢
  calc _ = (x⁻¹ * y * x * y⁻¹ * x * y) * (y * x⁻¹ * y * x)⁻¹ := by group
    _ = 1 := by rw [h]; group

private theorem edge_0 : (((b * a * b⁻¹) * toNeighbour ⟨1, 2⟩ : Grp) : Coset) =
    (1 : Grp) := by
  rw [show toNeighbour ⟨1, 2⟩ = shift (0) (0) * (b * a⁻¹ * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨0, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_0_0 : (((b * a * b⁻¹) * toNeighbour ⟨2, 3⟩ : Grp) : Coset) =
    (toNeighbour ⟨2, 0⟩ : Grp) := by
  rw [show toNeighbour ⟨2, 3⟩ = shift (1) (-1) * (b⁻¹) from rfl,
    show toNeighbour ⟨2, 0⟩ = shift (1) (0) * (b * a * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (x * y * x⁻¹ * x⁻¹ * y * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y⁻¹ * x) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹)⁻¹ *
      (x * y * x⁻¹ * x⁻¹ * y * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y⁻¹ * x)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_0_1 : (((b * a * b⁻¹) * toNeighbour ⟨2, 2⟩ : Grp) : Coset) =
    (toNeighbour ⟨2, 1⟩ : Grp) := by
  rw [show toNeighbour ⟨2, 2⟩ = shift (1) (0) * (b * a⁻¹ * b⁻¹) from rfl,
    show toNeighbour ⟨2, 1⟩ = shift (1) (0) * (b) from rfl]
  refine QuotientGroup.eq.2 ⟨1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (y * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y⁻¹ * x) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹)⁻¹ *
      (y * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y⁻¹ * x)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_0_2 : (((b * a * b⁻¹) * toNeighbour ⟨1, 1⟩ : Grp) : Coset) =
    (toNeighbour ⟨1, 1⟩ : Grp) := by
  rw [show toNeighbour ⟨1, 1⟩ = shift (0) (0) * (b) from rfl]
  refine QuotientGroup.eq.2 ⟨-1, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_0_3 : (((b * a * b⁻¹) * toNeighbour ⟨0, 1⟩ : Grp) : Coset) =
    (toNeighbour ⟨0, 0⟩ : Grp) := by
  rw [show toNeighbour ⟨0, 1⟩ = shift (-1) (0) * (b) from rfl,
    show toNeighbour ⟨0, 0⟩ = shift (-1) (0) * (b * a * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨-1, 1, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹) *
      (y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_0_4 : (((b * a * b⁻¹) * toNeighbour ⟨0, 2⟩ : Grp) : Coset) =
    (toNeighbour ⟨0, -1⟩ : Grp) := by
  rw [show toNeighbour ⟨0, 2⟩ = shift (-1) (0) * (b * a⁻¹ * b⁻¹) from rfl,
    show toNeighbour ⟨0, -1⟩ = shift (1) (0) * (b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹) *
      (y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_0_5 : (((b * a * b⁻¹) * toNeighbour ⟨1, 3⟩ : Grp) : Coset) =
    (toNeighbour ⟨1, -1⟩ : Grp) := by
  rw [show toNeighbour ⟨1, 3⟩ = shift (0) (-1) * (b⁻¹) from rfl,
    show toNeighbour ⟨1, -1⟩ = shift (2) (0) * (b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨1, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem edge_1 : (((b) * toNeighbour ⟨-1, -1⟩ : Grp) : Coset) =
    (1 : Grp) := by
  rw [show toNeighbour ⟨-1, -1⟩ = shift (0) (0) * (b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨0, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_1_0 : (((b) * toNeighbour ⟨-1, -2⟩ : Grp) : Coset) =
    (toNeighbour ⟨2, 1⟩ : Grp) := by
  rw [show toNeighbour ⟨-1, -2⟩ = shift (0) (1) * (b * a⁻¹ * b⁻¹) from rfl,
    show toNeighbour ⟨2, 1⟩ = shift (1) (0) * (b) from rfl]
  refine QuotientGroup.eq.2 ⟨2, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_1_1 : (((b) * toNeighbour ⟨-2, -2⟩ : Grp) : Coset) =
    (toNeighbour ⟨2, 2⟩ : Grp) := by
  rw [show toNeighbour ⟨-2, -2⟩ = shift (-1) (1) * (b * a⁻¹ * b⁻¹) from rfl,
    show toNeighbour ⟨2, 2⟩ = shift (1) (0) * (b * a⁻¹ * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (x * x * y⁻¹) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹) *
      (x * x * y⁻¹)⁻¹ := by group; simp [pow_two, mul_assoc]
    _ = 1 := by rw [hr]; group

private theorem triangle_1_2 : (((b) * toNeighbour ⟨-2, -1⟩ : Grp) : Coset) =
    (toNeighbour ⟨1, 2⟩ : Grp) := by
  rw [show toNeighbour ⟨-2, -1⟩ = shift (-1) (0) * (b⁻¹) from rfl,
    show toNeighbour ⟨1, 2⟩ = shift (0) (0) * (b * a⁻¹ * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨0, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_1_3 : (((b) * toNeighbour ⟨-1, 0⟩ : Grp) : Coset) =
    (toNeighbour ⟨0, 1⟩ : Grp) := by
  rw [show toNeighbour ⟨-1, 0⟩ = shift (-2) (0) * (b * a * b⁻¹) from rfl,
    show toNeighbour ⟨0, 1⟩ = shift (-1) (0) * (b) from rfl]
  refine QuotientGroup.eq.2 ⟨0, -1, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_1_4 : (((b) * toNeighbour ⟨0, 0⟩ : Grp) : Coset) =
    (toNeighbour ⟨0, 0⟩ : Grp) := by
  rw [show toNeighbour ⟨0, 0⟩ = shift (-1) (0) * (b * a * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨-1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (y * x⁻¹ * y⁻¹ * x * y⁻¹) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹) *
      (y * x⁻¹ * y⁻¹ * x * y⁻¹)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_1_5 : (((b) * toNeighbour ⟨0, -1⟩ : Grp) : Coset) =
    (toNeighbour ⟨1, 0⟩ : Grp) := by
  rw [show toNeighbour ⟨0, -1⟩ = shift (1) (0) * (b⁻¹) from rfl,
    show toNeighbour ⟨1, 0⟩ = shift (0) (0) * (b * a * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨0, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem edge_2 : (((b * a⁻¹ * b⁻¹) * toNeighbour ⟨1, 0⟩ : Grp) : Coset) =
    (1 : Grp) := by
  rw [show toNeighbour ⟨1, 0⟩ = shift (0) (0) * (b * a * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨0, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_2_0 : (((b * a⁻¹ * b⁻¹) * toNeighbour ⟨2, 1⟩ : Grp) : Coset) =
    (toNeighbour ⟨2, 2⟩ : Grp) := by
  rw [show toNeighbour ⟨2, 1⟩ = shift (1) (0) * (b) from rfl,
    show toNeighbour ⟨2, 2⟩ = shift (1) (0) * (b * a⁻¹ * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨-1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (y⁻¹) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹) *
      (y⁻¹)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_2_1 : (((b * a⁻¹ * b⁻¹) * toNeighbour ⟨2, 0⟩ : Grp) : Coset) =
    (toNeighbour ⟨2, 3⟩ : Grp) := by
  rw [show toNeighbour ⟨2, 0⟩ = shift (1) (0) * (b * a * b⁻¹) from rfl,
    show toNeighbour ⟨2, 3⟩ = shift (1) (-1) * (b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨-1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (y * x⁻¹ * y⁻¹) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹) *
      (y * x⁻¹ * y⁻¹)⁻¹ := by group; simp [pow_two, mul_assoc]
    _ = 1 := by rw [hr]; group

private theorem triangle_2_2 : (((b * a⁻¹ * b⁻¹) * toNeighbour ⟨1, -1⟩ : Grp) : Coset) =
    (toNeighbour ⟨1, 3⟩ : Grp) := by
  rw [show toNeighbour ⟨1, -1⟩ = shift (2) (0) * (b⁻¹) from rfl,
    show toNeighbour ⟨1, 3⟩ = shift (0) (-1) * (b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨-1, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_2_3 : (((b * a⁻¹ * b⁻¹) * toNeighbour ⟨0, -1⟩ : Grp) : Coset) =
    (toNeighbour ⟨0, 2⟩ : Grp) := by
  rw [show toNeighbour ⟨0, -1⟩ = shift (1) (0) * (b⁻¹) from rfl,
    show toNeighbour ⟨0, 2⟩ = shift (-1) (0) * (b * a⁻¹ * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨-1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (1) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹)⁻¹ *
      (1)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_2_4 : (((b * a⁻¹ * b⁻¹) * toNeighbour ⟨0, 0⟩ : Grp) : Coset) =
    (toNeighbour ⟨0, 1⟩ : Grp) := by
  rw [show toNeighbour ⟨0, 0⟩ = shift (-1) (0) * (b * a * b⁻¹) from rfl,
    show toNeighbour ⟨0, 1⟩ = shift (-1) (0) * (b) from rfl]
  refine QuotientGroup.eq.2 ⟨1, -1, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (y * x⁻¹ * y⁻¹ * x) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹)⁻¹ *
      (y * x⁻¹ * y⁻¹ * x)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_2_5 : (((b * a⁻¹ * b⁻¹) * toNeighbour ⟨1, 1⟩ : Grp) : Coset) =
    (toNeighbour ⟨1, 1⟩ : Grp) := by
  rw [show toNeighbour ⟨1, 1⟩ = shift (0) (0) * (b) from rfl]
  refine QuotientGroup.eq.2 ⟨1, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem edge_3 : (((b⁻¹) * toNeighbour ⟨1, 1⟩ : Grp) : Coset) =
    (1 : Grp) := by
  rw [show toNeighbour ⟨1, 1⟩ = shift (0) (0) * (b) from rfl]
  refine QuotientGroup.eq.2 ⟨0, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_3_0 : (((b⁻¹) * toNeighbour ⟨1, 0⟩ : Grp) : Coset) =
    (toNeighbour ⟨0, -1⟩ : Grp) := by
  rw [show toNeighbour ⟨1, 0⟩ = shift (0) (0) * (b * a * b⁻¹) from rfl,
    show toNeighbour ⟨0, -1⟩ = shift (1) (0) * (b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨0, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_3_1 : (((b⁻¹) * toNeighbour ⟨0, 0⟩ : Grp) : Coset) =
    (toNeighbour ⟨0, 0⟩ : Grp) := by
  rw [show toNeighbour ⟨0, 0⟩ = shift (-1) (0) * (b * a * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (y * x⁻¹ * y⁻¹ * x) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹)⁻¹ *
      (y * x⁻¹ * y⁻¹ * x)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_3_2 : (((b⁻¹) * toNeighbour ⟨0, 1⟩ : Grp) : Coset) =
    (toNeighbour ⟨-1, 0⟩ : Grp) := by
  rw [show toNeighbour ⟨0, 1⟩ = shift (-1) (0) * (b) from rfl,
    show toNeighbour ⟨-1, 0⟩ = shift (-2) (0) * (b * a * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨0, 1, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_3_3 : (((b⁻¹) * toNeighbour ⟨1, 2⟩ : Grp) : Coset) =
    (toNeighbour ⟨-2, -1⟩ : Grp) := by
  rw [show toNeighbour ⟨1, 2⟩ = shift (0) (0) * (b * a⁻¹ * b⁻¹) from rfl,
    show toNeighbour ⟨-2, -1⟩ = shift (-1) (0) * (b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨0, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

private theorem triangle_3_4 : (((b⁻¹) * toNeighbour ⟨2, 2⟩ : Grp) : Coset) =
    (toNeighbour ⟨-2, -2⟩ : Grp) := by
  rw [show toNeighbour ⟨2, 2⟩ = shift (1) (0) * (b * a⁻¹ * b⁻¹) from rfl,
    show toNeighbour ⟨-2, -2⟩ = shift (-1) (1) * (b * a⁻¹ * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨-1, 0, ?_⟩
  simp only [shift, longitude]
  have hr := relator_eq_one
  generalize a = x at hr ⊢
  generalize b = y at hr ⊢
  rw [← mul_inv_eq_one]
  calc _ = (y * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y⁻¹ * x) *
      (x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x * y⁻¹)⁻¹ *
      (y * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y⁻¹ * x)⁻¹ := by group
    _ = 1 := by rw [hr]; group

private theorem triangle_3_5 : (((b⁻¹) * toNeighbour ⟨2, 1⟩ : Grp) : Coset) =
    (toNeighbour ⟨-1, -2⟩ : Grp) := by
  rw [show toNeighbour ⟨2, 1⟩ = shift (1) (0) * (b) from rfl,
    show toNeighbour ⟨-1, -2⟩ = shift (0) (1) * (b * a⁻¹ * b⁻¹) from rfl]
  refine QuotientGroup.eq.2 ⟨-2, 0, ?_⟩
  simp only [shift, longitude]
  rw [← mul_inv_eq_one]
  group

/-! ### Pairs, and the neighbours of a coset -/

/-- The determinant of two pairs. -/
def det2 (u v : EInt × EInt) : EInt := u.1 * v.2 - u.2 * v.1

/-- Two pairs are neighbours when their determinant is a unit. -/
def Adj (u v : EInt × EInt) : Prop := nrm (det2 u v) = 1

/-- Being neighbours is symmetric. -/
theorem Adj.symm {u v : EInt × EInt} (h : Adj u v) : Adj v u := by
  unfold Adj at h ⊢
  rw [show det2 v u = -det2 u v by simp [det2]; ring, nrm_neg]
  exact h

/-- A pair has the coordinates `loc g v` in the basis of the columns of `g`. -/
def loc (g : SL(2, EInt)) (v : EInt × EInt) : EInt × EInt :=
  (g 1 1 * v.1 - g 0 1 * v.2, g 0 0 * v.2 - g 1 0 * v.1)

/-- The neighbour coordinate of `v` at `g`. -/
def coord (g : SL(2, EInt)) (v : EInt × EInt) : EInt := (loc g v).1 * conj (loc g v).2

/-- The first column of `g` is a unit multiple of `v`. -/
def Col (g : SL(2, EInt)) (v : EInt × EInt) : Prop :=
  ∃ e, nrm e = 1 ∧ g 0 0 = e * v.1 ∧ g 1 0 = e * v.2

/-- The determinant of a matrix, written out. -/
theorem det_eq (g : SL(2, EInt)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
  (Matrix.det_fin_two g.1).symm.trans g.2

/-- Coordinates in a product of bases. -/
theorem loc_mul (g h : SL(2, EInt)) (v : EInt × EInt) : loc (g * h) v = loc h (loc g v) := by
  simp only [loc, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Prod.mk.injEq]
  constructor <;> ring

/-- Coordinates of a multiple. -/
theorem loc_smul (g : SL(2, EInt)) (e : EInt) (v : EInt × EInt) :
    loc g (e • v) = e • loc g v := by
  simp only [loc, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-- The neighbour coordinate does not see units. -/
theorem coord_smul (g : SL(2, EInt)) {e : EInt} (he : nrm e = 1) (v : EInt × EInt) :
    coord g (e • v) = coord g v := by
  simp only [coord, loc_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show conj (e * (loc g v).2) = conj e * conj (loc g v).2 by ext <;> simp [conj] <;> ring,
    mul_mul_mul_comm, mul_conj_of_nrm he, one_mul]

/-- A pair with second coordinate a unit is a multiple of `(coord, 1)`. -/
theorem loc_eq_smul {g : SL(2, EInt)} {v : EInt × EInt} (h : nrm (loc g v).2 = 1) :
    loc g v = (loc g v).2 • (coord g v, 1) := by
  simp only [coord, Prod.smul_mk, smul_eq_mul, mul_one]
  rw [mul_left_comm, mul_conj_of_nrm h, mul_one]

/-- Coordinates in a translated basis. -/
theorem coord_mul_of_loc {g h : SL(2, EInt)} {v : EInt × EInt} (hv : nrm (loc g v).2 = 1) :
    coord (g * h) v = coord h (coord g v, 1) := by
  rw [← coord_smul h hv (coord g v, 1), ← loc_eq_smul hv, coord, coord, loc_mul]

/-- Neighbour coordinates in a product of bases. -/
theorem coord_mul (g h : SL(2, EInt)) (v : EInt × EInt) : coord (g * h) v = coord h (loc g v) := by
  simp only [coord, loc_mul]

/-- Coordinates of a translate. -/
theorem loc_of_isShift {s : SL(2, EInt)} {t : EInt} (hs : IsShift s t) (v : EInt × EInt) :
    loc s v = s 0 0 • (v.1 - t * v.2, v.2) := by
  obtain ⟨h1, h2, h3, -⟩ := hs
  simp only [loc, h1, h2, h3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-- The diagonal of a translation is a unit. -/
theorem IsShift.nrm_eq_one {s : SL(2, EInt)} {t : EInt} (hs : IsShift s t) :
    nrm (s 0 0) = 1 := by
  rcases hs.2.2.2 with h | h <;> rw [h] <;> decide

/-- Left multiplication respects the cosets. -/
theorem mul_left_congr {x y : Grp} (h : (x : Coset) = y) (z : Grp) :
    ((z * x : Grp) : Coset) = (z * y : Grp) := by
  rw [QuotientGroup.eq] at h ⊢
  simpa [_root_.mul_inv_rev, mul_assoc] using h

/-- The coset over the neighbour `v` of a coset. -/
def next (w : Coset) (v : EInt × EInt) : Coset :=
  Quotient.liftOn' w (fun h => if nrm (loc (hom h) v).2 = 1 then
      ((h * toNeighbour (coord (hom h) v) : Grp) : Coset) else ((1 : Grp) : Coset)) fun h h' e => by
    obtain ⟨n, m, hnm⟩ : h⁻¹ * h' ∈ peripheral := QuotientGroup.leftRel_apply.1 e
    obtain rfl : h' = h * shift n m := by rw [← hnm, mul_inv_cancel_left]
    have hs := isShift_shift n m
    have hl : loc (hom (h * shift n m)) v = hom (shift n m) 0 0 •
        ((loc (hom h) v).1 - translation n m * (loc (hom h) v).2, (loc (hom h) v).2) := by
      rw [map_mul, loc_mul, loc_of_isShift hs]
    by_cases hq : nrm (loc (hom h) v).2 = 1
    · rw [if_pos hq, if_pos (by rw [hl]; simp [nrm_mul, hs.nrm_eq_one, hq])]
      have hc : coord (hom (h * shift n m)) v = coord (hom h) v - translation n m := by
        rw [map_mul, coord_mul_of_loc hq]
        unfold coord
        rw [loc_of_isShift hs]
        simp only [Prod.smul_mk, smul_eq_mul, mul_one]
        rw [show ∀ s x : EInt, s * x * conj s = s * conj s * x from fun s x => by ring,
          mul_conj_of_nrm hs.nrm_eq_one, one_mul]
      rw [hc, mul_assoc, ← toNeighbour_translation, add_sub_cancel]
    · rw [if_neg hq, if_neg (by rw [hl]; simpa [nrm_mul, hs.nrm_eq_one] using hq)]

/-- The coset `w` lies over the pair `v`. -/
def Over (w : Coset) (v : EInt × EInt) : Prop := ∃ h : Grp, (h : Coset) = w ∧ Col (hom h) v

/-- Each element of a coset over `v` carries `(1, 0)` to `v`. -/
theorem Over.col {h : Grp} {v : EInt × EInt} (hv : Over h v) : Col (hom h) v := by
  obtain ⟨h₀, he, e, hn, h0, h1⟩ := hv
  obtain ⟨n, m, hnm⟩ := QuotientGroup.eq.1 he
  obtain rfl : h = h₀ * shift n m := by rw [← hnm, mul_inv_cancel_left]
  have hs := isShift_shift n m
  refine ⟨e * hom (shift n m) 0 0, by rw [nrm_mul, hn, hs.nrm_eq_one, mul_one], ?_, ?_⟩ <;>
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hs.1, h0, h1] <;> ring

/-- The coordinate of a neighbour is a unit. -/
theorem nrm_loc {g : SL(2, EInt)} {u v : EInt × EInt} (hg : Col g u) (h : Adj u v) :
    nrm (loc g v).2 = 1 := by
  obtain ⟨e, he, h0, h1⟩ := hg
  rw [show (loc g v).2 = e * det2 u v by simp [loc, det2, h0, h1]; ring, nrm_mul, he, h, one_mul]

/-- The coset over a neighbour, by an element of the coset. -/
theorem next_coe {h : Grp} {u v : EInt × EInt} (hg : Col (hom h) u) (ha : Adj u v) :
    next h v = ((h * toNeighbour (coord (hom h) v) : Grp) : Coset) :=
  if_pos (nrm_loc hg ha)

/-- Unit multiples have the same coset over them. -/
theorem next_smul (w : Coset) {e : EInt} (he : nrm e = 1) (v : EInt × EInt) :
    next w (e • v) = next w v := by
  induction w using QuotientGroup.induction_on with
  | _ h =>
    show (if _ then _ else _) = (if _ then _ else _)
    rw [loc_smul, coord_smul _ he]
    simp [nrm_mul, he]

/-- The classes modulo the translations are four. -/
theorem emod_four_cases (x : ℤ) : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega

/-- The element over `(k, 1)`. -/
theorem col_toNeighbour (k : EInt) : Col (hom (toNeighbour k)) (k, 1) := by
  obtain ⟨n, m, hk, ht⟩ := exists_translation k
  have hs := isShift_shift n m
  have hr : ∀ j, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = (3 : ℤ) →
      ∃ e ∈ units, nrm e = 1 ∧ hom (rep j).2 0 0 = e * (rep j).1 ∧ hom (rep j).2 1 0 = e := by
    rintro j (rfl | rfl | rfl | rfl) <;>
      simp only [rep, hom, map_mul, map_inv, lift_a, lift_b, reduceIte, Int.reduceEq] <;>
      decide +kernel
  obtain ⟨e, -, he, h0, h1⟩ := hr _ (emod_four_cases k.im)
  refine ⟨hom (shift n m) 0 0 * e, by rw [nrm_mul, he, hs.nrm_eq_one, mul_one], ?_, ?_⟩
  · show hom (toNeighbour k) 0 0 = _ * k
    conv_rhs => rw [hk]
    simp only [ht, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, h0, h1, hs.2.2.1]
    ring
  · simp only [ht, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, h1, hs.1, hs.2.1]
    ring

/-- The coset over a neighbour lies over it. -/
theorem Over.next {w : Coset} {u v : EInt × EInt} (hw : Over w u) (ha : Adj u v) :
    Over (next w v) v := by
  obtain ⟨h, rfl, hg⟩ := hw
  have hq := nrm_loc hg ha
  obtain ⟨e, he, h0, h1⟩ := col_toNeighbour (coord (hom h) v)
  have hl := loc_eq_smul hq
  have hd := det_eq (hom h)
  have hv1 : v.1 = hom h 0 0 * (loc (hom h) v).1 + hom h 0 1 * (loc (hom h) v).2 := by
    simp only [loc]; linear_combination (-v.1) * hd
  have hv2 : v.2 = hom h 1 0 * (loc (hom h) v).1 + hom h 1 1 * (loc (hom h) v).2 := by
    simp only [loc]; linear_combination (-v.2) * hd
  have hp : (loc (hom h) v).1 = (loc (hom h) v).2 * coord (hom h) v :=
    congrArg Prod.fst hl
  have hc : (loc (hom h) v).2 * conj (loc (hom h) v).2 = 1 := mul_conj_of_nrm hq
  refine ⟨_, (next_coe hg ha).symm, e * conj (loc (hom h) v).2,
    by rw [nrm_mul, nrm_conj, he, hq, mul_one], ?_, ?_⟩
  · simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      h0, h1, mul_one]
    rw [hv1, hp]
    linear_combination (-(e * (hom h 0 0 * coord (hom h) v + hom h 0 1))) * hc
  · simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      h0, h1, mul_one]
    rw [hv2, hp]
    linear_combination (-(e * (hom h 1 0 * coord (hom h) v + hom h 1 1))) * hc

/-- The coordinate at a representative of a class, moved by the translation. -/
theorem coord_toNeighbour {n m : ℤ} {k : EInt} {g : Grp} (hk : toNeighbour k = shift n m * g)
    (x y : EInt) : coord (hom (toNeighbour k)) (x, y) =
      coord (hom g) (x - translation n m * y, y) := by
  have hs := isShift_shift n m
  rw [hk, map_mul, ← coord_smul (hom g) hs.nrm_eq_one, coord, coord, loc_mul,
    loc_of_isShift hs]

/-- The first column of an element, in its own basis. -/
theorem loc_self {g : SL(2, EInt)} {u : EInt × EInt} (hg : Col g u) :
    ∃ e, nrm e = 1 ∧ loc g u = e • ((1 : EInt), (0 : EInt)) := by
  obtain ⟨e, he, h0, h1⟩ := hg
  have hc := mul_conj_of_nrm he
  have hd := det_eq g
  refine ⟨conj e, (nrm_conj e).trans he, ?_⟩
  simp only [loc, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, h0, h1, Prod.mk.injEq]
  rw [h0, h1] at hd
  constructor
  · linear_combination (conj e) * hd - (g 1 1 * u.1 - g 0 1 * u.2) * hc
  · ring

/-- The edge back. -/
theorem coe_edge (k : EInt) :
    ((toNeighbour k * toNeighbour (coord (hom (toNeighbour k)) (1, 0)) : Grp) : Coset) =
      (1 : Grp) := by
  obtain ⟨n, m, hk, ht⟩ := exists_translation k
  have hr : ∀ j, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = (3 : ℤ) →
      (((rep j).2 * toNeighbour (coord (hom (rep j).2) (1, 0)) : Grp) : Coset) = (1 : Grp) := by
    rintro j (rfl | rfl | rfl | rfl) <;>
      simp only [rep, reduceIte, Int.reduceEq] <;>
      first
        | (rw [show coord (hom (b * a * b⁻¹)) (1, 0) = ⟨1, 2⟩ by
              simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
           exact edge_0)
        | (rw [show coord (hom b) (1, 0) = ⟨-1, -1⟩ by
              simp only [hom, lift_b]; decide +kernel]
           exact edge_1)
        | (rw [show coord (hom (b * a⁻¹ * b⁻¹)) (1, 0) = ⟨1, 0⟩ by
              simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
           exact edge_2)
        | (rw [show coord (hom b⁻¹) (1, 0) = ⟨1, 1⟩ by
              simp only [hom, map_inv, lift_b]; decide +kernel]
           exact edge_3)
  rw [coord_toNeighbour ht, mul_zero, sub_zero, ht, mul_assoc,
    mul_left_congr (hr _ (emod_four_cases k.im)), mul_one]
  exact QuotientGroup.eq.2 ⟨-n, -m, by rw [mul_one, shift_inv]⟩

/-- Going over an edge and back gives the coset again. -/
theorem next_next_self {w : Coset} {u v : EInt × EInt} (hw : Over w u) (ha : Adj u v) :
    next (next w v) u = w := by
  obtain ⟨h, rfl, hg⟩ := hw
  have hov : Over (next h v) v := Over.next ⟨h, rfl, hg⟩ ha
  rw [next_coe hg ha] at hov ⊢
  rw [next_coe hov.col ha.symm]
  obtain ⟨e, he, hl⟩ := loc_self hg
  have hc : coord (hom (h * toNeighbour (coord (hom h) v))) u =
      coord (hom (toNeighbour (coord (hom h) v))) (1, 0) := by
    rw [map_mul, ← coord_smul (hom (toNeighbour (coord (hom h) v))) he, ← hl, coord_mul]
  rw [hc, mul_assoc, mul_left_congr (coe_edge _), mul_one]

/-- The third side of a triangle at the representatives. -/
theorem coe_triangle_rep (j : ℤ) (hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = (3 : ℤ)) {u : EInt}
    (hu : u ∈ units) :
    (((rep j).2 * toNeighbour (coord (hom (rep j).2) ((rep j).1 + u, 1)) : Grp) : Coset) =
      (toNeighbour ((rep j).1 + u) : Grp) := by
  simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hj with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rep, reduceIte, Int.reduceEq]
  · rw [show (⟨1, 0⟩ : EInt) + ⟨1, 0⟩ = ⟨2, 0⟩ by decide, show coord (hom (b * a * b⁻¹))
        (⟨2, 0⟩, 1) = ⟨2, 3⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_0_0
  · rw [show (⟨1, 0⟩ : EInt) + ⟨1, 1⟩ = ⟨2, 1⟩ by decide, show coord (hom (b * a * b⁻¹))
        (⟨2, 1⟩, 1) = ⟨2, 2⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_0_1
  · rw [show (⟨1, 0⟩ : EInt) + ⟨0, 1⟩ = ⟨1, 1⟩ by decide, show coord (hom (b * a * b⁻¹))
        (⟨1, 1⟩, 1) = ⟨1, 1⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_0_2
  · rw [show (⟨1, 0⟩ : EInt) + ⟨-1, 0⟩ = ⟨0, 0⟩ by decide, show coord (hom (b * a * b⁻¹))
        (⟨0, 0⟩, 1) = ⟨0, 1⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_0_3
  · rw [show (⟨1, 0⟩ : EInt) + ⟨-1, -1⟩ = ⟨0, -1⟩ by decide, show coord (hom (b * a * b⁻¹))
        (⟨0, -1⟩, 1) = ⟨0, 2⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_0_4
  · rw [show (⟨1, 0⟩ : EInt) + ⟨0, -1⟩ = ⟨1, -1⟩ by decide, show coord (hom (b * a * b⁻¹))
        (⟨1, -1⟩, 1) = ⟨1, 3⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_0_5
  · rw [show (⟨1, 1⟩ : EInt) + ⟨1, 0⟩ = ⟨2, 1⟩ by decide, show coord (hom (b))
        (⟨2, 1⟩, 1) = ⟨-1, -2⟩ by
        simp only [hom, lift_b]; decide +kernel]
    exact triangle_1_0
  · rw [show (⟨1, 1⟩ : EInt) + ⟨1, 1⟩ = ⟨2, 2⟩ by decide, show coord (hom (b))
        (⟨2, 2⟩, 1) = ⟨-2, -2⟩ by
        simp only [hom, lift_b]; decide +kernel]
    exact triangle_1_1
  · rw [show (⟨1, 1⟩ : EInt) + ⟨0, 1⟩ = ⟨1, 2⟩ by decide, show coord (hom (b))
        (⟨1, 2⟩, 1) = ⟨-2, -1⟩ by
        simp only [hom, lift_b]; decide +kernel]
    exact triangle_1_2
  · rw [show (⟨1, 1⟩ : EInt) + ⟨-1, 0⟩ = ⟨0, 1⟩ by decide, show coord (hom (b))
        (⟨0, 1⟩, 1) = ⟨-1, 0⟩ by
        simp only [hom, lift_b]; decide +kernel]
    exact triangle_1_3
  · rw [show (⟨1, 1⟩ : EInt) + ⟨-1, -1⟩ = ⟨0, 0⟩ by decide, show coord (hom (b))
        (⟨0, 0⟩, 1) = ⟨0, 0⟩ by
        simp only [hom, lift_b]; decide +kernel]
    exact triangle_1_4
  · rw [show (⟨1, 1⟩ : EInt) + ⟨0, -1⟩ = ⟨1, 0⟩ by decide, show coord (hom (b))
        (⟨1, 0⟩, 1) = ⟨0, -1⟩ by
        simp only [hom, lift_b]; decide +kernel]
    exact triangle_1_5
  · rw [show (⟨1, 2⟩ : EInt) + ⟨1, 0⟩ = ⟨2, 2⟩ by decide, show coord (hom (b * a⁻¹ * b⁻¹))
        (⟨2, 2⟩, 1) = ⟨2, 1⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_2_0
  · rw [show (⟨1, 2⟩ : EInt) + ⟨1, 1⟩ = ⟨2, 3⟩ by decide, show coord (hom (b * a⁻¹ * b⁻¹))
        (⟨2, 3⟩, 1) = ⟨2, 0⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_2_1
  · rw [show (⟨1, 2⟩ : EInt) + ⟨0, 1⟩ = ⟨1, 3⟩ by decide, show coord (hom (b * a⁻¹ * b⁻¹))
        (⟨1, 3⟩, 1) = ⟨1, -1⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_2_2
  · rw [show (⟨1, 2⟩ : EInt) + ⟨-1, 0⟩ = ⟨0, 2⟩ by decide, show coord (hom (b * a⁻¹ * b⁻¹))
        (⟨0, 2⟩, 1) = ⟨0, -1⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_2_3
  · rw [show (⟨1, 2⟩ : EInt) + ⟨-1, -1⟩ = ⟨0, 1⟩ by decide, show coord (hom (b * a⁻¹ * b⁻¹))
        (⟨0, 1⟩, 1) = ⟨0, 0⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_2_4
  · rw [show (⟨1, 2⟩ : EInt) + ⟨0, -1⟩ = ⟨1, 1⟩ by decide, show coord (hom (b * a⁻¹ * b⁻¹))
        (⟨1, 1⟩, 1) = ⟨1, 1⟩ by
        simp only [hom, map_mul, map_inv, lift_a, lift_b]; decide +kernel]
    exact triangle_2_5
  · rw [show (⟨-1, -1⟩ : EInt) + ⟨1, 0⟩ = ⟨0, -1⟩ by decide, show coord (hom (b⁻¹))
        (⟨0, -1⟩, 1) = ⟨1, 0⟩ by
        simp only [hom, map_inv, lift_b]; decide +kernel]
    exact triangle_3_0
  · rw [show (⟨-1, -1⟩ : EInt) + ⟨1, 1⟩ = ⟨0, 0⟩ by decide, show coord (hom (b⁻¹))
        (⟨0, 0⟩, 1) = ⟨0, 0⟩ by
        simp only [hom, map_inv, lift_b]; decide +kernel]
    exact triangle_3_1
  · rw [show (⟨-1, -1⟩ : EInt) + ⟨0, 1⟩ = ⟨-1, 0⟩ by decide, show coord (hom (b⁻¹))
        (⟨-1, 0⟩, 1) = ⟨0, 1⟩ by
        simp only [hom, map_inv, lift_b]; decide +kernel]
    exact triangle_3_2
  · rw [show (⟨-1, -1⟩ : EInt) + ⟨-1, 0⟩ = ⟨-2, -1⟩ by decide, show coord (hom (b⁻¹))
        (⟨-2, -1⟩, 1) = ⟨1, 2⟩ by
        simp only [hom, map_inv, lift_b]; decide +kernel]
    exact triangle_3_3
  · rw [show (⟨-1, -1⟩ : EInt) + ⟨-1, -1⟩ = ⟨-2, -2⟩ by decide, show coord (hom (b⁻¹))
        (⟨-2, -2⟩, 1) = ⟨2, 2⟩ by
        simp only [hom, map_inv, lift_b]; decide +kernel]
    exact triangle_3_4
  · rw [show (⟨-1, -1⟩ : EInt) + ⟨0, -1⟩ = ⟨-1, -2⟩ by decide, show coord (hom (b⁻¹))
        (⟨-1, -2⟩, 1) = ⟨2, 1⟩ by
        simp only [hom, map_inv, lift_b]; decide +kernel]
    exact triangle_3_5

/-- The side of a triangle opposite to the base coset. -/
theorem coe_triangle (k : EInt) {u : EInt} (hu : nrm u = 1) :
    ((toNeighbour k * toNeighbour (coord (hom (toNeighbour k)) (k + u, 1)) : Grp) : Coset) =
      (toNeighbour (k + u) : Grp) := by
  obtain ⟨n, m, hk, ht⟩ := exists_translation k
  have e : k + u - translation n m * 1 = (rep (k.im % 4)).1 + u := by
    conv_lhs => rw [hk]
    ring
  rw [coord_toNeighbour ht, e, ht, mul_assoc,
    mul_left_congr (coe_triangle_rep _ (emod_four_cases k.im) (mem_units hu))]
  conv_rhs => rw [hk, add_assoc, toNeighbour_translation]

/-- Going over two sides of a triangle gives the coset over the third. -/
theorem next_next {w : Coset} {u v v' : EInt × EInt} (hw : Over w u) (ha : Adj u v)
    (ha' : Adj u v') (h' : Adj v v') : next (next w v) v' = next w v' := by
  obtain ⟨h, rfl, hg⟩ := hw
  have hov : Over (next h v) v := Over.next ⟨h, rfl, hg⟩ ha
  rw [next_coe hg ha] at hov ⊢
  rw [next_coe hov.col h', next_coe hg ha']
  set k := coord (hom h) v
  set k' := coord (hom h) v'
  have hq := nrm_loc hg ha
  have hq' := nrm_loc hg ha'
  have hdet : det2 (loc (hom h) v) (loc (hom h) v') = det2 v v' := by
    have hd := det_eq (hom h)
    simp only [det2, loc]
    linear_combination (v.1 * v'.2 - v.2 * v'.1) * hd
  have hdiff : nrm (k' - k) = 1 := by
    have h1 : det2 (loc (hom h) v) (loc (hom h) v') =
        (loc (hom h) v).2 * (loc (hom h) v').2 * -(k' - k) := by
      have hp := congrArg Prod.fst (loc_eq_smul hq)
      have hp' := congrArg Prod.fst (loc_eq_smul hq')
      simp only [Prod.smul_mk, smul_eq_mul] at hp hp'
      rw [det2, hp, hp']
      ring
    have h2 : nrm (det2 v v') = 1 := h'
    rw [← hdet, h1, nrm_mul, nrm_mul, hq, hq', nrm_neg, one_mul, one_mul] at h2
    exact h2
  have hc : coord (hom (h * toNeighbour k)) v' =
      coord (hom (toNeighbour k)) (k + (k' - k), 1) := by
    rw [map_mul, add_sub_cancel, coord_mul_of_loc hq']
  rw [hc, mul_assoc, mul_left_congr (coe_triangle k hdiff), add_sub_cancel]

/-! ### The coset over a pair -/

/-- A remainder of smaller norm. -/
theorem exists_nrm_lt (x q : EInt) (hq : q ≠ 0) : ∃ k : EInt, nrm (x + k * q) < nrm q := by
  have hn : 0 < nrm q := (nrm_nonneg q).lt_of_ne fun h => hq (eq_zero_of_nrm h.symm)
  obtain ⟨i, hi1, hi2⟩ : ∃ i : ℤ, -nrm q ≤ 2 * ((x * conj q).re + i * nrm q) ∧
      2 * ((x * conj q).re + i * nrm q) ≤ nrm q := by
    refine ⟨-((2 * (x * conj q).re + nrm q) / (2 * nrm q)), ?_, ?_⟩ <;>
      nlinarith [Int.emod_nonneg (2 * (x * conj q).re + nrm q) (b := 2 * nrm q) (by omega),
        Int.emod_lt_of_pos (2 * (x * conj q).re + nrm q) (b := 2 * nrm q) (by omega),
        Int.emod_add_mul_ediv (2 * (x * conj q).re + nrm q) (2 * nrm q)]
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, -nrm q ≤ 2 * ((x * conj q).im + j * nrm q) ∧
      2 * ((x * conj q).im + j * nrm q) ≤ nrm q := by
    refine ⟨-((2 * (x * conj q).im + nrm q) / (2 * nrm q)), ?_, ?_⟩ <;>
      nlinarith [Int.emod_nonneg (2 * (x * conj q).im + nrm q) (b := 2 * nrm q) (by omega),
        Int.emod_lt_of_pos (2 * (x * conj q).im + nrm q) (b := 2 * nrm q) (by omega),
        Int.emod_add_mul_ediv (2 * (x * conj q).im + nrm q) (2 * nrm q)]
  refine ⟨⟨i, j⟩, lt_of_mul_lt_mul_right ?_ hn.le⟩
  set A := (x * conj q).re + i * nrm q with hA
  set B := (x * conj q).im + j * nrm q with hB
  have e : (x + (⟨i, j⟩ : EInt) * q) * conj q = ⟨A, B⟩ := by
    rw [add_mul, mul_assoc, mul_conj]
    ext <;> simp [hA, hB]
  have e' : nrm (x + (⟨i, j⟩ : EInt) * q) * nrm q = A ^ 2 - A * B + B ^ 2 := by
    conv_lhs => rw [← nrm_conj q, ← nrm_mul]
    rw [e]
    rfl
  rw [e']
  nlinarith [mul_le_mul_of_nonneg_left hi2 hn.le]

/-- A pair with a neighbour. -/
def Primitive (v : EInt × EInt) : Prop := ∃ u, Adj u v

/-- A primitive pair of positive height has a lower neighbour. -/
theorem exists_lower {v : EInt × EInt} (hv : Primitive v) (h : nrm v.2 ≠ 0) :
    ∃ u, Adj u v ∧ nrm u.2 < nrm v.2 := by
  obtain ⟨u, hu⟩ := hv
  obtain ⟨k, hk⟩ := exists_nrm_lt u.2 v.2 fun e => h (by rw [e]; rfl)
  refine ⟨u + k • v, ?_, by simpa using hk⟩
  show nrm (det2 (u + k • v) v) = 1
  rwa [show det2 (u + k • v) v = det2 u v by simp [det2]; ring]

/-- The coset over a pair, found by descent along lower neighbours. -/
noncomputable def cosetOver (v : EInt × EInt) : Coset :=
  open Classical in
  if h : ∃ u, Adj u v ∧ nrm u.2 < nrm v.2 then next (cosetOver h.choose) v else ((1 : Grp) : Coset)
termination_by (nrm v.2).toNat
decreasing_by
  exact (Int.toNat_lt_toNat ((nrm_nonneg _).trans_lt h.choose_spec.2)).2 h.choose_spec.2

/-- Neighbours of equal positive height have a common lower neighbour. -/
theorem exists_unit_lower {x y : EInt} (h : nrm x = nrm y) (hy : nrm y ≠ 0) :
    ∃ e, nrm e = 1 ∧ nrm (x - e * y) < nrm y := by
  have hn : 0 < nrm y := (nrm_nonneg y).lt_of_ne (Ne.symm hy)
  have hz : nrm (x * conj y) = nrm y ^ 2 := by rw [nrm_mul, nrm_conj, h, sq]
  have key : ∀ e, nrm (x - e * y) = nrm x + nrm e * nrm y -
      ((2 * e.re - e.im) * (x * conj y).re + (2 * e.im - e.re) * (x * conj y).im) := fun e => by
    simp [nrm, conj]; ring
  by_contra hcon
  push Not at hcon
  have hb : ∀ e ∈ units, nrm e = 1 := by decide
  have hle : ∀ e ∈ units,
      (2 * e.re - e.im) * (x * conj y).re + (2 * e.im - e.re) * (x * conj y).im ≤ nrm y := by
    intro e he
    have := hcon e (hb e he)
    rw [key, hb e he, h, one_mul] at this
    linarith
  have a1 := hle ⟨1, 0⟩ (by decide); have a2 := hle ⟨-1, 0⟩ (by decide)
  have a3 := hle ⟨0, 1⟩ (by decide); have a4 := hle ⟨0, -1⟩ (by decide)
  have a5 := hle ⟨1, 1⟩ (by decide); have a6 := hle ⟨-1, -1⟩ (by decide)
  simp only at a1 a2 a3 a4 a5 a6
  have hz' : (x * conj y).re ^ 2 - (x * conj y).re * (x * conj y).im + (x * conj y).im ^ 2 =
      nrm y ^ 2 := hz
  generalize (x * conj y).re = r at *
  generalize (x * conj y).im = i at *
  generalize nrm y = N at *
  nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a4), mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a6)]

/-- The coset over a pair does not depend on the way down: it lies over the pair, it is carried
to that over each neighbour, and unit multiples have the same. -/
theorem cosetOver_spec (n : ℕ) :
    (∀ v, Primitive v → nrm v.2 ≤ n → Over (cosetOver v) v ∧
      ∀ e, nrm e = 1 → cosetOver (e • v) = cosetOver v) ∧
    ∀ u v, Adj u v → nrm u.2 ≤ n → nrm v.2 ≤ n → next (cosetOver u) v = cosetOver v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have below : ∀ x : EInt, nrm x < n → ∃ m < n, nrm x ≤ (m : ℕ) := fun x hx =>
    ⟨(nrm x).toNat, by have := nrm_nonneg x; omega, by omega⟩
  have hover : ∀ u, Primitive u → nrm u.2 < n → Over (cosetOver u) u := fun u hu hlt => by
    obtain ⟨m, hm, hle⟩ := below _ hlt
    exact ((ih m hm).1 u hu hle).1
  have hstep : ∀ u u', Adj u u' → nrm u.2 < n → nrm u'.2 < n →
      next (cosetOver u) u' = cosetOver u' := fun u u' h hu hu' => by
    obtain ⟨m, hm, hle⟩ := below _ hu
    obtain ⟨m', hm', hle'⟩ := below _ hu'
    exact (ih (max m m') (max_lt hm hm')).2 u u' h (hle.trans (by exact_mod_cast le_max_left m m'))
      (hle'.trans (by exact_mod_cast le_max_right m m'))
  have hsm : ∀ u, Primitive u → nrm u.2 < n → ∀ e, nrm e = 1 →
      cosetOver (e • u) = cosetOver u := fun u hu hlt => by
    obtain ⟨m, hm, hle⟩ := below _ hlt
    exact ((ih m hm).1 u hu hle).2
  -- lower neighbours which are neighbours of each other
  have htri : ∀ u u' v, Adj u u' → Adj u v → Adj u' v → nrm u.2 < n → nrm u'.2 < n →
      next (cosetOver u) v = next (cosetOver u') v := fun u u' v h hu hu' hl hl' => by
    rw [← hstep u u' h hl hl', next_next (hover u ⟨u', h.symm⟩ hl) h hu hu']
  -- any two lower neighbours
  have hlow : ∀ v : EInt × EInt, nrm v.2 = n → ∀ u u', Adj u v → Adj u' v → nrm u.2 < n →
      nrm u'.2 < n → next (cosetOver u) v = next (cosetOver u') v := by
    intro v hv u u' hu hu' hl hl'
    have hc := mul_conj_of_nrm (show nrm (det2 u v) = 1 from hu)
    have hc' := mul_conj_of_nrm (show nrm (det2 u' v) = 1 from hu')
    set e := det2 u v * conj (det2 u' v) with hedef
    have he : nrm e = 1 := by rw [nrm_mul, nrm_conj]; simp [show nrm (det2 u v) = 1 from hu,
      show nrm (det2 u' v) = 1 from hu']
    set d := det2 u (e • u') * conj (det2 u v) with hddef
    have hd : e • u' = u + d • v := by
      ext : 1
      · simp only [hddef, hedef, det2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, smul_eq_mul]
          at hc hc' ⊢
        linear_combination (u.1 -
          (u.1 * v.2 - u.2 * v.1) * conj (u'.1 * v.2 - u'.2 * v.1) * u'.1) * hc +
          u.1 * ((u.1 * v.2 - u.2 * v.1) * conj (u.1 * v.2 - u.2 * v.1)) * hc'
      · simp only [hddef, hedef, det2, Prod.smul_fst, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          at hc hc' ⊢
        linear_combination (u.2 -
          (u.1 * v.2 - u.2 * v.1) * conj (u'.1 * v.2 - u'.2 * v.1) * u'.2) * hc +
          u.2 * ((u.1 * v.2 - u.2 * v.1) * conj (u.1 * v.2 - u.2 * v.1)) * hc'
    have hadj : ∀ d : EInt, Adj (u + d • v) v := fun d => by
      show nrm (det2 (u + d • v) v) = 1
      rw [show det2 (u + d • v) v = det2 u v by simp [det2]; ring]
      exact hu
    have hadj' : ∀ d d' : EInt, nrm (d - d') = 1 → Adj (u + d • v) (u + d' • v) := fun d d' h => by
      show nrm (det2 (u + d • v) (u + d' • v)) = 1
      rw [show det2 (u + d • v) (u + d' • v) = (d' - d) * det2 u v by simp [det2]; ring,
        nrm_mul, show nrm (det2 u v) = 1 from hu, mul_one,
        show d' - d = -(d - d') by ring, nrm_neg, h]
    have h0 : u = u + (0 : EInt) • v := by simp
    have hld : nrm (u + d • v).2 < n := by
      rw [← hd, Prod.smul_snd, smul_eq_mul, nrm_mul, he, one_mul]
      exact hl'
    have hd3 : nrm d ≤ 3 := by
      have e1 : nrm (d * v.2) ≤ 2 * nrm (u + d • v).2 + 2 * nrm u.2 := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have e2 : nrm ((u.2 + d * v.2) + u.2) + nrm (d * v.2) =
            2 * nrm (u.2 + d * v.2) + 2 * nrm u.2 := by simp [nrm]; ring
        linarith [nrm_nonneg ((u.2 + d * v.2) + u.2)]
      rw [nrm_mul, hv] at e1
      by_contra hgt
      nlinarith
    rw [← hsm u' ⟨v, hu'.symm⟩ hl' e he, hd]
    rcases cases_of_nrm_le hd3 with hz | h1 | ⟨e₁, e₂, h1, h2, -, h3, hde⟩
    · rw [hz, ← h0]
    · conv_lhs => rw [h0]
      exact htri _ _ v (hadj' 0 d (by rwa [zero_sub, nrm_neg])) (hadj 0) (hadj d)
        (by rwa [← h0]) hld
    · have hmid : nrm (u + e₁ • v).2 < n := by
        have e2 : nrm (u.2 + e₁ * v.2) + nrm (u.2 + e₂ * v.2) + nrm (e₁ + e₂) * nrm v.2 =
            nrm u.2 + nrm (u.2 + (e₁ + e₂) * v.2) + (nrm e₁ + nrm e₂) * nrm v.2 := by
          simp [nrm]; ring
        rw [← hde, h1, h2, h3, hv] at e2
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hld ⊢
        linarith [nrm_nonneg (u.2 + e₂ * v.2)]
      conv_lhs => rw [h0]
      rw [htri (u + (0 : EInt) • v) (u + e₁ • v) v (hadj' 0 e₁ (by rwa [zero_sub, nrm_neg]))
          (hadj 0) (hadj e₁) (by rwa [← h0]) hmid,
        htri (u + e₁ • v) (u + d • v) v
          (hadj' e₁ d (by rw [hde, sub_add_cancel_left, nrm_neg, h2])) (hadj e₁) (hadj d) hmid
          hld]
  have hdown : ∀ v u, Adj u v → nrm v.2 = n → nrm u.2 < n →
      next (cosetOver u) v = cosetOver v := fun v u hu hv hl => by
    have hex : ∃ u, Adj u v ∧ nrm u.2 < nrm v.2 := ⟨u, hu, hv.symm ▸ hl⟩
    rw [cosetOver.eq_1 v, dif_pos hex]
    exact hlow v hv u _ hu hex.choose_spec.1 hl (hv ▸ hex.choose_spec.2)
  have hA : ∀ v, Primitive v → nrm v.2 = n → Over (cosetOver v) v ∧
      ∀ e, nrm e = 1 → cosetOver (e • v) = cosetOver v := fun v hv hn => by
    have hesm : ∀ e, nrm e = 1 → nrm (e • v).2 = n := fun e he => by
      rw [Prod.smul_snd, smul_eq_mul, nrm_mul, he, one_mul, hn]
    by_cases h0 : nrm v.2 = 0
    · have hnone : ∀ w : EInt × EInt, nrm w.2 = 0 → cosetOver w = ((1 : Grp) : Coset) :=
        fun w hw => by
          rw [cosetOver.eq_1 w, dif_neg]
          rintro ⟨u, -, hu⟩
          linarith [nrm_nonneg u.2]
      refine ⟨⟨1, (hnone v h0).symm, ?_⟩, fun e he => ?_⟩
      · obtain ⟨u, hu⟩ := hv
        have h2 : v.2 = 0 := eq_zero_of_nrm h0
        have h1 : nrm v.1 = 1 := by
          have hn2 : nrm (det2 u v) = 1 := hu
          rw [det2, h2, mul_zero, zero_sub, nrm_neg, nrm_mul] at hn2
          exact Int.eq_one_of_mul_eq_one_left (nrm_nonneg _) hn2
        exact ⟨conj v.1, (nrm_conj _).trans h1,
          by simp [mul_comm (conj v.1), mul_conj_of_nrm h1], by simp [h2]⟩
      · rw [hnone v h0, hnone _ ((hesm e he).trans (hn.symm.trans h0))]
    · obtain ⟨u, hu, hlt⟩ := exists_lower hv h0
      rw [hn] at hlt
      refine ⟨hdown v u hu hn hlt ▸ (hover u ⟨v, hu.symm⟩ hlt).next hu, fun e he => ?_⟩
      have hue : Adj u (e • v) := by
        show nrm (det2 u (e • v)) = 1
        rw [show det2 u (e • v) = e * det2 u v by simp [det2]; ring, nrm_mul, he, one_mul]
        exact hu
      rw [← hdown _ u hue (hesm e he) hlt, ← hdown v u hu hn hlt, next_smul _ he]
  refine ⟨fun v hv hle => ?_, fun u v h hu hv => ?_⟩
  · rcases hle.lt_or_eq with hlt | heq
    · exact ⟨hover v hv hlt, hsm v hv hlt⟩
    · exact hA v hv heq
  rcases hu.lt_or_eq with hu' | hu' <;> rcases hv.lt_or_eq with hv' | hv'
  · exact hstep u v h hu' hv'
  · exact hdown v u h hv' hu'
  · rw [← hdown u v h.symm hu' hv', next_next_self (hover v ⟨u, h⟩ hv') h.symm]
  · have h0 : nrm v.2 ≠ 0 := fun e => by
      have hn2 : nrm (det2 u v) = 1 := h
      rw [det2, eq_zero_of_nrm e, eq_zero_of_nrm (show nrm u.2 = 0 by omega)] at hn2
      simp [nrm] at hn2
    obtain ⟨e, he, hlt⟩ := exists_unit_lower (hu'.trans hv'.symm) h0
    set m := u - e • v with hm
    have hlm : nrm m.2 < n := by simpa [hm, hv'] using hlt
    have hmu : Adj m u := by
      show nrm (det2 (u - e • v) u) = 1
      rw [show det2 (u - e • v) u = e * det2 u v by simp [det2]; ring, nrm_mul, he, one_mul]
      exact h
    have hmv : Adj m v := by
      show nrm (det2 (u - e • v) v) = 1
      rw [show det2 (u - e • v) v = det2 u v by simp [det2]; ring]
      exact h
    rw [← hdown u m hmu hu' hlm, ← hdown v m hmv hv' hlm,
      next_next (hover m ⟨u, hmu.symm⟩ hlm) hmu hmv h]

/-! ### Faithfulness -/

/-- The first column of the image. -/
def column (g : Grp) : EInt × EInt := (hom g 0 0, hom g 1 0)

/-- An element lies over its column. -/
theorem over_column (g : Grp) : Over g (column g) :=
  ⟨g, rfl, 1, by decide, (one_mul _).symm, (one_mul _).symm⟩

/-- The coset of an element is the coset over its column. -/
theorem cosetOver_column (g : Grp) : cosetOver (column g) = (g : Coset) := by
  let S : Subgroup Grp :=
    { carrier := {s | ∀ g, cosetOver (column g) = (g : Coset) ↔
        cosetOver (column (g * s)) = ((g * s : Grp) : Coset)}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun {s t} hs ht g => (hs g).trans (by rw [← mul_assoc]; exact ht _)
      inv_mem' := fun {s} hs g => by
        have h := hs (g * s⁻¹)
        rw [inv_mul_cancel_right] at h
        exact h.symm }
  have hA : hom a = matA := lift_a _ _ _
  have hB : hom b = matB := lift_b _ _ _
  have ha : a ∈ S := fun g => by
    have hc : column (g * a) = column g := by
      simp [column, hA, coe_matA, Matrix.mul_apply, Fin.sum_univ_two]
    have hg : ((g * a : Grp) : Coset) = (g : Coset) :=
      QuotientGroup.eq.2 ⟨-1, 0, by simp [shift, _root_.mul_inv_rev]⟩
    rw [hc, hg]
  have hb : b ∈ S := fun g => by
    have hadj : Adj (column g) (column (g * b)) := by
      show nrm _ = 1
      have hd := det_eq (hom g)
      rw [show det2 (column g) (column (g * b)) = ⟨0, -1⟩ by
        simp only [det2, column, map_mul, hB, coe_matB, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply, Fin.sum_univ_two] at hd ⊢
        simp at hd ⊢
        linear_combination (⟨0, -1⟩ : EInt) * hd]
      decide
    have hnext : next (g : Coset) (column (g * b)) = ((g * b : Grp) : Coset) := by
      rw [next_coe (over_column g).col hadj]
      have hc : coord (hom g) (column (g * b)) = ⟨1, 1⟩ := by
        have hl : loc (hom g) (column (g * b)) = (1, ⟨0, -1⟩) := by
          have hd := det_eq (hom g)
          simp only [loc, column, map_mul, hB, coe_matB, Matrix.SpecialLinearGroup.coe_mul,
            Matrix.mul_apply, Fin.sum_univ_two] at hd ⊢
          simp at hd ⊢
          constructor
          · linear_combination hd
          · linear_combination (⟨0, -1⟩ : EInt) * hd
        rw [coord, hl]
        decide
      rw [hc, show toNeighbour ⟨1, 1⟩ = shift 0 0 * b from rfl, shift_zero, one_mul]
    constructor <;> intro h
    · have := (cosetOver_spec ((nrm (column g).2).toNat + (nrm (column (g * b)).2).toNat)).2 _ _
        hadj (by omega) (by omega)
      rw [← this, h, hnext]
    · have := (cosetOver_spec ((nrm (column g).2).toNat + (nrm (column (g * b)).2).toNat)).2 _ _
        hadj.symm (by omega) (by omega)
      rw [← this, h, ← hnext, next_next_self (over_column g) hadj]
  have htop : S = ⊤ := by
    refine top_unique ?_
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ha
    · exact hb
  have h1 : cosetOver (column 1) = ((1 : Grp) : Coset) := by
    rw [cosetOver.eq_1, dif_neg]
    rintro ⟨u, -, hu⟩
    simp [column, nrm] at hu
    linarith [nrm_nonneg u.2, show nrm u.2 = u.2.re ^ 2 - u.2.re * u.2.im + u.2.im ^ 2 from rfl]
  simpa using ((htop ▸ Subgroup.mem_top g : g ∈ S) 1).1 h1

/-- **Riley's representation is faithful in `PSL₂`**: only the unit element of the group has the
image `1` or `-1`. -/
theorem eq_one_of_eq_one_or_eq_neg_one {g : Grp} (h : hom g = 1 ∨ hom g = -1) : g = 1 := by
  have hc : column g = column 1 ∨ column g = (-1 : EInt) • column 1 := by
    rcases h with h | h
    · exact Or.inl (by simp [column, h])
    · exact Or.inr (by simp [column, h])
  have hg : (g : Coset) = ((1 : Grp) : Coset) := by
    rw [← cosetOver_column g, ← cosetOver_column 1]
    rcases hc with hc | hc <;> rw [hc]
    refine ((cosetOver_spec 0).1 _ ⟨(0, 1), ?_⟩ ?_).2 _ (by decide)
    · simp [Adj, det2, column, nrm]
    · simp [column, nrm]
  obtain ⟨n, m, hnm⟩ := QuotientGroup.eq.1 hg.symm
  rw [inv_one, one_mul] at hnm
  subst hnm
  obtain ⟨-, -, h01, -⟩ := isShift_shift n m
  have ht : translation n m = 0 := by
    rcases h with h | h <;> rw [h] at h01 <;> simpa using h01.symm
  have hm : m = 0 := by
    have := congrArg QuadraticAlgebra.im ht
    simpa [translation] using this
  have hn : n = 0 := by
    have := congrArg QuadraticAlgebra.re ht
    simpa [translation, hm] using this
  rw [hn, hm, shift_zero]

end FigureEightPresentation.Faithful
