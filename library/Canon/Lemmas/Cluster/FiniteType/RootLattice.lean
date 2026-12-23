import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Roots of a positive symmetrizable Cartan matrix

A positive definite symmetrized Cartan matrix gives the lattice of integer vectors an even
symmetric form. A root is a vector `v` whose square divides `2 d i * v i` for all `i`. With this
definition the roots are visibly stable under the reflections in roots, and a root cannot have
both positive and negative coordinates, as each part would have a square at least as large as
the whole. This is what the finite type classification of cluster algebras uses.

## Main declarations

* `Cluster.PosCartan`: the matrix and its symmetrizer.
* `Cluster.PosCartan.euler`: the Euler form of an ordering of the indices.
* `Cluster.PosCartan.IsRoot`: the roots.
* `Cluster.PosCartan.IsRoot.isPosVec_or_isNegVec`: sign-coherence of the roots.
* `Cluster.PosCartan.finite_setOf_isRoot`: there are finitely many roots.
-/

namespace Cluster

open Finset

/-- An integer matrix with `2` on the diagonal and non-positive entries elsewhere, with a
symmetrizer that makes it positive definite. -/
structure PosCartan (ι : Type*) [Fintype ι] where
  /-- The matrix. -/
  A : Matrix ι ι ℤ
  /-- The symmetrizer. -/
  d : ι → ℤ
  /-- The diagonal entries are `2`. -/
  diag : ∀ i, A i i = 2
  /-- The other entries are non-positive. -/
  offDiag : ∀ i j, i ≠ j → A i j ≤ 0
  /-- The symmetrizer is positive. -/
  d_pos : ∀ i, 0 < d i
  /-- The symmetrizer makes the matrix symmetric. -/
  symm : ∀ i j, d i * A i j = d j * A j i
  /-- The symmetrized matrix is positive definite. -/
  posDef : ∀ x : ι → ℤ, x ≠ 0 → 0 < ∑ i, x i * (d i * ∑ j, A i j * x j)

variable {ι : Type*}

/-- An integer vector is positive when it is non-zero with non-negative entries. -/
def IsPosVec (x : ι → ℤ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ x ≠ 0

/-- An integer vector is negative when its opposite is positive. -/
def IsNegVec (x : ι → ℤ) : Prop :=
  IsPosVec (-x)

/-- The opposite of a vector is negative exactly when the vector is positive. -/
@[simp]
theorem isNegVec_neg {x : ι → ℤ} : IsNegVec (-x) ↔ IsPosVec x := by
  rw [IsNegVec, neg_neg]

/-- The opposite of a vector is positive exactly when the vector is negative. -/
theorem isPosVec_neg {x : ι → ℤ} : IsPosVec (-x) ↔ IsNegVec x := Iff.rfl

/-- A positive vector is not negative. -/
theorem IsPosVec.not_isNegVec {x : ι → ℤ} (h : IsPosVec x) : ¬ IsNegVec x := fun h' =>
  h.2 (funext fun i => le_antisymm (by simpa using h'.1 i) (h.1 i))

/-- A positive vector plus a non-negative multiple of another one is positive. -/
theorem IsPosVec.add_smul {x y : ι → ℤ} (hx : IsPosVec x) (hy : IsPosVec y) {c : ℤ} (hc : 0 ≤ c) :
    IsPosVec (x + c • y) := by
  refine ⟨fun i => ?_, fun h => hx.2 (funext fun i => ?_)⟩
  · have := mul_nonneg hc (hy.1 i)
    have := hx.1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · have h0 := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
    have := mul_nonneg hc (hy.1 i)
    have := hx.1 i
    linarith

namespace PosCartan

variable [Fintype ι] (M : PosCartan ι)

/-- The value of the simple coroot of `i` on a vector. -/
def coroot (i : ι) : (ι → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ j, M.A i j * x j
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' c x := by simp [mul_sum, mul_left_comm]

/-- The symmetric form of the symmetrized matrix. -/
def form (x y : ι → ℤ) : ℤ :=
  ∑ i, x i * (M.d i * M.coroot i y)

/-- The form is symmetric. -/
theorem form_comm (x y : ι → ℤ) : M.form x y = M.form y x := by
  simp only [form, coroot, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    linear_combination (x j * y i) * M.symm j i

/-- The form is linear in the second variable. -/
theorem form_add_smul (x y z : ι → ℤ) (c : ℤ) :
    M.form x (y + c • z) = M.form x y + c * M.form x z := by
  simp only [form, map_add, map_smul, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The form is linear in the first variable. -/
theorem add_smul_form (x y z : ι → ℤ) (c : ℤ) :
    M.form (x + c • z) y = M.form x y + c * M.form z y := by
  rw [M.form_comm, form_add_smul, M.form_comm x, M.form_comm z]

/-- The form is odd in the second variable. -/
theorem form_neg (x y : ι → ℤ) : M.form x (-y) = -M.form x y := by
  simp [form, sum_neg_distrib]

/-- The form does not change when both variables change their signs. -/
theorem form_neg_neg (x y : ι → ℤ) : M.form (-x) (-y) = M.form x y := by
  rw [form_neg, M.form_comm, form_neg, neg_neg, M.form_comm]

/-- The form is positive on the non-zero vectors. -/
theorem form_self_pos {x : ι → ℤ} (hx : x ≠ 0) : 0 < M.form x x :=
  M.posDef x hx

/-- The form is non-negative on every vector. -/
theorem form_self_nonneg (x : ι → ℤ) : 0 ≤ M.form x x := by
  by_cases h : x = 0
  · simp [h, form]
  · exact (M.form_self_pos h).le

/-- A vector on which all coroots vanish is zero. -/
theorem eq_zero_of_coroot {x : ι → ℤ} (h : ∀ i, M.coroot i x = 0) : x = 0 := by
  by_contra hx
  exact (M.form_self_pos hx).ne' (sum_eq_zero fun i _ => by rw [h i]; ring)

section Euler

variable [DecidableEq ι] (r : ι → ℕ)

/-- The matrix of the Euler form of the ordering `r` of the indices: the symmetrized matrix below
the diagonal and half of it on the diagonal. -/
def eulerMatrix (i j : ι) : ℤ :=
  if i = j then M.d i else if r j < r i then M.d i * M.A i j else 0

/-- The Euler form of the ordering `r`. -/
def euler (x y : ι → ℤ) : ℤ :=
  ∑ i, ∑ j, x i * M.eulerMatrix r i j * y j

/-- The Euler form is linear in the second variable. -/
theorem euler_add_smul (x y z : ι → ℤ) (c : ℤ) :
    M.euler r x (y + c • z) = M.euler r x y + c * M.euler r x z := by
  simp only [euler, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The Euler form is linear in the first variable. -/
theorem add_smul_euler (x y z : ι → ℤ) (c : ℤ) :
    M.euler r (x + c • z) y = M.euler r x y + c * M.euler r z y := by
  simp only [euler, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The Euler form is odd in the first variable. -/
@[simp]
theorem neg_euler (x y : ι → ℤ) : M.euler r (-x) y = -M.euler r x y := by
  simp [euler, sum_neg_distrib]

/-- The Euler form is odd in the second variable. -/
@[simp]
theorem euler_neg (x y : ι → ℤ) : M.euler r x (-y) = -M.euler r x y := by
  simp [euler, sum_neg_distrib]

variable {r}

/-- The symmetrization of the Euler form is the form of the matrix. -/
theorem euler_add_euler (hr : r.Injective) (x y : ι → ℤ) :
    M.euler r x y + M.euler r y x = M.form x y := by
  simp only [euler, form, coroot, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
  rw [sum_comm (f := fun i j => y i * M.eulerMatrix r i j * x j), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp only [eulerMatrix, if_true, M.diag]
    ring
  · rcases (hr.ne hij).lt_or_gt with h | h
    · rw [eulerMatrix, eulerMatrix, if_neg hij, if_neg h.not_gt, if_neg (Ne.symm hij), if_pos h]
      linear_combination (x i * y j) * M.symm j i
    · rw [eulerMatrix, eulerMatrix, if_neg hij, if_pos h, if_neg (Ne.symm hij), if_neg h.not_gt]
      ring

/-- Twice the Euler form of a vector with itself is the form. -/
theorem two_mul_euler_self (hr : r.Injective) (x : ι → ℤ) :
    2 * M.euler r x x = M.form x x := by
  rw [← M.euler_add_euler hr, two_mul]

/-- An entry of the Euler matrix is a multiple of the symmetrizer of its row and of that of its
column. -/
theorem dvd_eulerMatrix (i j : ι) :
    M.d i ∣ M.eulerMatrix r i j ∧ M.d j ∣ M.eulerMatrix r i j := by
  rw [eulerMatrix]
  split_ifs with h h'
  · subst h; exact ⟨dvd_rfl, dvd_rfl⟩
  · exact ⟨dvd_mul_right _ _, M.symm i j ▸ dvd_mul_right _ _⟩
  · exact ⟨dvd_zero _, dvd_zero _⟩

end Euler

/-- A vector is a root when its square is positive and divides `2 d i` times each coordinate. -/
def IsRoot (v : ι → ℤ) : Prop :=
  0 < M.form v v ∧ ∀ i, M.form v v ∣ 2 * M.d i * v i

variable {M}

/-- A root is not zero. -/
theorem IsRoot.ne_zero {v : ι → ℤ} (h : M.IsRoot v) : v ≠ 0 := fun h0 => by
  simpa [h0, form] using h.1

/-- The opposite of a root is a root. -/
theorem IsRoot.neg {v : ι → ℤ} (h : M.IsRoot v) : M.IsRoot (-v) := by
  refine ⟨by rw [form_neg_neg]; exact h.1, fun i => ?_⟩
  rw [form_neg_neg, Pi.neg_apply, mul_neg, dvd_neg]
  exact h.2 i

variable (M) in
/-- The multiple of the root `x` that the reflection in `x` subtracts from `y`. -/
def reflCoeff (x y : ι → ℤ) : ℤ :=
  2 * M.form x y / M.form x x

variable (M) in
/-- The reflection in the root `x`. -/
def reflect (x y : ι → ℤ) : ι → ℤ :=
  y + (-M.reflCoeff x y) • x

section Dvd

variable [DecidableEq ι] {r : ι → ℕ} {v : ι → ℤ} (h : M.IsRoot v) (y : ι → ℤ)
include h

/-- The square of a root divides twice each value of the Euler form at the root on the left. -/
theorem IsRoot.dvd_euler_left : M.form v v ∣ 2 * M.euler r v y := by
  rw [euler, mul_sum]
  refine dvd_sum fun i _ => ?_
  rw [mul_sum]
  refine dvd_sum fun j _ => ?_
  obtain ⟨c, hc⟩ := (M.dvd_eulerMatrix (r := r) i j).1
  rw [hc, show 2 * (v i * (M.d i * c) * y j) = 2 * M.d i * v i * (c * y j) by ring]
  exact (h.2 i).mul_right _

/-- The square of a root divides twice each value of the Euler form at the root on the right. -/
theorem IsRoot.dvd_euler_right : M.form v v ∣ 2 * M.euler r y v := by
  rw [euler, mul_sum]
  refine dvd_sum fun i _ => ?_
  rw [mul_sum]
  refine dvd_sum fun j _ => ?_
  obtain ⟨c, hc⟩ := (M.dvd_eulerMatrix (r := r) i j).2
  rw [hc, show 2 * (y i * (M.d j * c) * v j) = 2 * M.d j * v j * (c * y i) by ring]
  exact (h.2 j).mul_right _

end Dvd

/-- The square of a root divides twice each of its products. -/
theorem IsRoot.dvd_form {v : ι → ℤ} (h : M.IsRoot v) (y : ι → ℤ) :
    M.form v v ∣ 2 * M.form v y := by
  classical
  have hr : (fun i => (Fintype.equivFin ι i : ℕ)).Injective :=
    Fin.val_injective.comp (Fintype.equivFin ι).injective
  rw [← M.euler_add_euler hr v y, mul_add]
  exact dvd_add (h.dvd_euler_left y) (h.dvd_euler_right y)

/-- The defining equation of the coefficient of a reflection. -/
theorem IsRoot.reflCoeff_mul {x : ι → ℤ} (h : M.IsRoot x) (y : ι → ℤ) :
    M.reflCoeff x y * M.form x x = 2 * M.form x y :=
  Int.ediv_mul_cancel (h.dvd_form y)

/-- A reflection in a root preserves the square. -/
theorem IsRoot.form_reflect {x : ι → ℤ} (h : M.IsRoot x) (y : ι → ℤ) :
    M.form (M.reflect x y) (M.reflect x y) = M.form y y := by
  rw [reflect, form_add_smul, add_smul_form, add_smul_form, M.form_comm y x]
  linear_combination M.reflCoeff x y * h.reflCoeff_mul y

/-- A reflection in a root sends roots to roots. -/
theorem IsRoot.reflect {x y : ι → ℤ} (hx : M.IsRoot x) (hy : M.IsRoot y) :
    M.IsRoot (M.reflect x y) := by
  refine ⟨by rw [hx.form_reflect]; exact hy.1, fun i => ?_⟩
  rw [hx.form_reflect]
  obtain ⟨t, ht⟩ := hx.2 i
  have h1 : M.form y y ∣ 2 * M.form x y := M.form_comm x y ▸ hy.dvd_form x
  rw [PosCartan.reflect, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    show 2 * M.d i * (-M.reflCoeff x y * x i) = -(2 * M.form x y * t) by
      linear_combination -M.reflCoeff x y * ht - t * hx.reflCoeff_mul y]
  exact dvd_add (hy.2 i) (h1.mul_right t).neg_right

/-- Every root is a positive or a negative vector. -/
theorem IsRoot.isPosVec_or_isNegVec {v : ι → ℤ} (h : M.IsRoot v) :
    IsPosVec v ∨ IsNegVec v := by
  classical
  by_contra hc
  rw [not_or, IsPosVec, IsNegVec, IsPosVec] at hc
  simp only [h.ne_zero, ne_eq, neg_eq_zero, not_false_eq_true, and_true, not_forall, not_le,
    Pi.neg_apply, neg_neg_iff_pos] at hc
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
  set p : ι → ℤ := fun i => max (v i) 0
  set m : ι → ℤ := fun i => max (-v i) 0
  have hv : v = p + (-1 : ℤ) • m := funext fun i => by
    simp only [p, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
  have hpm : M.form p m ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    simp only [coroot, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
    refine sum_nonpos fun j _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · rcases le_total (v i) 0 with h0 | h0 <;> simp [p, m, h0]
    · have h1 : (0 : ℤ) ≤ p i * M.d i * m j :=
        mul_nonneg (mul_nonneg (le_max_right _ _) (M.d_pos i).le) (le_max_right _ _)
      nlinarith [M.offDiag i j hij]
  have hr : (fun i => (Fintype.equivFin ι i : ℕ)).Injective :=
    Fin.val_injective.comp (Fintype.equivFin ι).injective
  have hdvd : ∀ u : ι → ℤ, (∀ i, u i = v i ∨ u i = -v i ∨ u i = 0) → M.form v v ∣ M.form u u := by
    intro u hu
    conv_rhs => rw [← M.two_mul_euler_self hr u, euler, mul_sum]
    refine dvd_sum fun i _ => ?_
    rw [mul_sum]
    refine dvd_sum fun j _ => ?_
    obtain ⟨c, hc⟩ := (M.dvd_eulerMatrix (r := fun i => (Fintype.equivFin ι i : ℕ)) i j).1
    rw [hc, show 2 * (u i * (M.d i * c) * u j) = 2 * M.d i * u i * (c * u j) by ring]
    refine Dvd.dvd.mul_right ?_ _
    rcases hu i with e | e | e <;> rw [e]
    · exact h.2 i
    · rw [mul_neg, dvd_neg]; exact h.2 i
    · rw [mul_zero]; exact dvd_zero _
  have hp : p ≠ 0 := fun h0 => by have := congrFun h0 b; simp [p] at this; omega
  have hm : m ≠ 0 := fun h0 => by have := congrFun h0 a; simp [m] at this; omega
  have h1 := Int.le_of_dvd (M.form_self_pos hp) (hdvd p fun i => by simp only [p]; omega)
  have h2 := Int.le_of_dvd (M.form_self_pos hm) (hdvd m fun i => by simp only [m]; omega)
  have h3 : M.form v v = M.form p p - 2 * M.form p m + M.form m m := by
    conv_lhs => rw [hv]
    rw [form_add_smul, add_smul_form, add_smul_form, M.form_comm m p]
    ring
  linarith [h.1]

section Simple

variable [DecidableEq ι]

variable (ι) in
/-- The simple root of an index. -/
def simpleRoot (i : ι) : ι → ℤ :=
  Pi.single i 1

omit [Fintype ι] in
/-- The simple roots are positive. -/
theorem isPosVec_simpleRoot (i : ι) : IsPosVec (simpleRoot ι i) := by
  refine ⟨fun j => ?_, fun h => ?_⟩
  · rcases eq_or_ne j i with rfl | hj <;> simp [simpleRoot, *]
  · simpa [simpleRoot] using congrFun h i

variable (M)

/-- The coroot of `i` at the simple root of `j` is the entry of the matrix. -/
@[simp]
theorem coroot_simpleRoot (i j : ι) : M.coroot i (simpleRoot ι j) = M.A i j := by
  simp [coroot, simpleRoot, Pi.single_apply]

/-- The form at a simple root is the symmetrized coroot. -/
theorem form_simpleRoot (i : ι) (x : ι → ℤ) :
    M.form (simpleRoot ι i) x = M.d i * M.coroot i x := by
  simp [form, simpleRoot, Pi.single_apply]

/-- The square of a simple root. -/
theorem form_simpleRoot_self (i : ι) :
    M.form (simpleRoot ι i) (simpleRoot ι i) = 2 * M.d i := by
  rw [form_simpleRoot, coroot_simpleRoot, M.diag]; ring

/-- The simple roots are roots. -/
theorem isRoot_simpleRoot (i : ι) : M.IsRoot (simpleRoot ι i) := by
  refine ⟨by rw [form_simpleRoot_self]; linarith [M.d_pos i], fun j => ?_⟩
  rw [form_simpleRoot_self]
  rcases eq_or_ne j i with rfl | hj <;> simp [simpleRoot, *]

/-- The simple reflection of the index `i`. -/
def refl (i : ι) : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) :=
  LinearEquiv.ofInvolutive (LinearMap.id - (M.coroot i).smulRight (simpleRoot ι i)) fun x => by
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smulRight_apply, map_sub,
      map_smul, coroot_simpleRoot, M.diag]
    module

/-- The formula for a simple reflection. -/
theorem refl_apply (i : ι) (x : ι → ℤ) : M.refl i x = x - M.coroot i x • simpleRoot ι i := rfl

/-- A simple reflection is its own inverse. -/
@[simp]
theorem refl_refl (i : ι) (x : ι → ℤ) : M.refl i (M.refl i x) = x :=
  (M.refl i).left_inv x

/-- A simple reflection changes the sign of its simple root. -/
@[simp]
theorem refl_simpleRoot_self (i : ι) : M.refl i (simpleRoot ι i) = -simpleRoot ι i := by
  rw [refl_apply, coroot_simpleRoot, M.diag]
  module

/-- A simple reflection changes only the coordinate of its index. -/
theorem refl_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → ℤ) : M.refl i x j = x j := by
  simp [refl_apply, simpleRoot, h]

/-- A simple reflection is the reflection in its simple root. -/
theorem refl_eq_reflect (i : ι) (x : ι → ℤ) : M.refl i x = M.reflect (simpleRoot ι i) x := by
  rw [reflect, reflCoeff, form_simpleRoot_self, form_simpleRoot, ← mul_assoc,
    Int.mul_ediv_cancel_left _ (mul_ne_zero two_ne_zero (M.d_pos i).ne'), refl_apply]
  module

variable {M}

/-- A simple reflection sends roots to roots. -/
theorem IsRoot.refl {v : ι → ℤ} (h : M.IsRoot v) (i : ι) : M.IsRoot (M.refl i v) := by
  rw [refl_eq_reflect]
  exact (M.isRoot_simpleRoot i).reflect h

/-- A root with one non-zero coordinate only is a simple root or its opposite. -/
theorem IsRoot.eq_simpleRoot {v : ι → ℤ} (h : M.IsRoot v) {i : ι} (hi : ∀ j, j ≠ i → v j = 0) :
    v = simpleRoot ι i ∨ v = -simpleRoot ι i := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v = (0 : ι → ℤ) + m • simpleRoot ι i :=
    ⟨v i, funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [simpleRoot]
      · simp [simpleRoot, hj, hi j hj]⟩
  have h0 : m ≠ 0 := fun h0 => h.ne_zero (by simp [hm, h0])
  have hf : M.form v v = (2 * M.d i * m) * m := by
    rw [hm, form_add_smul, add_smul_form, add_smul_form, form_simpleRoot_self]
    simp [form]
    ring
  have hv : v i = m := by simp [hm, simpleRoot]
  have h1 := h.2 i
  rw [hf, hv] at h1
  have h2 : (2 * M.d i * m) * m ∣ (2 * M.d i * m) * 1 := by simpa using h1
  have h3 : m ∣ 1 := (mul_dvd_mul_iff_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (M.d_pos i).ne') h0)).1 h2
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h3) with rfl | rfl <;> simp [hm]

/-- A positive root other than a simple one stays positive under that simple reflection. -/
theorem IsRoot.isPosVec_refl {v : ι → ℤ} (h : M.IsRoot v) (hp : IsPosVec v) {i : ι}
    (hv : v ≠ simpleRoot ι i) : IsPosVec (M.refl i v) := by
  refine (h.refl i).isPosVec_or_isNegVec.resolve_right fun hn => ?_
  rcases h.eq_simpleRoot (i := i) (fun j hj => le_antisymm
    (by simpa [M.refl_apply_of_ne hj] using hn.1 j) (hp.1 j)) with e | e
  · exact hv e
  · exact (isPosVec_simpleRoot i).not_isNegVec (isPosVec_neg.1 (e ▸ hp))

/-- The square of every root is the square of a simple root. -/
theorem IsRoot.exists_form_eq {v : ι → ℤ} (h : M.IsRoot v) :
    ∃ i, M.form v v = 2 * M.d i := by
  suffices key : ∀ (n : ℕ) (v : ι → ℤ), M.IsRoot v → IsPosVec v → ∑ i, v i < n →
      ∃ i, M.form v v = 2 * M.d i by
    rcases h.isPosVec_or_isNegVec with hp | hn
    · exact key ((∑ i, v i).toNat + 1) v h hp (by push_cast; omega)
    · obtain ⟨i, hi⟩ := key ((∑ i, (-v) i).toNat + 1) (-v) h.neg hn (by push_cast; omega)
      exact ⟨i, by rwa [form_neg_neg] at hi⟩
  intro n
  induction n with
  | zero =>
    intro v _ hp hlt
    have : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => hp.1 i
    simp at hlt
    omega
  | succ n ih =>
    intro v h hp hlt
    obtain ⟨i, hi⟩ : ∃ i, 0 < M.coroot i v := by
      by_contra hc
      push Not at hc
      refine (M.form_self_pos h.ne_zero).not_ge (sum_nonpos fun i _ => ?_)
      exact mul_nonpos_of_nonneg_of_nonpos (hp.1 i)
        (mul_nonpos_of_nonneg_of_nonpos (M.d_pos i).le (hc i))
    rcases eq_or_ne v (simpleRoot ι i) with rfl | hv
    · exact ⟨i, M.form_simpleRoot_self i⟩
    obtain ⟨j, hj⟩ := ih _ (h.refl i) (h.isPosVec_refl hp hv) (by
      have : ∑ p, M.refl i v p = (∑ p, v p) - M.coroot i v := by
        simp [refl_apply, simpleRoot, Pi.single_apply, sum_sub_distrib]
      push_cast at hlt
      omega)
    rw [refl_eq_reflect, (M.isRoot_simpleRoot i).form_reflect] at hj
    exact ⟨j, hj⟩

end Simple

variable (M)

/-- There are finitely many roots. -/
theorem finite_setOf_isRoot : {x | M.IsRoot x}.Finite := by
  classical
  let C : ℤ := ∑ i, 2 * M.d i
  let f : (ι → ℤ) → ι → ℤ := fun x i => M.form (simpleRoot ι i) x
  have hinj : f.Injective := fun x y h => sub_eq_zero.mp <| M.eq_zero_of_coroot fun i => by
    have h1 : M.form (simpleRoot ι i) x = M.form (simpleRoot ι i) y := congrFun h i
    rw [form_simpleRoot, form_simpleRoot] at h1
    rw [map_sub, mul_left_cancel₀ (M.d_pos i).ne' h1, sub_self]
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (Set.Finite.pi' fun _ : ι => Set.finite_Icc (-C) C).subset ?_
  rintro _ ⟨x, hx, rfl⟩ i
  have hd : ∀ p, 2 * M.d p ≤ C := fun p =>
    single_le_sum (f := fun p => 2 * M.d p) (fun q _ => by linarith [M.d_pos q]) (mem_univ p)
  obtain ⟨j, hj⟩ := IsRoot.exists_form_eq (M := M) hx
  have key : ∀ c : ℤ, 0 ≤ M.form x x + 2 * c * M.form (simpleRoot ι i) x +
      c ^ 2 * M.form (simpleRoot ι i) (simpleRoot ι i) := by
    intro c
    have h0 := M.form_self_nonneg (x + c • simpleRoot ι i)
    rw [form_add_smul, add_smul_form, add_smul_form, M.form_comm x (simpleRoot ι i)] at h0
    linarith
  have k1 := key 1
  have k2 := key (-1)
  have := hd i
  have := hd j
  have := M.form_simpleRoot_self i
  simp only [Set.mem_Icc, f]
  constructor <;> linarith

end PosCartan

end Cluster
