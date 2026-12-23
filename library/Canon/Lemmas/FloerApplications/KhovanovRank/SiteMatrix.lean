/-
Products over sites of square matrices.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators

/-!
# Matrices on a product of sites

Given finitely many sites, each with its own finite type of slots, square matrices at the sites
give a matrix on the tuples of slots, the product of the entries.  Products are taken site by
site, a scalar factors out at every site, and matrices at different sites commute.

## Main declarations

* `Matrix.piProd`: the matrix of a family of matrices at the sites.
* `Matrix.site`: the matrix of one site.
-/

open Finset Function

namespace Matrix

variable {ι R : Type*} [Fintype ι] [CommRing R] {S : ι → Type*}

/-- The matrix on tuples of slots whose entries are the products of the entries at the sites. -/
def piProd (M : ∀ i, Matrix (S i) (S i) R) : Matrix (∀ i, S i) (∀ i, S i) R :=
  of fun a b => ∏ i, M i (a i) (b i)

/-- The entries of `piProd`. -/
theorem piProd_apply (M : ∀ i, Matrix (S i) (S i) R) (a b : ∀ i, S i) :
    piProd M a b = ∏ i, M i (a i) (b i) := rfl

/-- Scalars at the sites factor out. -/
theorem piProd_smul (c : ι → R) (M : ∀ i, Matrix (S i) (S i) R) :
    piProd (fun i => c i • M i) = (∏ i, c i) • piProd M := by
  ext a b
  simp [piProd_apply, prod_mul_distrib]

variable [DecidableEq ι]

/-- `piProd` is additive at every site. -/
theorem piProd_update_add (M : ∀ i, Matrix (S i) (S i) R) (i : ι) (A B : Matrix (S i) (S i) R) :
    piProd (update M i (A + B)) = piProd (update M i A) + piProd (update M i B) := by
  ext a b
  have h : ∀ C : Matrix (S i) (S i) R,
      piProd (update M i C) a b = C (a i) (b i) * ∏ j ∈ univ.erase i, M j (a j) (b j) := fun C => by
    rw [piProd_apply, ← mul_prod_erase univ _ (mem_univ i), update_self]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.1 hj).1])
  rw [add_apply, h, h, h, add_apply, add_mul]

variable [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

omit [∀ i, DecidableEq (S i)] in
/-- Products are taken site by site. -/
theorem piProd_mul (M N : ∀ i, Matrix (S i) (S i) R) :
    piProd M * piProd N = piProd fun i => M i * N i := by
  ext a b
  simp only [mul_apply, piProd_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i c => M i (a i) c * N i c (b i)).symm

omit [DecidableEq ι] [∀ i, Fintype (S i)] in
/-- The product of the unit matrices is the unit matrix. -/
theorem piProd_one : piProd (fun i => (1 : Matrix (S i) (S i) R)) = 1 := by
  ext a b
  rw [piProd_apply]
  by_cases h : a = b
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h]
    exact prod_eq_zero (mem_univ i) (one_apply_ne hi)

omit [DecidableEq ι] [∀ i, Fintype (S i)] in
/-- The product of scalar matrices is scalar. -/
theorem piProd_smul_one (c : ι → R) :
    piProd (fun i => c i • (1 : Matrix (S i) (S i) R)) = (∏ i, c i) • 1 := by
  rw [piProd_smul, piProd_one]

/-- The matrix that is `A` at the site `i` and the identity elsewhere. -/
def site (i : ι) (A : Matrix (S i) (S i) R) : Matrix (∀ i, S i) (∀ i, S i) R :=
  piProd (update (fun _ => 1) i A)

omit [∀ i, Fintype (S i)] in
/-- `site` is additive. -/
theorem site_add (i : ι) (A B : Matrix (S i) (S i) R) : site i (A + B) = site i A + site i B :=
  piProd_update_add _ i A B

omit [∀ i, Fintype (S i)] in
/-- `site` of the identity. -/
theorem site_one (i : ι) : site i (1 : Matrix (S i) (S i) R) = 1 := by
  rw [site, update_eq_self, piProd_one]

omit [∀ i, Fintype (S i)] in
/-- `site` of a scalar. -/
theorem site_smul_one (i : ι) (c : R) : site i (c • (1 : Matrix (S i) (S i) R)) = c • 1 := by
  have h : update (fun j => (1 : Matrix (S j) (S j) R)) i (c • 1) =
      fun j => (if j = i then c else 1) • (1 : Matrix (S j) (S j) R) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [site, h, piProd_smul_one, prod_ite_eq' univ i fun _ => c, if_pos (mem_univ i)]

/-- Multiplication by `site` on the right changes one site. -/
theorem piProd_mul_site (M : ∀ i, Matrix (S i) (S i) R) (i : ι) (A : Matrix (S i) (S i) R) :
    piProd M * site i A = piProd (update M i (M i * A)) := by
  rw [site, piProd_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Multiplication by `site` on the left changes one site. -/
theorem site_mul_piProd (M : ∀ i, Matrix (S i) (S i) R) (i : ι) (A : Matrix (S i) (S i) R) :
    site i A * piProd M = piProd (update M i (A * M i)) := by
  rw [site, piProd_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- `site` is multiplicative. -/
theorem site_mul (i : ι) (A B : Matrix (S i) (S i) R) : site i (A * B) = site i A * site i B := by
  rw [show site i A * site i B = piProd _ * site i B from rfl, piProd_mul_site, update_self,
    update_idem]
  rfl

/-- Matrices at different sites commute. -/
theorem site_mul_comm {i j : ι} (h : i ≠ j) (A : Matrix (S i) (S i) R) (B : Matrix (S j) (S j) R) :
    site i A * site j B = site j B * site i A := by
  rw [show site i A * site j B = piProd _ * site j B from rfl, piProd_mul_site,
    show site j B * site i A = site j B * piProd _ from rfl, site_mul_piProd,
    update_of_ne h.symm, one_mul, mul_one]

end Matrix
