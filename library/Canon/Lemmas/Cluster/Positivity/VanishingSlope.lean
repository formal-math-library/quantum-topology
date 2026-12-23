/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.Exponents
import Canon.Lemmas.Cluster.Positivity.Sorting
import Canon.Lemmas.Cluster.Scattering.Crossings

/-!
# The slope at a special point of a hyperplane

Let `y` be generic on the hyperplane of `n` and `z = y + T p*(n)`. The degrees vanishing at `z`
span at most a plane, and on them the quotient of `-⟨·, p*(n)⟩` by the degree is a slope: its
differences are positive multiples of the pairing.

## Main definitions

* `Cluster.exponentPoint`: the exponent of a degree as a point.
* `Cluster.vanishingSlope`: the slope on the degrees that vanish at such a point.

## Main statements

* `Cluster.eq_of_degreePairing_mul_eq`: different primitive degrees have different slopes.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open Positivity (Slope classicalForm classicalForm_normal classicalForm_expo)

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

omit [Fintype ι] in
/-- Finitely many degrees have bounded size. -/
theorem finite_degree_le (N : ℕ) : {ν : ex →₀ ℕ | ν.degree ≤ N}.Finite := by
  classical
  exact (Finset.finite_toSet (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : ex => N))).subset
    fun ν hν => Finset.mem_Iic.2 fun i => (Finsupp.le_degree i ν).trans hν

/-- The value of the covector of a degree on an exponent is the height. -/
theorem wallNormal_dotProduct (v : ex →₀ ℕ) (x : ι → ℤ) : wallNormal v ⬝ᵥ x = wallHeight v x :=
  dotProduct_comm _ _

/-- The height at the exponent with all coordinates one is the degree. -/
theorem wallHeight_one (v : ex →₀ ℕ) : wallHeight v (fun _ : ι => (1 : ℤ)) = v.degree := by
  simp [wallHeight, dotProduct_wallNormal_eq, Finsupp.degree_eq_sum]

/-- The value of a difference of multiples of covectors. -/
theorem intPairing_zsmul_sub (a b : ℤ) (c c' : ι → ℤ) (x : ι → ℝ) :
    intPairing (a • c - b • c') x = a * intPairing c x - b * intPairing c' x := by
  rw [← intPairing_zsmul_left, ← intPairing_zsmul_left]
  simp [intPairing, dotProduct, sub_mul, Finset.sum_sub_distrib]

variable {B : Matrix ι ex ℤ}

/-- The exponent of `n` as a point. -/
abbrev exponentPoint (B : Matrix ι ex ℤ) (n : ex →₀ ℕ) : ι → ℝ :=
  fun i => (wallExponent B n i : ℝ)

/-- The value of a covector at the exponent of a degree is the pairing. -/
theorem intPairing_exponentPoint (n v : ex →₀ ℕ) :
    intPairing (wallNormal v) (exponentPoint B n) = (degreePairing B n v : ℝ) := by
  rw [intPairing_intCast, wallNormal_dotProduct]
  rfl

variable {n : ex →₀ ℕ} {y : ι → ℝ} {T : ℝ}

/-- The value of a degree on the line through `y`. -/
theorem intPairing_add_smul_exponentPoint (v : ex →₀ ℕ) (y : ι → ℝ) (T : ℝ) :
    intPairing (wallNormal v) (y + T • exponentPoint B n) =
      intPairing (wallNormal v) y + T * (degreePairing B n v : ℝ) := by
  rw [intPairing_add_right, intPairing_smul_right, intPairing_exponentPoint]

/-- Of three degrees that vanish at one point of the line one is a combination of the others. -/
theorem degree_mul_degreePairing (hB : ∀ i j : ex, B i j = -B j i)
    (hy : IsGenericOn (wallNormal n) y) {a b : ex →₀ ℕ}
    (ha : intPairing (wallNormal a) (y + T • exponentPoint B n) = 0)
    (hb : intPairing (wallNormal b) (y + T • exponentPoint B n) = 0) :
    (n.degree : ℤ) * degreePairing B a b =
      degreePairing B n b * a.degree - degreePairing B n a * b.degree := by
  rw [intPairing_add_smul_exponentPoint] at ha hb
  by_cases hna : degreePairing B n a = 0
  · rw [hna, Int.cast_zero, mul_zero, add_zero] at ha
    obtain ⟨r, s, hr, hrs⟩ := hy.2 _ ha
    have h1 := congrArg (fun c => c ⬝ᵥ fun _ : ι => (1 : ℤ)) hrs
    have h2 := congrArg (fun c => c ⬝ᵥ wallExponent B b) hrs
    simp only [smul_dotProduct, wallNormal_dotProduct, wallHeight_one, smul_eq_mul] at h1 h2
    change r * degreePairing B b a = s * degreePairing B b n at h2
    rw [degreePairing_comm hB a b, degreePairing_comm hB n b] at h2
    rw [hna]
    refine mul_left_cancel₀ hr ?_
    linear_combination -(n.degree : ℤ) * h2 - degreePairing B n b * h1
  · have he : intPairing (degreePairing B n b • wallNormal a - degreePairing B n a • wallNormal b)
        y = 0 := by
      rw [intPairing_zsmul_sub]
      linear_combination (degreePairing B n b : ℝ) * ha - (degreePairing B n a : ℝ) * hb
    obtain ⟨r, s, hr, hrs⟩ := hy.2 _ he
    have h1 := congrArg (fun c => c ⬝ᵥ fun _ : ι => (1 : ℤ)) hrs
    have h2 := congrArg (fun c => c ⬝ᵥ wallExponent B a) hrs
    simp only [smul_dotProduct, sub_dotProduct, wallNormal_dotProduct, wallHeight_one,
      smul_eq_mul] at h1 h2
    change r * (degreePairing B n b * degreePairing B a a -
      degreePairing B n a * degreePairing B a b) = s * degreePairing B a n at h2
    rw [degreePairing_self hB, degreePairing_comm hB n a] at h2
    refine mul_left_cancel₀ (mul_ne_zero hr hna) ?_
    linear_combination -(degreePairing B n a) * h1 - (n.degree : ℤ) * h2

/-- The slope on the degrees that vanish at `y + T p*(n)`. -/
def vanishingSlope (hB : ∀ i j : ex, B i j = -B j i) (hn : Finset.univ.gcd n = 1)
    (hy : IsGenericOn (wallNormal n) y) (T : ℝ) : Slope (classicalForm hB) where
  carrier :=
    { carrier := {v | intPairing (wallNormal v) (y + T • exponentPoint B n) = 0}
      zero_mem' := by simp [wallNormal_zero, intPairing_zero_left]
      add_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
        rw [intPairing_add_smul_exponentPoint] at ha hb
        rw [Set.mem_ofPred_eq, intPairing_add_smul_exponentPoint, degreePairing_add_right,
          wallNormal_add]
        simp only [intPairing, dotProduct, Function.comp_apply, Pi.add_apply, Int.cast_add,
          add_mul, Finset.sum_add_distrib] at ha hb ⊢
        linear_combination ha + hb }
  height :=
    { toFun := fun v => -(degreePairing B n v : ℚ)
      map_zero' := by simp [degreePairing_zero_right]
      map_add' := fun a b => by simp [degreePairing_add_right, add_comm] }
  weight := Finsupp.degree
  weight_pos v hv := Nat.pos_of_ne_zero fun h => hv ((Finsupp.degree_eq_zero_iff v).1 h)
  factor := n.degree
  factor_pos := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
    ne_zero_of_gcd_eq_one hn ((Finsupp.degree_eq_zero_iff n).1 h))
  height_mul_sub a ha b hb := by
    have h := congrArg (Int.cast : ℤ → ℚ) (degree_mul_degreePairing hB hy ha hb)
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, classicalForm_normal, classicalForm_expo]
    push_cast at h
    change _ = (n.degree : ℚ) * (degreePairing B a b : ℚ)
    linarith

/-- Two primitive degrees that vanish at the point with one slope are equal. -/
theorem eq_of_degreePairing_mul_eq (hy : IsGenericOn (wallNormal n) y) (hn : n ≠ 0)
    {a b : ex →₀ ℕ} (hap : Finset.univ.gcd a = 1) (hbp : Finset.univ.gcd b = 1)
    (ha : intPairing (wallNormal a) (y + T • exponentPoint B n) = 0)
    (hb : intPairing (wallNormal b) (y + T • exponentPoint B n) = 0)
    (he : degreePairing B n a * b.degree = degreePairing B n b * a.degree) : a = b := by
  rw [intPairing_add_smul_exponentPoint] at ha hb
  have he' : ((degreePairing B n a : ℤ) : ℝ) * (b.degree : ℝ) =
      ((degreePairing B n b : ℤ) : ℝ) * (a.degree : ℝ) := by exact_mod_cast he
  have h0 : intPairing ((b.degree : ℤ) • wallNormal a - (a.degree : ℤ) • wallNormal b) y = 0 := by
    rw [intPairing_zsmul_sub]
    push_cast
    linear_combination (b.degree : ℝ) * ha - (a.degree : ℝ) * hb - T * he'
  obtain ⟨r, s, hr, hrs⟩ := hy.2 _ h0
  have h1 := congrArg (fun c => c ⬝ᵥ fun _ : ι => (1 : ℤ)) hrs
  simp only [smul_dotProduct, sub_dotProduct, wallNormal_dotProduct, wallHeight_one,
    smul_eq_mul] at h1
  have hs : s = 0 := by
    have : s * (n.degree : ℤ) = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 this).resolve_right
      (Int.natCast_ne_zero.2 fun h => hn ((Finsupp.degree_eq_zero_iff n).1 h))
  rw [hs, zero_smul] at hrs
  exact eq_of_zsmul_wallNormal hbp hap (Int.natCast_ne_zero.2 fun h =>
    ne_zero_of_gcd_eq_one hbp ((Finsupp.degree_eq_zero_iff b).1 h))
    (sub_eq_zero.1 ((smul_eq_zero.1 hrs).resolve_left hr))

end Cluster
