/-
Lemmas only: edge maps between algebras of circles over a field of any characteristic.
-/
import Canon.Lemmas.Dowlin.EdgeMap
import Mathlib.Algebra.Field.ZMod

/-!
# Edge maps between algebras of circles in any characteristic

A linear form killed by `X_b - X_c` modulo the differences of squares is a multiple of
`X_b + X_c`, whatever the characteristic: this is read off the normal form instead of the values
at vectors of signs, which coincide in characteristic two.  So the element of an edge between two
algebras of circles is a multiple of Khovanov's merge or split over every field.  Over the field
with two elements it is then zero or exactly the merge or the split.

## Main results

* `FarFloer.CharTwoKhovanov.exists_eq_smul_add_of_sub_mul_mem`: the killed linear forms.
* `FarFloer.CharTwoKhovanov.exists_rename_eq_smul_edgeFactor`: the element of an edge.
* `FarFloer.CharTwoKhovanov.rename_eq_edgeFactor`: it is Khovanov's over two elements, when not
  zero.
-/

open MvPolynomial KhovanovB.CubeCommutes Dowlin

namespace FarFloer.CharTwoKhovanov

variable {K : Type*} [Field K]

section Forms

variable {C : Type*} [Fintype C]

omit [Fintype C] in
/-- The label of one circle. -/
private theorem parity_single [DecidableEq C] (a : C) :
    parity (Finsupp.single a 1) = fun x => decide (x = a) := by
  funext x
  rcases eq_or_ne x a with rfl | h <;> simp [parity, *]

/-- The normal form of a linear form at a label of one circle is its coefficient. -/
theorem normalForm_linear_single [DecidableEq C] {f : MvPolynomial C K} (hf : f.IsHomogeneous 1)
    (a : C) :
    normalForm f (fun x => decide (x = a)) = Polynomial.C (coeff (Finsupp.single a 1) f) := by
  conv_lhs => rw [eq_sum_of_isHomogeneous_one hf]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single a]
  · rw [map_smul, Pi.smul_apply, X, normalForm_monomial, one_smul, parity_single,
      Pi.single_eq_same, Finset.sum_eq_zero, pow_zero, Polynomial.smul_eq_C_mul, mul_one]
    intro x _
    rcases eq_or_ne x a with rfl | h <;> simp [*]
  · intro b _ hb
    rw [map_smul, Pi.smul_apply, X, normalForm_monomial, one_smul, parity_single,
      Pi.single_eq_of_ne, smul_zero]
    exact fun h => hb (by simpa using (congrFun h b).symm)
  · simp

/-- The normal form of a linear form vanishes at the labels of other than one circle. -/
theorem normalForm_linear_of_forall_ne [DecidableEq C] {f : MvPolynomial C K}
    (hf : f.IsHomogeneous 1) {ℓ : C → Bool} (hℓ : ∀ a, ℓ ≠ fun x => decide (x = a)) :
    normalForm f ℓ = 0 := by
  conv_lhs => rw [eq_sum_of_isHomogeneous_one hf]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul, Pi.smul_apply, X, normalForm_monomial, one_smul, parity_single,
    Pi.single_eq_of_ne (hℓ a), smul_zero]

/-- A linear form in the ideal of the squares is zero. -/
theorem eq_zero_of_isHomogeneous_one_of_mem {f : MvPolynomial C K} (hf : f.IsHomogeneous 1)
    (hmem : f ∈ squareIdeal K C) : f = 0 := by
  classical
  rw [eq_sum_of_isHomogeneous_one hf]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h := normalForm_linear_single hf a
  rw [normalForm_eq_zero_of_mem hmem, Pi.zero_apply, eq_comm, Polynomial.C_eq_zero] at h
  rw [h, zero_smul]

/-- **The linear forms killed by a difference of two variables.** -/
theorem exists_eq_smul_add_of_sub_mul_mem {f : MvPolynomial C K} (hf : f.IsHomogeneous 1)
    {b c : C} (hbc : b ≠ c) (hmem : (X b - X c) * f ∈ squareIdeal K C) :
    ∃ r : K, f = r • (X b + X c) := by
  classical
  have hz := normalForm_eq_zero_of_mem hmem
  rw [sub_mul, map_sub, sub_eq_zero] at hz
  have key : ∀ ℓ, normalForm (X b * f) ℓ = normalForm (X c * f) ℓ := congrFun hz
  have hoff : ∀ a, a ≠ b → a ≠ c → coeff (Finsupp.single a 1) f = 0 := by
    intro a hab hac
    have h := key fun x => decide (x = a ∨ x = b)
    have e : Function.update (fun x => decide (x = a ∨ x = b)) b false =
        fun x => decide (x = a) := by
      funext x
      rcases eq_or_ne x b with rfl | hx <;> simp [*, Ne.symm hab]
    rw [normalForm_X_mul, normalForm_X_mul, if_pos (by simp), if_neg (by simp [hac.symm, hbc.symm]),
      e, normalForm_linear_single hf,
      normalForm_linear_of_forall_ne hf (fun d hd => ?_), mul_zero] at h
    · simpa using h
    · have h₁ : c = d := by simpa using congrFun hd c
      have h₂ : b = d := by simpa [Function.update_of_ne hbc] using congrFun hd b
      exact hbc (h₂.trans h₁.symm)
  have heq : coeff (Finsupp.single b 1) f = coeff (Finsupp.single c 1) f := by
    have h := key fun _ => false
    have e : ∀ d : C, Function.update (fun _ => false) d true = fun x => decide (x = d) :=
      fun d => by funext x; rcases eq_or_ne x d with rfl | hx <;> simp [*]
    rw [normalForm_X_mul, normalForm_X_mul, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
      e, e, normalForm_linear_single hf, normalForm_linear_single hf] at h
    exact Polynomial.C_injective (mul_left_cancel₀ Polynomial.X_ne_zero h)
  refine ⟨coeff (Finsupp.single b 1) f, ?_⟩
  conv_lhs => rw [eq_sum_of_isHomogeneous_one hf]
  rw [Fintype.sum_eq_add b c hbc fun a ha => by rw [hoff a ha.1 ha.2, zero_smul], smul_add, heq]

end Forms

variable {Pt A B : Type*} [DecidableEq A] [Fintype B] {f : Pt → A} {g : Pt → B} {p q : Pt}

/-- **The edge element is a multiple of the standard one**, over every field. -/
theorem exists_rename_eq_smul_edgeFactor (hms : MergeOrSplit f g p q)
    {z : MvPolynomial Pt K} (hz : (rename g z).IsHomogeneous (if f p = f q then 1 else 0))
    (hwd : ∀ r : MvPolynomial Pt K, rename f r ∈ squareIdeal K A →
      rename g (r * z) ∈ squareIdeal K B) :
    ∃ a : K, rename g z = a • rename g (edgeFactor f p q) := by
  unfold edgeFactor
  split_ifs with he
  · rw [if_pos he] at hz
    rw [map_add, rename_X, rename_X]
    refine exists_eq_smul_add_of_sub_mul_mem hz (hms.split he).1 ?_
    have h := hwd (X p - X q) (by simp [he])
    simpa using h
  · rw [if_neg he] at hz
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hz
    exact ⟨coeff 0 (rename g z), by rw [map_one, smul_eq_C_mul, mul_one, ← hz]⟩

/-- Over the field with two elements an edge element that is not zero on homology is the standard
one. -/
theorem rename_eq_edgeFactor (hms : MergeOrSplit f g p q) {z : MvPolynomial Pt (ZMod 2)}
    (hz : (rename g z).IsHomogeneous (if f p = f q then 1 else 0))
    (hwd : ∀ r : MvPolynomial Pt (ZMod 2), rename f r ∈ squareIdeal (ZMod 2) A →
      rename g (r * z) ∈ squareIdeal (ZMod 2) B)
    (hne : rename g z ∉ squareIdeal (ZMod 2) B) :
    rename g z = rename g (edgeFactor f p q) := by
  obtain ⟨a, ha⟩ := exists_rename_eq_smul_edgeFactor hms hz hwd
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · exact absurd (by rw [ha, zero_smul]; exact zero_mem _) hne
  · rw [ha, one_smul]

end FarFloer.CharTwoKhovanov
