/-
First lemmas on the graded Euler characteristic of a family of modules with two gradings.
-/
import Canon.Algebra.GradedEulerChar
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Lemmas on the graded Euler characteristic

* `Module.gradedEulerChar_congr`: the graded Euler characteristic depends on the ranks only.
* `Module.gradedEulerChar_eq_mul_one_sub_single`: if every module of a second family has the
  rank of a module of the first family plus the rank of the module one degree higher and shifted
  by `e` in the second grading, the graded Euler characteristic is multiplied by `1 - t ^ (-e)`.
-/

namespace Module

open AddMonoidAlgebra

variable {k : Type*} [Semiring k] {A : Type*}

/-- The terms of the graded Euler characteristic vanish outside the bidegrees of non-zero
rank. -/
theorem support_gradedEulerChar_term_subset (H : ℤ → A → Type*) [∀ d s, AddCommMonoid (H d s)]
    [∀ d s, Module k (H d s)] :
    (Function.support fun p : ℤ × A =>
        (single p.2 ((p.1.negOnePow : ℤ) * (finrank k (H p.1 p.2) : ℤ)) : AddMonoidAlgebra ℤ A)) ⊆
      {p : ℤ × A | finrank k (H p.1 p.2) ≠ 0} := by
  intro p hp
  by_contra h0
  have h0' : finrank k (H p.1 p.2) = 0 := by
    by_contra hne
    exact h0 hne
  apply hp
  simp [h0']

/-- The graded Euler characteristic depends on the ranks of the modules only. -/
theorem gradedEulerChar_congr (H : ℤ → A → Type*) (H' : ℤ → A → Type*)
    [∀ d s, AddCommMonoid (H d s)] [∀ d s, Module k (H d s)] [∀ d s, AddCommMonoid (H' d s)]
    [∀ d s, Module k (H' d s)] (h : ∀ d s, finrank k (H d s) = finrank k (H' d s)) :
    gradedEulerChar k H = gradedEulerChar k H' := by
  unfold gradedEulerChar
  exact finsum_congr fun p => by rw [h]

/-- **Doubling with a shift.** Let `H` and `H'` be two families of modules with two gradings
such that the rank of `H' d s` is the rank of `H d s` plus the rank of `H (d + 1) (s + e)`, and
suppose that `H` has non-zero rank in finitely many bidegrees only.  Then the graded Euler
characteristic of `H'` is that of `H` times `1 - t ^ (-e)`. -/
theorem gradedEulerChar_eq_mul_one_sub_single [AddCommGroup A] (H : ℤ → A → Type*)
    (H' : ℤ → A → Type*) [∀ d s, AddCommMonoid (H d s)] [∀ d s, Module k (H d s)]
    [∀ d s, AddCommMonoid (H' d s)] [∀ d s, Module k (H' d s)] (e : A)
    (hfin : {p : ℤ × A | finrank k (H p.1 p.2) ≠ 0}.Finite)
    (h : ∀ d s, finrank k (H' d s) = finrank k (H d s) + finrank k (H (d + 1) (s + e))) :
    gradedEulerChar k H' = gradedEulerChar k H * (1 - single (-e) (1 : ℤ)) := by
  set f : ℤ × A → AddMonoidAlgebra ℤ A := fun p =>
    single p.2 ((p.1.negOnePow : ℤ) * (finrank k (H p.1 p.2) : ℤ)) with hf
  have hffin : (Function.support f).Finite :=
    hfin.subset (support_gradedEulerChar_term_subset H)
  let sh : ℤ × A ≃ ℤ × A :=
    { toFun := fun p => (p.1 + 1, p.2 + e)
      invFun := fun p => (p.1 - 1, p.2 - e)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  set g : ℤ × A → AddMonoidAlgebra ℤ A := fun p => -(single (-e) (1 : ℤ) * f p) with hg
  have hgfin : (Function.support g).Finite := by
    refine hffin.subset fun p hp hfp => hp ?_
    simp only [hg, hfp, mul_zero, neg_zero]
  have hgsh : (Function.support (g ∘ sh)).Finite := by
    have : Function.support (g ∘ sh) = sh ⁻¹' Function.support g := rfl
    rw [this]
    exact hgfin.preimage sh.injective.injOn
  have key : ∀ p : ℤ × A,
      (single p.2 ((p.1.negOnePow : ℤ) * (finrank k (H' p.1 p.2) : ℤ)) : AddMonoidAlgebra ℤ A) =
        f p + (g ∘ sh) p := by
    rintro ⟨d, s⟩
    have h1 : (g ∘ sh) (d, s) = -(single (-e) (1 : ℤ) *
        single (s + e) (((d + 1).negOnePow : ℤ) * (finrank k (H (d + 1) (s + e)) : ℤ))) := rfl
    rw [h1, single_mul_single, show -e + (s + e) = s by abel, one_mul, Int.negOnePow_succ, h, hf]
    simp only
    rw [← single_neg, ← single_add]
    congr 1
    push_cast
    ring
  have hsum : ∑ᶠ p, (g ∘ sh) p = ∑ᶠ p, g p := finsum_comp_equiv sh
  unfold gradedEulerChar
  rw [finsum_congr key, finsum_add_distrib hffin hgsh, hsum]
  change ∑ᶠ p, f p + ∑ᶠ p, g p = (∑ᶠ p, f p) * (1 - single (-e) (1 : ℤ))
  have hneg : ∑ᶠ p, g p = -(single (-e) (1 : ℤ) * ∑ᶠ p, f p) := by
    rw [mul_finsum' _ _ hffin, ← finsum_neg_distrib]
  rw [hneg, mul_sub, mul_one, mul_comm (∑ᶠ p, f p), sub_eq_add_neg]

end Module
