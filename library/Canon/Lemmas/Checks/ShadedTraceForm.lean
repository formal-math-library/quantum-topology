/-
The form of a subfactor planar algebra is an inner product.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.ShadedPositive
import Canon.PlanarAlgebra.Shaded.TraceForm
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The trace form of a subfactor planar algebra

The source asks that the form of the closed diagrams made of `a*` and `b` is sesquilinear and
positive definite.  It draws `a*` first, so its form at `(a, b)` is `traceForm b a`.  In every
subfactor planar algebra, on the spaces of both shadings, this is an inner product.
-/

open scoped ComplexConjugate

namespace Checks.ShadedTraceForm

open ShadedPlanar PlanarEmbedding

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- The form is linear in its first argument. -/
theorem traceForm_left (h : IsSubfactor O δ) {s : Bool} {n : ℕ} (c : ℂ) (x y z : P (s, n)) :
    O.traceForm (c • x + y) z = c * O.traceForm x z + O.traceForm y z := by
  unfold Operations.traceForm
  simp only [rightTrace_mul_eq h, map_add, map_smul, smul_eq_mul]

/-- The form is conjugate linear in its second argument. -/
theorem traceForm_right (h : IsSubfactor O δ) {s : Bool} {n : ℕ} (c : ℂ) (x y z : P (s, n)) :
    O.traceForm x (c • y + z) = conj c * O.traceForm x y + O.traceForm x z := by
  unfold Operations.traceForm
  rw [h.star_add, h.star_smul]
  simp only [rightTrace_mul_eq h, map_add, map_smul, smul_eq_mul, LinearMap.add_apply,
    LinearMap.smul_apply]

/-- The form vanishes at zero. -/
theorem traceForm_zero_left (h : IsSubfactor O δ) {s : Bool} {n : ℕ} (y : P (s, n)) :
    O.traceForm 0 y = 0 := by
  unfold Operations.traceForm
  rw [rightTrace_mul_eq h, map_zero, map_zero, map_zero, map_zero]

/-- The form is positive on the spaces of both shadings. -/
theorem traceForm_self (h : IsSubfactor O δ) (s : Bool) {n : ℕ} (x : P (s, n)) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ O.traceForm x x = (r : ℂ) := by
  cases s
  · exact h.positive n x hx
  · exact rightTrace_star_mul_pos_shaded h x hx

/-- The form is Hermitian. -/
theorem conj_traceForm (h : IsSubfactor O δ) {s : Bool} {n : ℕ} (x y : P (s, n)) :
    conj (O.traceForm x y) = O.traceForm y x := by
  have him : ∀ z : P (s, n), (O.traceForm z z).im = 0 := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [traceForm_zero_left h, Complex.zero_im]
    · obtain ⟨r, -, hr⟩ := traceForm_self h s z hz
      rw [hr, Complex.ofReal_im]
  have expand : ∀ c : ℂ, O.traceForm (c • x + y) (c • x + y) =
      c * conj c * O.traceForm x x + c * O.traceForm x y + conj c * O.traceForm y x +
        O.traceForm y y := fun c => by
    rw [traceForm_left h, traceForm_right h, traceForm_right h]
    ring
  have h1 := him ((1 : ℂ) • x + y)
  have h2 := him (Complex.I • x + y)
  rw [expand] at h1 h2
  have hx := him x
  have hy := him y
  simp only [map_one, mul_one, one_mul, Complex.add_im, Complex.conj_I, mul_neg, Complex.I_mul_I,
    neg_neg, neg_mul, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, zero_add,
    Complex.neg_im] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

/-- **The form of the source is an inner product.** -/
theorem exists_core_inner_eq (h : IsSubfactor O δ) (s : Bool) (n : ℕ) :
    ∃ c : InnerProductSpace.Core ℂ (P (s, n)), ∀ a b, c.inner a b = O.traceForm b a :=
  ⟨{ inner a b := O.traceForm b a
     conj_inner_symm a b := conj_traceForm h a b
     re_inner_nonneg a := by
      rcases eq_or_ne a 0 with rfl | ha
      · rw [traceForm_zero_left h, map_zero]
      · obtain ⟨r, hr, he⟩ := traceForm_self h s a ha
        rw [he]
        exact hr.le
     add_left a b c := by simpa using traceForm_right h 1 c a b
     smul_left a b r := by
      change O.traceForm b (r • a) = conj r * O.traceForm b a
      rw [← conj_traceForm h, ← add_zero (r • a), traceForm_left h, traceForm_zero_left h, add_zero,
        map_mul, conj_traceForm h]
     definite a ha := by
      by_contra h0
      obtain ⟨r, hr, he⟩ := traceForm_self h s a h0
      exact hr.ne' (Complex.ofReal_eq_zero.1 (he.symm.trans ha)) }, fun _ _ => rfl⟩

end Checks.ShadedTraceForm
