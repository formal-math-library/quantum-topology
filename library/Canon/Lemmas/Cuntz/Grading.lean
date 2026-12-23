import Canon.Lemmas.Cuntz.Graded
import Canon.Lemmas.Cuntz.NormalForm

/-!
# The grading of a weighted Cuntz family

For a Cuntz family `v : ι → B` in a complex star-algebra and a weight `w : ι → ℕ`, the pieces
`Cuntz.graded v w k` (the span of the elements `v_μ (v_ν)⋆` of degree
`weight w μ - weight w ν = k`) behave as a grading does: `1` has degree `0`, `v i` has degree
`w i`, adjoints change the sign of the degree (`Cuntz.star_mem_graded`) and degrees add under
products (`Cuntz.IsCuntzFamily.mul_mem_graded`). Nothing here needs the sum of the pieces to be
direct. The statements for the Cuntz algebra `Cuntz.Alg ι` are the case of its generators.

The file starts with two restatements of rules of `Canon.Lemmas.Cuntz.NormalForm` in the form
in which they are used with `Cuntz.wordUnit`: the isometry of words and the expansion by one
letter. The adjoint of `v_μ (v_ν)⋆` is `Cuntz.star_wordUnit` of that file.
-/

namespace Cuntz

universe u

variable {ι : Type u}

/-! ### Words in a Cuntz family -/

/-- Every word in a Cuntz family is an isometry. -/
theorem IsCuntzFamily.star_wordProd_mul_self' [Fintype ι] [DecidableEq ι] {B : Type*} [Ring B]
    [StarRing B] {v : ι → B} (hv : IsCuntzFamily v) (μ : List ι) :
    star (wordProd v μ) * wordProd v μ = 1 := by
  rw [hv.star_wordProd_mul_wordProd_of_length_eq rfl, if_pos rfl]

/-- Expansion by one letter: `v_μ (v_ν)⋆ = ∑ i, v_{μ i} (v_{ν i})⋆`. -/
theorem IsCuntzFamily.wordUnit_eq_sum [Fintype ι] [DecidableEq ι] {B : Type*} [Ring B]
    [StarRing B] {v : ι → B} (hv : IsCuntzFamily v) (p : List ι × List ι) :
    wordUnit v p = ∑ i, wordUnit v (p.1 ++ [i], p.2 ++ [i]) :=
  (hv.sum_wordProd_append_singleton p.1 p.2).symm

/-! ### The grading -/

section Grading

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] {v : ι → B} {w : ι → ℕ}

/-- A word unit whose two words differ in weight by `k` lies in the graded piece of degree `k`. -/
theorem wordUnit_mem_graded {p : List ι × List ι} {k : ℤ}
    (h : (weight w p.1 : ℤ) - weight w p.2 = k) : wordUnit v p ∈ graded v w k :=
  Submodule.subset_span ⟨p, h, rfl⟩

/-- The unit lies in the graded piece of degree zero. -/
theorem one_mem_graded : (1 : B) ∈ graded v w 0 := by
  have h := wordUnit_mem_graded (v := v) (w := w) (p := ([], [])) (k := 0) (by simp)
  simpa [wordUnit] using h

/-- The member `v i` of the family has degree `w i`. -/
theorem apply_mem_graded (i : ι) : v i ∈ graded v w (w i) := by
  have h := wordUnit_mem_graded (v := v) (w := w) (p := ([i], [])) (k := w i) (by simp)
  simpa [wordUnit] using h

/-- The adjoint of an element of degree `k` has degree `-k`. -/
theorem star_mem_graded [StarModule ℂ B] {k : ℤ} {a : B} (ha : a ∈ graded v w k) :
    star a ∈ graded v w (-k) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨p, hp, rfl⟩
    rw [star_wordUnit]
    refine wordUnit_mem_graded ?_
    have hp' : (weight w p.1 : ℤ) - weight w p.2 = k := hp
    show (weight w p.2 : ℤ) - weight w p.1 = -k
    omega
  · simp
  · intro x y _ _ hx hy
    rw [star_add]
    exact add_mem hx hy
  · intro c x _ hx
    rw [star_smul]
    exact Submodule.smul_mem _ _ hx

/-- The product of elements of degrees `k` and `l` of a Cuntz family has degree `k + l`. -/
theorem IsCuntzFamily.mul_mem_graded [Fintype ι] [DecidableEq ι] (hv : IsCuntzFamily v)
    {k l : ℤ} {a b : B} (ha : a ∈ graded v w k) (hb : b ∈ graded v w l) :
    a * b ∈ graded v w (k + l) := by
  have hmul : a * b ∈ graded v w k * graded v w l := Submodule.mul_mem_mul ha hb
  rw [graded, graded, Submodule.span_mul_span] at hmul
  refine Submodule.span_le.2 ?_ hmul
  rintro _ ⟨_, ⟨p, h1, rfl⟩, _, ⟨q, h2, rfl⟩, rfl⟩
  have h1' : (weight w p.1 : ℤ) - weight w p.2 = k := h1
  have h2' : (weight w q.1 : ℤ) - weight w q.2 = l := h2
  show wordUnit v p * wordUnit v q ∈ graded v w (k + l)
  rw [hv.wordUnit_mul_wordUnit]
  split_ifs with h3 h4
  · refine wordUnit_mem_graded ?_
    have h5 := congrArg (weight w) (List.prefix_iff_eq_append.1 h3)
    rw [weight_append] at h5
    show ((weight w (p.1 ++ q.1.drop p.2.length) : ℕ) : ℤ) - weight w q.2 = k + l
    rw [weight_append]
    push_cast
    omega
  · refine wordUnit_mem_graded ?_
    have h5 := congrArg (weight w) (List.prefix_iff_eq_append.1 h4)
    rw [weight_append] at h5
    show (weight w p.1 : ℤ) - ((weight w (q.2 ++ p.2.drop q.1.length) : ℕ) : ℤ) = k + l
    rw [weight_append]
    push_cast
    omega
  · exact zero_mem _

end Grading

/-! ### The Cuntz algebra -/

/-- A normal-form element of the Cuntz algebra lies in the graded piece whose degree is the
difference of the weights of its two words. -/
theorem Alg.nf_mem_graded (w : ι → ℕ) (p : List ι × List ι) :
    Alg.nf p ∈ Alg.graded w ((weight w p.1 : ℤ) - weight w p.2) :=
  wordUnit_mem_graded rfl

/-- The generator `Alg.s i` lies in the graded piece of degree `w i`. -/
theorem Alg.s_mem_graded (w : ι → ℕ) (i : ι) : Alg.s i ∈ Alg.graded w (w i) :=
  apply_mem_graded i

end Cuntz
