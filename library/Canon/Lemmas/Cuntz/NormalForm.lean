import Canon.Lemmas.Cuntz.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Algebra.Operations

/-!
# The normal form of the Cuntz algebra

In the Cuntz algebra `Cuntz.Alg ι` of a finite alphabet every element is a combination of the
monomials `s_μ s_ν⋆` (`Cuntz.Alg.nf`), `μ` and `ν` finite words. These are not independent, since
`s_μ s_ν⋆ = ∑ i, s_{μ i} s_{ν i}⋆`, but this expansion is the only relation: the monomials with
`ν` of one fixed length are linearly independent, and a linear map out of the algebra is the same
as a family on the pairs of words that is compatible with the expansion.

## Main results

* `Cuntz.IsCuntzFamily.star_wordProd_mul_wordProd`: the polycyclic rule for `s_ν⋆ s_μ`.
* `Cuntz.IsCuntzFamily.sum_wordProd_append_singleton`: the expansion by one letter.
* `Cuntz.Alg.span_nf`: the monomials `s_μ s_ν⋆` span the Cuntz algebra.
* `Cuntz.Alg.exists_forall_mem_span_nf`: every element is a combination of monomials with `ν` of
  one length `L`, for every large `L`.
* `Cuntz.Alg.existsUnique_linearMap`: linear maps out of the Cuntz algebra.

## Implementation notes

Independence is read off from the action on the basis vectors of `Cuntz.Space ι`: the monomial
`s_μ s_ν⋆` sends the basis vector at the infinite word `ν x` to the one at `μ x`
(`Cuntz.wordProd_gen_single`), and for `x` with one letter `a` at a late place and another
letter elsewhere the infinite words `μ x` are pairwise different (`Cuntz.eq_of_prepend_eq`).
-/

namespace Cuntz

universe u

variable {ι : Type u}

section Words

/-- The infinite word `x` with the finite word `μ` put in front. -/
def prepend (μ : List ι) (x : ℕ → ι) : ℕ → ι := μ.foldr cons x

/-- Prepending the empty word does nothing. -/
@[simp]
theorem prepend_nil (x : ℕ → ι) : prepend [] x = x := rfl

/-- Prepending `i :: μ` is prepending `μ` and then the letter `i`. -/
@[simp]
theorem prepend_cons (i : ι) (μ : List ι) (x : ℕ → ι) :
    prepend (i :: μ) x = cons i (prepend μ x) := rfl

/-- From the length of `μ` on, the sequence `prepend μ x` is `x`. -/
theorem prepend_apply_length_add (μ : List ι) (x : ℕ → ι) (n : ℕ) :
    prepend μ x (μ.length + n) = x n := by
  induction μ with
  | nil => simp
  | cons i μ ih => rw [prepend_cons, List.length_cons, Nat.add_right_comm, cons_succ, ih]

/-- Below the length of `μ`, the sequence `prepend μ x` spells `μ`. -/
theorem prepend_apply_of_lt (μ : List ι) (x : ℕ → ι) {n : ℕ} (h : n < μ.length) :
    prepend μ x n = μ[n] := by
  induction μ generalizing n with
  | nil => simp at h
  | cons i μ ih =>
    cases n with
    | zero => rfl
    | succ n => simpa using ih (by simpa using h)

/-- Putting words of length at most `K` in front of the infinite word that has the letter `a` at
the place `K` and another letter `b` elsewhere is injective. -/
theorem eq_of_prepend_eq {a b : ι} (hab : a ≠ b) {K : ℕ} {μ μ' : List ι} (hμ : μ.length ≤ K)
    (h : prepend μ (fun n => if n = K then a else b) =
      prepend μ' (fun n => if n = K then a else b)) : μ = μ' := by
  set x : ℕ → ι := fun n => if n = K then a else b with hx
  have hlen : μ.length = μ'.length := by
    have h1 : prepend μ' x (μ'.length + K) = a := by
      rw [prepend_apply_length_add]
      simp [hx]
    have h2 : prepend μ x (μ.length + (μ'.length + K - μ.length)) =
        x (μ'.length + K - μ.length) := prepend_apply_length_add _ _ _
    rw [Nat.add_sub_cancel' (by omega), h, h1] at h2
    by_contra hne
    have h3 : μ'.length + K - μ.length ≠ K := by omega
    simp only [hx, h3, if_false] at h2
    exact hab h2
  apply List.ext_getElem hlen
  intro n h1 h2
  rw [← prepend_apply_of_lt μ x h1, ← prepend_apply_of_lt μ' x h2, h]

open Classical in
/-- The generator `Cuntz.gen i` sends the basis vector at `y` to the basis vector at `i y`. -/
theorem gen_single (i : ι) (y : ℕ → ι) (c : ℂ) :
    gen i (lp.single 2 y c) = lp.single 2 (cons i y) c := by
  ext z
  rw [gen_apply]
  by_cases hz : z = cons i y
  · subst hz
    simp
  · rw [lp.single_apply_ne _ _ _ hz]
    split_ifs with h0
    · have : tail z ≠ y := fun ht => hz (by rw [← ht, ← h0]; exact (cons_head_tail z).symm)
      exact lp.single_apply_ne _ _ _ this
    · rfl

open Classical in
/-- The product of the generators along `μ` sends the basis vector at `y` to the one at `μ y`. -/
theorem wordProd_gen_single (μ : List ι) (y : ℕ → ι) (c : ℂ) :
    wordProd gen μ (lp.single 2 y c) = lp.single 2 (prepend μ y) c := by
  induction μ with
  | nil => simp
  | cons i μ ih => rw [wordProd_cons, mul_apply_eq_comp, ih, gen_single, prepend_cons]

/-- The star of `v_μ (v_ν)⋆` is `v_ν (v_μ)⋆`. -/
theorem star_wordUnit {B : Type*} [Monoid B] [StarMul B] (v : ι → B) (p : List ι × List ι) :
    star (wordUnit v p) = wordUnit v (p.2, p.1) := by
  simp [wordUnit]

/-- The adjoint of a normal-form element exchanges its two words. -/
theorem Alg.star_nf (p : List ι × List ι) : star (Alg.nf p) = Alg.nf (p.2, p.1) :=
  star_wordUnit Alg.s p

/-- As an operator, the product of the generators along a word is the product of the operators `gen
i` along it. -/
theorem Alg.coe_wordProd_s (μ : List ι) :
    ((wordProd Alg.s μ : Alg ι) : Space ι →L[ℂ] Space ι) = wordProd gen μ := by
  induction μ with
  | nil => simp
  | cons i μ ih => simp [ih]

/-- As an operator, a normal-form element is `wordProd gen p.1 * star (wordProd gen p.2)`. -/
theorem Alg.coe_nf (p : List ι × List ι) :
    ((Alg.nf p : Alg ι) : Space ι →L[ℂ] Space ι) =
      wordProd gen p.1 * star (wordProd gen p.2) := by
  simp [Alg.nf, wordUnit, Alg.coe_wordProd_s]

end Words

section Expansion

variable [Fintype ι]

/-- A family on the pairs of words that is compatible with the expansion by one letter: its value
at a pair is a combination of its values at the pairs whose second word is longer by `k`. -/
theorem exists_supported_linearCombination_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : List ι × List ι → M) (hf : ∀ μ ν, ∑ i, f (μ ++ [i], ν ++ [i]) = f (μ, ν))
    (k : ℕ) (p : List ι × List ι) :
    ∃ d ∈ Finsupp.supported ℂ ℂ {q : List ι × List ι | q.2.length = p.2.length + k},
      Finsupp.linearCombination ℂ f d = f p := by
  induction k generalizing p with
  | zero => exact ⟨Finsupp.single p 1, Finsupp.single_mem_supported ℂ _ (by simp), by simp⟩
  | succ k ih =>
    obtain ⟨μ, ν⟩ := p
    choose d hd hd' using fun i => ih (μ ++ [i], ν ++ [i])
    refine ⟨∑ i, d i, Submodule.sum_mem _ fun i _ => ?_, ?_⟩
    · have h := hd i
      have hlen : (ν ++ [i]).length + k = ν.length + (k + 1) := by
        rw [List.length_append, List.length_singleton]
        omega
      simpa only [hlen] using h
    · rw [map_sum]
      simp_rw [hd']
      exact hf μ ν

/-- A combination of the values of a family that is compatible with the expansion by one letter
can be rewritten over the pairs whose second word has a given large length. -/
theorem exists_forall_supported_linearCombination_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : List ι × List ι → M) (hf : ∀ μ ν, ∑ i, f (μ ++ [i], ν ++ [i]) = f (μ, ν))
    (c : List ι × List ι →₀ ℂ) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      ∃ d ∈ Finsupp.supported ℂ ℂ {q : List ι × List ι | q.2.length = L},
        Finsupp.linearCombination ℂ f d = Finsupp.linearCombination ℂ f c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, fun L _ => ⟨0, zero_mem _, rfl⟩⟩
  | add c₁ c₂ h₁ h₂ =>
    obtain ⟨L₁, h₁⟩ := h₁
    obtain ⟨L₂, h₂⟩ := h₂
    refine ⟨max L₁ L₂, fun L hL => ?_⟩
    obtain ⟨d₁, hd₁, e₁⟩ := h₁ L (le_trans (le_max_left _ _) hL)
    obtain ⟨d₂, hd₂, e₂⟩ := h₂ L (le_trans (le_max_right _ _) hL)
    exact ⟨d₁ + d₂, add_mem hd₁ hd₂, by rw [map_add, map_add, e₁, e₂]⟩
  | single p a =>
    refine ⟨p.2.length, fun L hL => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
    obtain ⟨d, hd, e⟩ := exists_supported_linearCombination_eq f hf k p
    exact ⟨a • d, Submodule.smul_mem _ _ hd, by
      rw [map_smul, e, Finsupp.linearCombination_single]⟩

end Expansion

variable [Fintype ι] [DecidableEq ι]

/-- The *polycyclic rule*: `s_ν⋆ s_μ` is `s_ρ` when `μ = ν ρ`, is `s_ρ⋆` when `ν = μ ρ`, and
vanishes when neither word is a prefix of the other. -/
theorem IsCuntzFamily.star_wordProd_mul_wordProd {B : Type*} [Ring B] [StarRing B] {v : ι → B}
    (hv : IsCuntzFamily v) (ν μ : List ι) :
    star (wordProd v ν) * wordProd v μ =
      if ν <+: μ then wordProd v (μ.drop ν.length)
      else if μ <+: ν then star (wordProd v (ν.drop μ.length)) else 0 := by
  induction ν generalizing μ with
  | nil => simp
  | cons i ν ih =>
    cases μ with
    | nil => simp
    | cons j μ =>
      rw [wordProd_cons, wordProd_cons, StarMul.star_mul, mul_assoc, ← mul_assoc (star (v i)),
        hv.star_mul i j]
      by_cases hij : i = j
      · subst hij
        simp [ih μ, List.cons_prefix_cons]
      · simp [hij, List.cons_prefix_cons, Ne.symm hij]

/-- The polycyclic rule for words of the same length: `s_ν⋆ s_μ = δ_{νμ}`. -/
theorem IsCuntzFamily.star_wordProd_mul_wordProd_of_length_eq {B : Type*} [Ring B] [StarRing B]
    {v : ι → B} (hv : IsCuntzFamily v) {ν μ : List ι} (h : ν.length = μ.length) :
    star (wordProd v ν) * wordProd v μ = if ν = μ then 1 else 0 := by
  rw [hv.star_wordProd_mul_wordProd]
  by_cases hνμ : ν = μ
  · subst hνμ
    simp
  · have h1 : ¬ν <+: μ := fun hp => hνμ (hp.eq_of_length h)
    have h2 : ¬μ <+: ν := fun hp => hνμ (hp.eq_of_length h.symm).symm
    simp [h1, h2, hνμ]

/-- Expansion of `s_μ s_ν⋆` by one more letter. -/
theorem IsCuntzFamily.sum_wordProd_append_singleton {B : Type*} [Ring B] [StarRing B] {v : ι → B}
    (hv : IsCuntzFamily v) (μ ν : List ι) :
    ∑ i, wordProd v (μ ++ [i]) * star (wordProd v (ν ++ [i])) =
      wordProd v μ * star (wordProd v ν) := by
  have h : ∀ i, wordProd v (μ ++ [i]) * star (wordProd v (ν ++ [i])) =
      wordProd v μ * (v i * star (v i)) * star (wordProd v ν) := fun i => by
    simp [wordProd_append, mul_assoc]
  simp_rw [h, ← Finset.sum_mul, ← Finset.mul_sum, hv.sum_mul_star, mul_one]

/-- The product of two elements `v_μ (v_ν)⋆` and `v_μ' (v_ν')⋆` of a Cuntz family is again such
an element, or zero. -/
theorem IsCuntzFamily.wordUnit_mul_wordUnit {B : Type*} [Ring B] [StarRing B] {v : ι → B}
    (hv : IsCuntzFamily v) (p q : List ι × List ι) :
    wordUnit v p * wordUnit v q =
      if p.2 <+: q.1 then wordUnit v (p.1 ++ q.1.drop p.2.length, q.2)
      else if q.1 <+: p.2 then wordUnit v (p.1, q.2 ++ p.2.drop q.1.length) else 0 := by
  simp only [wordUnit]
  rw [mul_assoc, ← mul_assoc (star (wordProd v p.2)), hv.star_wordProd_mul_wordProd]
  split_ifs
  · rw [wordProd_append, mul_assoc]
  · rw [wordProd_append, StarMul.star_mul]
  · simp

/-- The product of two normal-form elements of the Cuntz algebra is a normal-form element, or
zero. -/
theorem Alg.nf_mul_nf (p q : List ι × List ι) :
    Alg.nf p * Alg.nf q =
      if p.2 <+: q.1 then Alg.nf (p.1 ++ q.1.drop p.2.length, q.2)
      else if q.1 <+: p.2 then Alg.nf (p.1, q.2 ++ p.2.drop q.1.length) else 0 :=
  Alg.isCuntzFamily_s.wordUnit_mul_wordUnit p q

/-- Expansion of a normal-form element by one more letter. -/
theorem Alg.nf_eq_sum (μ ν : List ι) : Alg.nf (μ, ν) = ∑ i, Alg.nf (μ ++ [i], ν ++ [i]) :=
  (Alg.isCuntzFamily_s.sum_wordProd_append_singleton μ ν).symm

/-- The normal-form elements span the Cuntz algebra. -/
theorem Alg.span_nf : Submodule.span ℂ (Set.range (Alg.nf (ι := ι))) = ⊤ := by
  set W : Submodule ℂ (Alg ι) := Submodule.span ℂ (Set.range (Alg.nf (ι := ι))) with hW
  have hmul : ∀ a ∈ W, ∀ b ∈ W, a * b ∈ W := by
    have h : W * W ≤ W := by
      rw [hW, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
      dsimp only
      rw [Alg.nf_mul_nf]
      split_ifs
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact zero_mem _
    exact fun a ha b hb => h (Submodule.mul_mem_mul ha hb)
  have hstar : ∀ a ∈ W, star a ∈ W := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      rw [Alg.star_nf]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [star_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [star_smul]
      exact Submodule.smul_mem _ _ hx
  rw [eq_top_iff]
  rintro ⟨a, ha⟩ -
  refine StarAlgebra.adjoin_induction (p := fun x hx => (⟨x, hx⟩ : Alg ι) ∈ W) ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨([i], []), by simp [Alg.nf, wordUnit]; rfl⟩
  · intro r
    have : (⟨algebraMap ℂ _ r, algebraMap_mem _ r⟩ : Alg ι) = r • Alg.nf ([], []) := by
      apply Subtype.ext
      simp [Alg.nf, wordUnit, Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · intro x y hx hy hx' hy'
    exact W.add_mem hx' hy'
  · intro x y hx hy hx' hy'
    exact hmul ⟨x, hx⟩ hx' ⟨y, hy⟩ hy'
  · intro x hx hx'
    exact hstar ⟨x, hx⟩ hx'

/-- Every element of the Cuntz algebra is a combination of normal-form elements `s_μ s_ν⋆` with
`ν` of one length `L`, for every large `L`. -/
theorem Alg.exists_forall_mem_span_nf (a : Alg ι) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      a ∈ Submodule.span ℂ (Alg.nf '' {p : List ι × List ι | p.2.length = L}) := by
  have ha : a ∈ Submodule.span ℂ (Set.range (Alg.nf (ι := ι))) := by
    rw [Alg.span_nf]
    trivial
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ha
  obtain ⟨L₀, h⟩ := exists_forall_supported_linearCombination_eq Alg.nf
    (fun μ ν => (Alg.nf_eq_sum μ ν).symm) c
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨d, hd, e⟩ := h L hL
  rw [Finsupp.mem_span_image_iff_linearCombination]
  exact ⟨d, hd, by rw [e, Finsupp.linearCombination_apply]⟩

/-- The normal-form elements `s_μ s_ν⋆` with `ν` of a fixed length are linearly independent, as a
family on the set of these pairs. -/
theorem Alg.linearIndepOn_nf [Nontrivial ι] (L : ℕ) :
    LinearIndepOn ℂ (Alg.nf (ι := ι)) {p | p.2.length = L} := by
  classical
  rw [linearIndepOn_iff]
  intro d hd h0
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  set K : ℕ := d.support.sup fun p => p.1.length with hK
  set x : ℕ → ι := fun n => if n = K then a else b with hx
  have hsupp : ∀ p ∈ d.support, p.2.length = L := fun p hp =>
    (Finsupp.mem_supported ℂ d).1 hd hp
  ext ⟨μ₀, ν₀⟩
  rw [Finsupp.zero_apply]
  by_cases hmem : (μ₀, ν₀) ∈ d.support
  swap
  · exact Finsupp.notMem_support_iff.1 hmem
  have hL : ν₀.length = L := hsupp _ hmem
  -- the matrix coefficient of `T s_ν₀` between the basis vectors at `x` and at `μ₀ x`
  let ℓ : (Space ι →L[ℂ] Space ι) →ₗ[ℂ] ℂ :=
    { toFun := fun T => (T * wordProd gen ν₀) (lp.single 2 x 1) (prepend μ₀ x)
      map_add' := fun S T => by simp [add_mul]
      map_smul' := fun c T => by simp }
  have hterm : ∀ p ∈ d.support,
      ℓ ((Alg.nf p : Alg ι) : Space ι →L[ℂ] Space ι) = if p = (μ₀, ν₀) then 1 else 0 := by
    intro p hp
    have hlen : p.2.length = ν₀.length := (hsupp p hp).trans hL.symm
    have hpK : p.1.length ≤ K := Finset.le_sup (f := fun p : List ι × List ι => p.1.length) hp
    change (((Alg.nf p : Alg ι) : Space ι →L[ℂ] Space ι) * wordProd gen ν₀)
      (lp.single 2 x 1) (prepend μ₀ x) = _
    rw [Alg.coe_nf, mul_assoc, isCuntzFamily_gen.star_wordProd_mul_wordProd_of_length_eq hlen]
    by_cases h2 : p.2 = ν₀
    · rw [if_pos h2, mul_one, wordProd_gen_single, lp.single_apply]
      by_cases h1 : p.1 = μ₀
      · have : p = (μ₀, ν₀) := Prod.ext h1 h2
        simp [this]
      · have hne : prepend μ₀ x ≠ prepend p.1 x := fun hc =>
          h1 (eq_of_prepend_eq hab hpK hc.symm)
        have hne' : p ≠ (μ₀, ν₀) := fun hc => h1 (by rw [hc])
        simp [hne, hne']
    · have hne' : p ≠ (μ₀, ν₀) := fun hc => h2 (by rw [hc])
      simp [h2, hne']
  have h1 : ℓ ((Finsupp.linearCombination ℂ Alg.nf d : Alg ι) : Space ι →L[ℂ] Space ι) = 0 := by
    rw [h0]
    simp
  rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum,
    map_sum] at h1
  have h2 : ∀ p ∈ d.support, ℓ ((d p • Alg.nf p : Alg ι) : Space ι →L[ℂ] Space ι) =
      if p = (μ₀, ν₀) then d p else 0 := by
    intro p hp
    have : ((d p • Alg.nf p : Alg ι) : Space ι →L[ℂ] Space ι) =
        d p • ((Alg.nf p : Alg ι) : Space ι →L[ℂ] Space ι) := rfl
    rw [this, map_smul, hterm p hp]
    simp
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' d.support (μ₀, ν₀) fun p => d p, if_pos hmem]
    at h1
  exact h1

/-- Linear maps out of the Cuntz algebra: a family on the pairs of words that is compatible with
the expansion by one letter is the family of values at the normal-form elements of exactly one
linear map. -/
theorem Alg.existsUnique_linearMap [Nontrivial ι] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : List ι × List ι → M) (hf : ∀ μ ν, ∑ i, f (μ ++ [i], ν ++ [i]) = f (μ, ν)) :
    ∃! F : Alg ι →ₗ[ℂ] M, ∀ p, F (Alg.nf p) = f p := by
  set ev : (List ι × List ι →₀ ℂ) →ₗ[ℂ] Alg ι := Finsupp.linearCombination ℂ Alg.nf with hev
  set φ : (List ι × List ι →₀ ℂ) →ₗ[ℂ] M := Finsupp.linearCombination ℂ f with hφ
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top, hev, Finsupp.range_linearCombination, Alg.span_nf]
  have hker : LinearMap.ker ev ≤ LinearMap.ker φ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    obtain ⟨L, h⟩ := exists_forall_supported_linearCombination_eq
      (fun p : List ι × List ι => (Alg.nf p, f p))
      (fun μ ν => by
        rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
        exact ⟨(Alg.nf_eq_sum μ ν).symm, hf μ ν⟩) c
    obtain ⟨d, hd, e⟩ := h L le_rfl
    have e1 : ev d = ev c := by
      have := congrArg (LinearMap.fst ℂ (Alg ι) M) e
      rwa [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination] at this
    have e2 : φ d = φ c := by
      have := congrArg (LinearMap.snd ℂ (Alg ι) M) e
      rwa [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination] at this
    have hd0 : d = 0 := linearIndepOn_iff.1 (Alg.linearIndepOn_nf L) d hd (by rw [← hev, e1, hc])
    rw [← e2, hd0, map_zero]
  obtain ⟨F, hF⟩ : ∃ F : Alg ι →ₗ[ℂ] M, ∀ p, F (Alg.nf p) = f p := by
    refine ⟨(LinearMap.ker ev).liftQ φ hker ∘ₗ
      (ev.quotKerEquivOfSurjective hsurj).symm.toLinearMap, fun p => ?_⟩
    have h1 : (ev.quotKerEquivOfSurjective hsurj).symm (Alg.nf p) =
        Submodule.Quotient.mk (Finsupp.single p 1) := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk, hev,
        Finsupp.linearCombination_single, one_smul]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, Submodule.liftQ_apply, hφ,
      Finsupp.linearCombination_single, one_smul]
  exact ⟨F, hF, fun G hG => LinearMap.ext_on_range Alg.span_nf fun p => by rw [hG p, hF p]⟩

end Cuntz
