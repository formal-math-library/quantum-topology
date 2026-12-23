import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Cuntz algebra of a finite alphabet as an algebra of operators

For an alphabet `ι` the infinite words `ℕ → ι` carry the maps `cons i` (put the letter `i` in
front), which are injective with disjoint ranges covering all infinite words. On the Hilbert
space `Cuntz.Space ι` of square-summable functions on the infinite words they give the operators
`Cuntz.ann i` (composition with `cons i`) and their adjoints `Cuntz.gen i`, which form a Cuntz
family: `(gen i)⋆ gen j = δ_{ij}` and `∑ i, gen i (gen i)⋆ = 1`. The star-subalgebra of operators
that they generate is `Cuntz.Alg ι`.

## Main definitions

* `Cuntz.IsCuntzFamily v`: the family `v : ι → B` of a star-ring satisfies the Cuntz relations.
* `Cuntz.wordProd v μ`: the product of `v` along the word `μ`.
* `Cuntz.Space ι`, `Cuntz.ann`, `Cuntz.gen`, `Cuntz.Alg ι`, `Cuntz.Alg.s`.
* `Cuntz.wordUnit v (μ, ν)`: the element `v_μ (v_ν)⋆`; `Cuntz.Alg.nf (μ, ν)`: the normal-form
  element `s_μ s_ν⋆` of the Cuntz algebra.
-/

open scoped InnerProductSpace

namespace Cuntz

universe u

/-- A *Cuntz family* in a star-ring: `(v i)⋆ v j = δ_{ij}` and `∑ i, v i (v i)⋆ = 1`. -/
structure IsCuntzFamily {ι : Type*} {B : Type*} [Fintype ι] [DecidableEq ι] [Ring B] [StarRing B]
    (v : ι → B) : Prop where
  /-- The members are isometries with pairwise orthogonal ranges. -/
  star_mul : ∀ i j, star (v i) * v j = if i = j then 1 else 0
  /-- The range projections add up to one. -/
  sum_mul_star : ∑ i, v i * star (v i) = 1

/-- The product of a family along a word. -/
def wordProd {ι : Type*} {B : Type*} [Monoid B] (v : ι → B) (μ : List ι) : B :=
  (μ.map v).prod

/-- The product along the empty word is `1`. -/
@[simp]
theorem wordProd_nil {ι : Type*} {B : Type*} [Monoid B] (v : ι → B) : wordProd v [] = 1 := rfl

/-- The product along `i :: μ` is `v i` times the product along `μ`. -/
@[simp]
theorem wordProd_cons {ι : Type*} {B : Type*} [Monoid B] (v : ι → B) (i : ι) (μ : List ι) :
    wordProd v (i :: μ) = v i * wordProd v μ := by
  simp [wordProd]

/-- The product along a concatenation of words is the product of the two products. -/
theorem wordProd_append {ι : Type*} {B : Type*} [Monoid B] (v : ι → B) (μ ν : List ι) :
    wordProd v (μ ++ ν) = wordProd v μ * wordProd v ν := by
  simp [wordProd]

variable {ι : Type u}

/-- The infinite word `x` with the letter `i` put in front. -/
def cons (i : ι) (x : ℕ → ι) : ℕ → ι
  | 0 => i
  | n + 1 => x n

/-- The infinite word `x` without its first letter. -/
def tail (x : ℕ → ι) : ℕ → ι := fun n => x (n + 1)

/-- The first letter of `cons i x` is `i`. -/
@[simp]
theorem cons_zero (i : ι) (x : ℕ → ι) : cons i x 0 = i := rfl

/-- After its first letter the sequence `cons i x` is `x`. -/
@[simp]
theorem cons_succ (i : ι) (x : ℕ → ι) (n : ℕ) : cons i x (n + 1) = x n := rfl

/-- Dropping the first letter of `cons i x` gives back `x`. -/
@[simp]
theorem tail_cons (i : ι) (x : ℕ → ι) : tail (cons i x) = x := rfl

/-- A sequence is its first letter put in front of its tail. -/
@[simp]
theorem cons_head_tail (x : ℕ → ι) : cons (x 0) (tail x) = x := by
  funext n
  cases n <;> rfl

/-- Putting a fixed letter in front of a sequence is injective. -/
theorem cons_injective (i : ι) : Function.Injective (cons i) := fun x y h => by
  have := congrArg tail h
  simpa using this

variable (ι) in
/-- The Hilbert space of square-summable functions on the infinite words in the alphabet `ι`. -/
abbrev Space : Type u := lp (fun _ : ℕ → ι => ℂ) 2

/-- Composition with `cons i` preserves square-summability. -/
theorem memℓp_comp_cons (i : ι) (f : Space ι) : Memℓp (fun x => f (cons i x)) 2 := by
  refine memℓp_gen' (C := ‖f‖ ^ (2 : ENNReal).toReal) fun s => ?_
  classical
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h1 := lp.sum_rpow_le_norm_rpow hp f (s.image (cons i))
  rwa [Finset.sum_image (fun a _ b _ hab => cons_injective i hab)] at h1

/-- Composition with `cons i`, as a linear map. -/
noncomputable def annLin (i : ι) : Space ι →ₗ[ℂ] Space ι where
  toFun f := ⟨fun x => f (cons i x), memℓp_comp_cons i f⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

/-- The linear map underlying the operator `ann i` has norm at most one. -/
theorem norm_annLin_le (i : ι) (f : Space ι) : ‖annLin i f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  classical
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg f) fun s => ?_
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h1 := lp.sum_rpow_le_norm_rpow hp f (s.image (cons i))
  rwa [Finset.sum_image (fun a _ b _ hab => cons_injective i hab)] at h1

/-- The operator `f ↦ f ∘ cons i` on `Cuntz.Space ι`: it removes a leading letter `i` and kills
the words that begin with another letter. -/
noncomputable def ann (i : ι) : Space ι →L[ℂ] Space ι :=
  (annLin i).mkContinuous 1 (norm_annLin_le i)

/-- The operator that puts the letter `i` in front: the adjoint of `Cuntz.ann i`. -/
noncomputable def gen (i : ι) : Space ι →L[ℂ] Space ι :=
  ContinuousLinearMap.adjoint (ann i)

/-- The operator `ann i` evaluates a function at the sequences that begin with `i`. -/
@[simp]
theorem ann_apply (i : ι) (f : Space ι) (x : ℕ → ι) : ann i f x = f (cons i x) := rfl

/-- The adjoint of the generator `gen i` is `ann i`. -/
theorem star_gen (i : ι) : star (gen i) = ann i := by
  rw [ContinuousLinearMap.star_eq_adjoint, gen, ContinuousLinearMap.adjoint_adjoint]

open Classical in
/-- `ann i` sends the basis vector at `y` to the one at the tail of `y` if `y` begins with `i`, and
to zero otherwise. -/
theorem ann_single (i : ι) (y : ℕ → ι) (c : ℂ) :
    ann i (lp.single 2 y c) = if y 0 = i then lp.single 2 (tail y) c else 0 := by
  ext x
  rw [ann_apply, lp.single_apply]
  by_cases h : y 0 = i
  · rw [if_pos h, lp.single_apply]
    by_cases hx : x = tail y
    · subst hx
      have : cons i (tail y) = y := by rw [← h]; exact cons_head_tail y
      simp [this]
    · have : cons i x ≠ y := fun hc => hx (by rw [← hc]; rfl)
      simp [this, hx]
  · rw [if_neg h]
    have : cons i x ≠ y := fun hc => h (by rw [← hc]; rfl)
    simp [this]

open Classical in
/-- The value of `gen i f` at `y` is `f (tail y)` if `y` begins with `i`, and zero otherwise. -/
theorem gen_apply (i : ι) (f : Space ι) (y : ℕ → ι) :
    gen i f y = if y 0 = i then f (tail y) else 0 := by
  have h1 : gen i f y = ⟪lp.single 2 y (1 : ℂ), gen i f⟫_ℂ := by
    rw [lp.inner_single_left]; simp
  rw [h1, gen, ContinuousLinearMap.adjoint_inner_right, ann_single]
  split_ifs with h
  · rw [lp.inner_single_left]; simp
  · simp

/-- The first Cuntz relation: `ann i * gen j` is `1` if `i = j` and `0` otherwise. -/
theorem ann_mul_gen [DecidableEq ι] (i j : ι) :
    ann i * gen j = if i = j then 1 else 0 := by
  ext f x
  rw [mul_apply_eq_comp, ann_apply, gen_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- The second Cuntz relation: the range projections `gen i * ann i` sum to `1`. -/
theorem sum_gen_mul_ann [Fintype ι] :
    ∑ i, gen i * ann i = (1 : Space ι →L[ℂ] Space ι) := by
  ext f y
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [mul_apply_eq_comp, gen_apply, ann_apply]
  rw [Finset.sum_eq_single (y 0)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The operators `Cuntz.gen i` form a Cuntz family. -/
theorem isCuntzFamily_gen [Fintype ι] [DecidableEq ι] :
    IsCuntzFamily (gen : ι → Space ι →L[ℂ] Space ι) where
  star_mul i j := by rw [star_gen, ann_mul_gen]
  sum_mul_star := by simp_rw [star_gen]; exact sum_gen_mul_ann

variable (ι) in
/-- The *Cuntz algebra* of the alphabet `ι`: the star-algebra of operators on `Cuntz.Space ι`
generated by the isometries `Cuntz.gen i`. -/
noncomputable def Alg : StarSubalgebra ℂ (Space ι →L[ℂ] Space ι) :=
  StarAlgebra.adjoin ℂ (Set.range gen)

/-- The generating isometries, as elements of the Cuntz algebra. -/
noncomputable def Alg.s (i : ι) : Alg ι :=
  ⟨gen i, StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self i)⟩

/-- The generator `Alg.s i` of the Cuntz algebra is the operator `gen i`. -/
@[simp]
theorem Alg.coe_s (i : ι) : ((Alg.s i : Alg ι) : Space ι →L[ℂ] Space ι) = gen i := rfl

/-- The generators of the Cuntz algebra form a Cuntz family. -/
theorem Alg.isCuntzFamily_s [Fintype ι] [DecidableEq ι] : IsCuntzFamily (Alg.s : ι → Alg ι) where
  star_mul i j := by
    apply Subtype.ext
    have := (isCuntzFamily_gen (ι := ι)).star_mul i j
    by_cases h : i = j <;> simpa [h] using this
  sum_mul_star := by
    apply Subtype.ext
    have := (isCuntzFamily_gen (ι := ι)).sum_mul_star
    simpa using this

/-- The element `v_μ (v_ν)⋆` attached to a pair of words `(μ, ν)` and a family `v`. -/
def wordUnit {B : Type*} [Monoid B] [Star B] (v : ι → B) (p : List ι × List ι) : B :=
  wordProd v p.1 * star (wordProd v p.2)

/-- The normal-form element `s_μ s_ν⋆` of the Cuntz algebra attached to a pair of words. -/
noncomputable def Alg.nf (p : List ι × List ι) : Alg ι :=
  wordUnit Alg.s p

end Cuntz
