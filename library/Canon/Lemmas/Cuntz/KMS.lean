import Canon.Lemmas.Cuntz.Grading
import Canon.Lemmas.Cuntz.NormalForm
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The KMS functional of the Cuntz algebra for a weight

A weight `w : ι → ℕ` on the alphabet grades the Cuntz algebra `Cuntz.Alg ι`: the normal form
`s_μ s_ν⋆` has the degree `weight w μ - weight w ν`. For a real number `q` with `∑ i, q ^ w i = 1`
the functional `Cuntz.Alg.kms w q`, with `s_μ s_ν⋆ ↦ δ_{μν} q ^ weight w μ`, is a positive
functional with the KMS property `φ (a b) = q ^ k φ (b a)` for `a` of degree `k`, and it is the only
normalised functional with this property when all weights are positive. Hence it is invariant
under every star-endomorphism that keeps the degrees of the generators.

## Main results

* `Cuntz.IsCuntzFamily.map_mem_graded`, `Cuntz.Alg.starAlgHom_mem_graded`: a star-homomorphism
  that keeps the degrees of the generators keeps all degrees.
* `Cuntz.Alg.kms_nf`: the values of the KMS functional on normal forms.
* `Cuntz.Alg.kms_mul_comm`: the KMS property.
* `Cuntz.Alg.kms_star_mul_self_nonneg`: the KMS functional is positive.
* `Cuntz.Alg.eq_kms_of_mul_comm`: uniqueness of the KMS functional.
* `Cuntz.Alg.kms_starAlgHom`: invariance under degree-preserving star-endomorphisms.
-/

open scoped ComplexConjugate ComplexOrder

namespace Cuntz

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {w : ι → ℕ}

/-! ### The grading -/

section Family

variable {B B' : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
  [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']

/-- The product along a word of elements of the degrees of its letters has the degree of the
word. -/
theorem IsCuntzFamily.wordProd_mem_graded {v : ι → B} (hv : IsCuntzFamily v) {u : ι → B}
    (hu : ∀ i, u i ∈ graded v w (w i)) (μ : List ι) :
    wordProd u μ ∈ graded v w (weight w μ) := by
  induction μ with
  | nil => simpa using one_mem_graded (v := v) (w := w)
  | cons i μ ih =>
    rw [wordProd_cons, weight_cons, Nat.cast_add]
    exact hv.mul_mem_graded (hu i) ih

/-- A star-homomorphism that sends the members of a family to elements of their degrees for a
Cuntz family of the target keeps all degrees. -/
theorem IsCuntzFamily.map_mem_graded {v : ι → B} {v' : ι → B'} (hv' : IsCuntzFamily v')
    (σ : B →⋆ₐ[ℂ] B') (hσ : ∀ i, σ (v i) ∈ graded v' w (w i)) {k : ℤ} {a : B}
    (ha : a ∈ graded v w k) : σ a ∈ graded v' w k := by
  have hword : ∀ μ : List ι, σ (wordProd v μ) = wordProd (fun i => σ (v i)) μ := fun μ => by
    simp [wordProd, map_list_prod, Function.comp_def]
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    have hp : (weight w p.1 : ℤ) - weight w p.2 = k := hp
    rw [wordUnit, map_mul, map_star, hword, hword, ← hp, sub_eq_add_neg]
    exact hv'.mul_mem_graded (hv'.wordProd_mem_graded hσ _)
      (star_mem_graded (hv'.wordProd_mem_graded hσ _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Family

/-- A star-endomorphism that keeps the degrees of the generators keeps all degrees. -/
theorem Alg.starAlgHom_mem_graded (σ : Alg ι →⋆ₐ[ℂ] Alg ι)
    (hσ : ∀ i, σ (Alg.s i) ∈ Alg.graded w (w i)) {k : ℤ} {a : Alg ι} (ha : a ∈ Alg.graded w k) :
    σ a ∈ Alg.graded w k :=
  Alg.isCuntzFamily_s.map_mem_graded σ hσ ha

/-! ### The KMS functional -/

/-- The values of the KMS functional on the normal forms: `s_μ s_ν⋆ ↦ δ_{μν} q ^ weight w μ`. -/
theorem Alg.kms_nf [Nontrivial ι] {q : ℝ} (hq : ∑ i, q ^ w i = 1) (p : List ι × List ι) :
    Alg.kms w q (Alg.nf p) = if p.1 = p.2 then (q : ℂ) ^ weight w p.1 else 0 := by
  have hex : ∃ F : Alg ι →ₗ[ℂ] ℂ, ∀ p : List ι × List ι,
      F (Alg.nf p) = if p.1 = p.2 then (q : ℂ) ^ weight w p.1 else 0 := by
    refine (Alg.existsUnique_linearMap
      (fun p => if p.1 = p.2 then (q : ℂ) ^ weight w p.1 else 0) fun μ ν => ?_).exists
    by_cases h : μ = ν
    · subst h
      have hq' : ∑ i, (q : ℂ) ^ w i = 1 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hq
      simp only [if_true, weight_append, weight_cons, weight_nil, add_zero, pow_add,
        ← Finset.mul_sum, hq', mul_one]
    · have : ∀ i, μ ++ [i] ≠ ν ++ [i] := fun i hc => h (List.append_cancel_right hc)
      simp [this, h]
  have hex' : ∀ inst : ∀ p : List ι × List ι, Decidable (p.1 = p.2),
      ∃ F : Alg ι →ₗ[ℂ] ℂ, ∀ p : List ι × List ι,
        F (Alg.nf p) = @ite _ (p.1 = p.2) (inst p) ((q : ℂ) ^ weight w p.1) 0 := by
    intro inst
    obtain ⟨F, hF⟩ := hex
    exact ⟨F, fun p => (hF p).trans (by congr)⟩
  unfold Alg.kms
  split
  next h => exact (h.choose_spec p).trans (by congr)
  next h => exact absurd (hex' _) h

/-- The KMS functional is normalised. -/
theorem Alg.kms_one [Nontrivial ι] {q : ℝ} (hq : ∑ i, q ^ w i = 1) :
    Alg.kms w q (1 : Alg ι) = 1 := by
  simpa [Alg.nf, wordUnit] using Alg.kms_nf hq (([] : List ι), ([] : List ι))

/-! #### The KMS property -/

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplying a normal-form element on the left by a generator puts the letter in front of its
first word. -/
private theorem Alg.s_mul_nf (i : ι) (μ ν : List ι) :
    Alg.s i * Alg.nf (μ, ν) = Alg.nf (i :: μ, ν) := by
  simp [Alg.nf, wordUnit, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplying a normal-form element on the right by the adjoint of a generator puts the letter in
front of its second word. -/
private theorem Alg.nf_mul_star_s (i : ι) (μ ν : List ι) :
    Alg.nf (μ, ν) * star (Alg.s i) = Alg.nf (μ, i :: ν) := by
  simp [Alg.nf, wordUnit, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplying `Alg.nf (μ, [])` on the right by a generator appends the letter to `μ`. -/
private theorem Alg.nf_nil_mul_s (i : ι) (μ : List ι) :
    Alg.nf (μ, []) * Alg.s i = Alg.nf (μ ++ [i], []) := by
  simp [Alg.nf, wordUnit, wordProd_append]

/-- Multiplying `Alg.nf (μ, j :: ν)` on the right by `Alg.s i` removes the letter `j` if `j = i`,
and gives zero otherwise. -/
private theorem Alg.nf_cons_mul_s (i j : ι) (μ ν : List ι) :
    Alg.nf (μ, j :: ν) * Alg.s i = if j = i then Alg.nf (μ, ν) else 0 := by
  have h := Alg.isCuntzFamily_s.star_mul j i
  simp only [Alg.nf, wordUnit, wordProd_cons, star_mul, mul_assoc, h]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplying `Alg.nf ([], ν)` on the left by the adjoint of a generator appends the letter to
`ν`. -/
private theorem Alg.star_s_mul_nf_nil (i : ι) (ν : List ι) :
    star (Alg.s i) * Alg.nf ([], ν) = Alg.nf ([], ν ++ [i]) := by
  simp [Alg.nf, wordUnit, wordProd_append]

/-- Multiplying `Alg.nf (j :: μ, ν)` on the left by `star (Alg.s i)` removes the letter `j` if `i =
j`, and gives zero otherwise. -/
private theorem Alg.star_s_mul_nf_cons (i j : ι) (μ ν : List ι) :
    star (Alg.s i) * Alg.nf (j :: μ, ν) = if i = j then Alg.nf (μ, ν) else 0 := by
  have h := Alg.isCuntzFamily_s.star_mul i j
  simp only [Alg.nf, wordUnit, wordProd_cons, ← mul_assoc, h]
  split_ifs <;> simp

/-- The KMS property for a generator on the left. -/
theorem Alg.kms_s_mul [Nontrivial ι] {q : ℝ} (hq : ∑ i, q ^ w i = 1) (i : ι) (b : Alg ι) :
    Alg.kms w q (Alg.s i * b) = (q : ℂ) ^ w i * Alg.kms w q (b * Alg.s i) := by
  have key : (Alg.kms w q).comp (LinearMap.mulLeft ℂ (Alg.s i)) =
      ((q : ℂ) ^ w i) • (Alg.kms w q).comp (LinearMap.mulRight ℂ (Alg.s i)) := by
    refine LinearMap.ext_on_range Alg.span_nf fun p => ?_
    obtain ⟨μ, ν⟩ := p
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [Alg.s_mul_nf, Alg.kms_nf hq]
    cases ν with
    | nil => rw [Alg.nf_nil_mul_s, Alg.kms_nf hq]; simp
    | cons j ν =>
      rw [Alg.nf_cons_mul_s]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, Alg.kms_nf hq]
        by_cases hμν : μ = ν
        · simp [hμν, pow_add]
        · simp [hμν]
      · have : ¬ i = j := fun h => hji h.symm
        simp [hji, this]
  exact LinearMap.congr_fun key b

/-- The KMS property for the adjoint of a generator on the right. -/
theorem Alg.kms_mul_star_s [Nontrivial ι] {q : ℝ} (hq : ∑ i, q ^ w i = 1) (i : ι) (b : Alg ι) :
    Alg.kms w q (b * star (Alg.s i)) = (q : ℂ) ^ w i * Alg.kms w q (star (Alg.s i) * b) := by
  have key : (Alg.kms w q).comp (LinearMap.mulRight ℂ (star (Alg.s i))) =
      ((q : ℂ) ^ w i) • (Alg.kms w q).comp (LinearMap.mulLeft ℂ (star (Alg.s i))) := by
    refine LinearMap.ext_on_range Alg.span_nf fun p => ?_
    obtain ⟨μ, ν⟩ := p
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [Alg.nf_mul_star_s, Alg.kms_nf hq]
    cases μ with
    | nil => rw [Alg.star_s_mul_nf_nil, Alg.kms_nf hq]; simp
    | cons j μ =>
      rw [Alg.star_s_mul_nf_cons]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, Alg.kms_nf hq]
        by_cases hμν : μ = ν
        · simp [hμν, pow_add]
        · simp [hμν]
      · have : ¬ j = i := fun h => hij h.symm
        simp [hij, this]
  exact LinearMap.congr_fun key b

/-- The KMS property for a word on the left. -/
theorem Alg.kms_wordProd_mul [Nontrivial ι] {q : ℝ} (hq : ∑ i, q ^ w i = 1) (μ : List ι)
    (b : Alg ι) :
    Alg.kms w q (wordProd Alg.s μ * b) =
      (q : ℂ) ^ weight w μ * Alg.kms w q (b * wordProd Alg.s μ) := by
  induction μ generalizing b with
  | nil => simp
  | cons i μ ih =>
    rw [wordProd_cons, mul_assoc, Alg.kms_s_mul hq, mul_assoc, ih, weight_cons, pow_add,
      mul_assoc, mul_assoc]

/-- The KMS property for the adjoint of a word on the right. -/
theorem Alg.kms_mul_star_wordProd [Nontrivial ι] {q : ℝ} (hq : ∑ i, q ^ w i = 1) (ν : List ι)
    (b : Alg ι) :
    Alg.kms w q (b * star (wordProd Alg.s ν)) =
      (q : ℂ) ^ weight w ν * Alg.kms w q (star (wordProd Alg.s ν) * b) := by
  induction ν generalizing b with
  | nil => simp
  | cons i ν ih =>
    rw [wordProd_cons, star_mul, ← mul_assoc, Alg.kms_mul_star_s hq, ← mul_assoc, ih, weight_cons,
      pow_add, mul_assoc, mul_assoc]

/-- The KMS property. -/
theorem Alg.kms_mul_comm [Nontrivial ι] {q : ℝ} (hq0 : 0 < q) (hq : ∑ i, q ^ w i = 1) {k : ℤ}
    {a : Alg ι} (ha : a ∈ Alg.graded w k) (b : Alg ι) :
    Alg.kms w q (a * b) = (q : ℂ) ^ k * Alg.kms w q (b * a) := by
  have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    have hp : (weight w p.1 : ℤ) - weight w p.2 = k := hp
    have h1 : Alg.kms w q (Alg.nf p * b) = (q : ℂ) ^ weight w p.1 *
        Alg.kms w q (star (wordProd Alg.s p.2) * b * wordProd Alg.s p.1) := by
      rw [Alg.nf, wordUnit, mul_assoc, Alg.kms_wordProd_mul hq]
    have h2 : Alg.kms w q (b * Alg.nf p) = (q : ℂ) ^ weight w p.2 *
        Alg.kms w q (star (wordProd Alg.s p.2) * b * wordProd Alg.s p.1) := by
      rw [Alg.nf, wordUnit, ← mul_assoc, Alg.kms_mul_star_wordProd hq, mul_assoc]
    change Alg.kms w q (Alg.nf p * b) = (q : ℂ) ^ k * Alg.kms w q (b * Alg.nf p)
    rw [h1, h2, ← mul_assoc, ← hp, zpow_sub₀ hq0', zpow_natCast, zpow_natCast,
      div_mul_cancel₀ _ (pow_ne_zero _ hq0')]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, mul_add, map_add, map_add, hx, hy, mul_add]
  | smul c x _ hx =>
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul]
    ring

/-! #### Positivity and faithfulness -/

/-- `Alg.kms w q` takes the value `1` on `star (wordProd Alg.s μ) * wordProd Alg.s μ'` if `μ = μ'`,
and `0` otherwise. -/
private theorem Alg.kms_star_wordProd_mul_wordProd [Nontrivial ι] {q : ℝ} (hq0 : 0 < q)
    (hq : ∑ i, q ^ w i = 1) (μ μ' : List ι) :
    Alg.kms w q (star (wordProd Alg.s μ) * wordProd Alg.s μ') = if μ = μ' then 1 else 0 := by
  have hq0' : (q : ℂ) ^ weight w μ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq0.ne')
  have h := Alg.kms_mul_star_wordProd hq μ (wordProd Alg.s μ')
  have h' := Alg.kms_nf hq (μ', μ)
  rw [Alg.nf, wordUnit] at h'
  rw [h'] at h
  by_cases hμ : μ = μ'
  · subst hμ
    rw [if_pos rfl] at h ⊢
    exact mul_left_cancel₀ hq0' (by rw [← h, mul_one])
  · have : ¬ μ' = μ := fun h' => hμ h'.symm
    rw [if_neg this] at h
    rw [if_neg hμ]
    exact (mul_eq_zero.mp h.symm).resolve_left hq0'

/-- Normal-form elements whose second words have equal length are orthogonal for `Alg.kms w q`, and
`star (Alg.nf p) * Alg.nf p` has value `q ^ weight w p.2`. -/
private theorem Alg.kms_star_nf_mul_nf [Nontrivial ι] {q : ℝ} (hq0 : 0 < q)
    (hq : ∑ i, q ^ w i = 1) {p p' : List ι × List ι} (h : p.2.length = p'.2.length) :
    Alg.kms w q (star (Alg.nf p) * Alg.nf p') = if p = p' then (q : ℂ) ^ weight w p.2 else 0 := by
  obtain ⟨μ, ν⟩ := p
  obtain ⟨μ', ν'⟩ := p'
  have h : ν.length = ν'.length := h
  have e : star (Alg.nf (μ, ν)) * Alg.nf (μ', ν') = wordProd Alg.s ν *
      (star (wordProd Alg.s μ) * wordProd Alg.s μ' * star (wordProd Alg.s ν')) := by
    simp [Alg.nf, wordUnit, mul_assoc]
  rw [e, Alg.kms_wordProd_mul hq, mul_assoc,
    Alg.isCuntzFamily_s.star_wordProd_mul_wordProd_of_length_eq h.symm]
  by_cases hν : ν' = ν
  · subst hν
    rw [if_pos rfl, mul_one, Alg.kms_star_wordProd_mul_wordProd hq0 hq]
    by_cases hμ : μ = μ'
    · simp [hμ]
    · simp [hμ]
  · have : ¬ ν = ν' := fun h' => hν h'.symm
    simp [hν, this]

/-- For a combination `a` of normal-form elements whose second words have one length, `Alg.kms w q
(star a * a)` is the sum of the squared norms of the coefficients weighted by `q ^ weight w p.2`. -/
private theorem Alg.kms_star_mul_self_linearCombination [Nontrivial ι] {q : ℝ} (hq0 : 0 < q)
    (hq : ∑ i, q ^ w i = 1) {L : ℕ} (l : List ι × List ι →₀ ℂ)
    (hl : ∀ p ∈ l.support, p.2.length = L) :
    Alg.kms w q (star (Finsupp.linearCombination ℂ Alg.nf l) *
        Finsupp.linearCombination ℂ Alg.nf l) =
      ((∑ p ∈ l.support, ‖l p‖ ^ 2 * q ^ weight w p.2 : ℝ) : ℂ) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, star_sum, Finset.sum_mul, map_sum,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single p]
  · rw [star_smul, smul_mul_smul_comm, map_smul, Alg.kms_star_nf_mul_nf hq0 hq rfl, if_pos rfl,
      smul_eq_mul, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  · intro p' hp' hne
    rw [star_smul, smul_mul_smul_comm, map_smul,
      Alg.kms_star_nf_mul_nf hq0 hq (by rw [hl p hp, hl p' hp']), if_neg hne.symm, smul_zero]
  · intro h
    exact absurd hp h

/-- Every element `a` of the Cuntz algebra is a combination of normal-form elements for which
`Alg.kms w q (star a * a)` is the sum of the squared norms of the coefficients weighted by `q ^
weight w p.2`. -/
private theorem Alg.exists_eq_linearCombination [Nontrivial ι] {q : ℝ} (hq0 : 0 < q)
    (hq : ∑ i, q ^ w i = 1) (a : Alg ι) :
    ∃ l : List ι × List ι →₀ ℂ, Finsupp.linearCombination ℂ Alg.nf l = a ∧
      Alg.kms w q (star a * a) = ((∑ p ∈ l.support, ‖l p‖ ^ 2 * q ^ weight w p.2 : ℝ) : ℂ) := by
  obtain ⟨L, hL⟩ := Alg.exists_forall_mem_span_nf a
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp (hL L le_rfl)
  exact ⟨l, rfl, Alg.kms_star_mul_self_linearCombination hq0 hq l fun p hp => hl hp⟩

/-- The KMS functional is positive. -/
theorem Alg.kms_star_mul_self_nonneg [Nontrivial ι] {q : ℝ} (hq0 : 0 < q)
    (hq : ∑ i, q ^ w i = 1) (a : Alg ι) : 0 ≤ Alg.kms w q (star a * a) := by
  obtain ⟨l, -, h⟩ := Alg.exists_eq_linearCombination hq0 hq a
  rw [h, Complex.zero_le_real]
  exact Finset.sum_nonneg fun p _ => by positivity

/-! #### Uniqueness and invariance -/

omit [DecidableEq ι] in
/-- With at least two letters the parameter of the KMS functional is less than one. -/
theorem lt_one_of_sum_pow_eq_one [Nontrivial ι] {q : ℝ} (hq0 : 0 < q) (hq : ∑ i, q ^ w i = 1) :
    q < 1 := by
  classical
  by_contra hq1
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have h1 : ∀ i, 1 ≤ q ^ w i := fun i => one_le_pow₀ (not_lt.mp hq1)
  have h2 : q ^ w i + q ^ w j ≤ ∑ i, q ^ w i := by
    rw [← Finset.sum_pair (f := fun i => q ^ w i) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ => (pow_pos hq0 _).le
  linarith [h1 i, h1 j]

omit [Fintype ι] [DecidableEq ι] in
/-- A nonempty word has positive weight when every letter has. -/
private theorem weight_pos_of_ne_nil (hw : ∀ i, 0 < w i) {κ : List ι} (hκ : κ ≠ []) :
    0 < weight w κ := by
  cases κ with
  | nil => exact absurd rfl hκ
  | cons i κ => rw [weight_cons]; exact Nat.add_pos_left (hw i) _

/-- Uniqueness: a linear functional with the KMS property and the value `1` at `1` is the KMS
functional. -/
theorem Alg.eq_kms_of_mul_comm [Nontrivial ι] {q : ℝ} (hq0 : 0 < q) (hq : ∑ i, q ^ w i = 1)
    (hw : ∀ i, 0 < w i) (F : Alg ι →ₗ[ℂ] ℂ) (h1 : F 1 = 1)
    (hF : ∀ (k : ℤ) (a : Alg ι), a ∈ Alg.graded w k → ∀ b, F (a * b) = (q : ℂ) ^ k * F (b * a)) :
    F = Alg.kms w q := by
  have hq1 : q < 1 := lt_one_of_sum_pow_eq_one hq0 hq
  -- `F` vanishes in the degrees other than zero
  have hzero : ∀ (k : ℤ), k ≠ 0 → ∀ a ∈ Alg.graded w k, F a = 0 := by
    intro k hk a ha
    have h := hF k a ha 1
    rw [mul_one, one_mul] at h
    have hne : (q : ℂ) ^ k ≠ 1 := by
      rw [← Complex.ofReal_zpow, Ne, Complex.ofReal_eq_one, zpow_eq_one_iff_right₀ hq0.le hq1.ne]
      exact hk
    by_contra hFa
    exact hne (mul_right_cancel₀ hFa (by rw [← h, one_mul]))
  refine LinearMap.ext_on_range Alg.span_nf fun p => ?_
  obtain ⟨μ, ν⟩ := p
  rw [Alg.kms_nf hq]
  by_cases hdeg : (weight w μ : ℤ) - weight w ν = 0
  · have hwt : weight w μ = weight w ν := by exact_mod_cast sub_eq_zero.mp hdeg
    have h := hF (weight w μ) (wordProd Alg.s μ)
      (Alg.isCuntzFamily_s.wordProd_mem_graded (Alg.s_mem_graded w) μ) (star (wordProd Alg.s ν))
    rw [zpow_natCast, Alg.isCuntzFamily_s.star_wordProd_mul_wordProd] at h
    rw [Alg.nf, wordUnit, h]
    by_cases hμν : μ = ν
    · subst hμν
      simp [h1]
    · rw [if_neg hμν]
      have h3 : ¬ ν <+: μ := by
        intro hpre
        obtain ⟨κ, rfl⟩ := hpre
        rw [weight_append] at hwt
        have hκ : κ = [] := by
          by_contra hκ
          have := weight_pos_of_ne_nil hw hκ
          omega
        exact hμν (by rw [hκ, List.append_nil])
      have h4 : ¬ μ <+: ν := by
        intro hpre
        obtain ⟨κ, rfl⟩ := hpre
        rw [weight_append] at hwt
        have hκ : κ = [] := by
          by_contra hκ
          have := weight_pos_of_ne_nil hw hκ
          omega
        exact hμν (by rw [hκ, List.append_nil])
      simp [h3, h4]
  · rw [hzero _ hdeg _ (Alg.nf_mem_graded w (μ, ν)), if_neg]
    intro hμν
    exact hdeg (by rw [show μ = ν from hμν, sub_self])

/-- Invariance: the KMS functional is invariant under every star-endomorphism that keeps the
degrees of the generators. -/
theorem Alg.kms_starAlgHom [Nontrivial ι] {q : ℝ} (hq0 : 0 < q) (hq : ∑ i, q ^ w i = 1)
    (hw : ∀ i, 0 < w i) (σ : Alg ι →⋆ₐ[ℂ] Alg ι)
    (hσ : ∀ i, σ (Alg.s i) ∈ Alg.graded w (w i)) (a : Alg ι) :
    Alg.kms w q (σ a) = Alg.kms w q a := by
  have h := Alg.eq_kms_of_mul_comm hq0 hq hw ((Alg.kms w q).comp σ.toAlgHom.toLinearMap)
    (by simp [Alg.kms_one hq]) fun k a ha b => by
      simpa using Alg.kms_mul_comm hq0 hq (Alg.starAlgHom_mem_graded σ hσ ha) (σ b)
  exact LinearMap.congr_fun h a

end Cuntz
