import Canon.KZ.ReducedEquation
import Canon.Lemmas.KZ.NormalisedSolutions
import Canon.Lemmas.KZAssociator.Values

/-!
# Tests for the normalised solutions of the reduced Knizhnik–Zamolodchikov equation

The domain and the word coefficients are checked on small cases. The solution normalised at `0`
and the solution normalised at `1` exist, are unique on the domain and have invertible values;
their terms of degree one are computed, and they are told apart by the coefficient of the word
`A B`, which differs by `ζ(2) = π ^ 2 / 6` between the two. Every solution is the solution
normalised at `0` times a constant series, and the normalisation fixes this series.
-/

namespace KZ

open KZAssociator

/-- The point `1 / 2` lies in the domain between the singular points. -/
theorem half_mem_lens : (2⁻¹ : ℂ) ∈ lens :=
  KZAssociator.half_mem_lens

/-- The singular point `0` does not lie in the domain. -/
theorem zero_notMem_lens : (0 : ℂ) ∉ lens := fun h => by
  have := h.2
  simp at this

/-- The singular point `1` does not lie in the domain. -/
theorem one_notMem_lens : (1 : ℂ) ∉ lens := fun h => by
  have := h.1
  simp at this

/-- The domain is symmetric under `z ↦ 1 - z`. -/
theorem one_sub_mem_lens {z : ℂ} (hz : z ∈ lens) : 1 - z ∈ lens :=
  KZAssociator.one_sub_mem_lens hz

/-- The coefficient of a word is additive in the series. -/
theorem wordCoeff_add (w : FreeMonoid (Fin 2))
    (x y : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    wordCoeff w (x + y) = wordCoeff w x + wordCoeff w y := by
  simp only [wordCoeff, map_add, Finsupp.add_apply]

/-- The coefficient of a word is homogeneous in the series. -/
theorem wordCoeff_smul (w : FreeMonoid (Fin 2)) (c : ℂ)
    (x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    wordCoeff w (c • x) = c * wordCoeff w x := by
  simp only [wordCoeff, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The empty word has coefficient `1` in the series `1`. -/
theorem wordCoeff_one_one :
    wordCoeff 1 (1 : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) = 1 := by
  have h : (1 : FreeAlgebra ℂ (Fin 2)) = FreeAlgebra.basisFreeMonoid ℂ (Fin 2) 1 := by
    rw [FreeAlgebra.basisFreeMonoid_apply, map_one]
  rw [wordCoeff, FreeMonoid.length_one, GradedCompletion.component_zero_one, h,
    Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The coefficient of a one-letter word in a variable: `1` for the same letter, `0` for the
other one. -/
theorem wordCoeff_of_gen (i j : Fin 2) :
    wordCoeff (FreeMonoid.of i) (gen j) = if i = j then 1 else 0 := by
  have h : GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 (gen j) =
      FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.of j) := by
    rw [gen, GradedCompletion.component_ofHomogeneous_self, FreeAlgebra.basisFreeMonoid_apply,
      FreeMonoid.lift_eval_of]
  classical
  rw [wordCoeff, FreeMonoid.length_of, h, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hij : i = j
  · rw [if_pos (by rw [hij]), if_pos hij]
  · rw [if_neg (fun e => hij (FreeMonoid.of_injective e).symm), if_neg hij]

/-- Words are read from left to right: the product `A B` of the two variables contains the word
`A B` and not the word `B A`. -/
theorem wordCoeff_gen_mul_gen :
    wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 1) (gen 0 * gen 1) = 1 ∧
      wordCoeff (FreeMonoid.of 1 * FreeMonoid.of 0) (gen 0 * gen 1) = 0 := by
  have h : GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 2 (gen 0 * gen 1) =
      FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.of 0 * FreeMonoid.of 1) := by
    rw [gen, component_ofHomogeneous_one_mul, gen,
      GradedCompletion.component_ofHomogeneous_self, FreeAlgebra.basisFreeMonoid_apply, map_mul,
      FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
  have hl : ∀ i j : Fin 2, (FreeMonoid.of i * FreeMonoid.of j).length = 2 := fun i j => by
    rw [FreeMonoid.length_mul, FreeMonoid.length_of, FreeMonoid.length_of]
  have hne : FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1 ≠ FreeMonoid.of 1 * FreeMonoid.of 0 := by
    intro e
    have h2 := congrArg FreeMonoid.toList e
    simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at h2
  classical
  constructor
  · rw [wordCoeff, hl, h, Module.Basis.repr_self, Finsupp.single_eq_same]
  · rw [wordCoeff, hl, h, Module.Basis.repr_self, Finsupp.single_apply, if_neg hne]

/-- The constant series `1` is not a solution of the reduced equation. -/
theorem not_isSolution_one :
    ¬ IsSolution fun _ => (1 : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) := by
  intro h
  have h1 := (h 2⁻¹ half_mem_lens (FreeMonoid.of 0)).unique (hasDerivAt_const _ _)
  rw [mul_one, wordCoeff_add, wordCoeff_smul, wordCoeff_smul, wordCoeff_of_gen, wordCoeff_of_gen,
    if_pos rfl, if_neg (by decide), mul_one, mul_zero, add_zero, inv_inv] at h1
  exact two_ne_zero h1

/-- A solution of the reduced equation times a constant series on the right is a solution. -/
theorem IsSolution.mul_const {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h : IsSolution G) (C : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    IsSolution fun z => G z * C :=
  fun z hz w => free_hasDerivAt_mul_const (letter 0) (letter 1) (h z hz) C w

/-- In a solution `G` of the reduced equation the coefficient of the one-letter word `A` has
the derivative `c / z` and the coefficient of the one-letter word `B` has the derivative
`c / (z - 1)`, where `c` is the constant term of `G(z)`: the variable `A` belongs to the
singular point `0` and the variable `B` to the singular point `1`, with `z - 1` and not `1 - z`
in the denominator. -/
theorem IsSolution.hasDerivAt_wordCoeff_of
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h : IsSolution G) {z : ℂ}
    (hz : z ∈ lens) :
    HasDerivAt (fun t => wordCoeff (FreeMonoid.of 0) (G t)) (z⁻¹ * wordCoeff 1 (G z)) z ∧
      HasDerivAt (fun t => wordCoeff (FreeMonoid.of 1) (G t))
        ((z - 1)⁻¹ * wordCoeff 1 (G z)) z := by
  have key : ∀ u : Fin 2,
      wordCoeff (FreeMonoid.of u) ((z⁻¹ • gen 0 + (z - 1)⁻¹ • gen 1) * G z) =
        ((if u = 0 then z⁻¹ else 0) + if u = 1 then (z - 1)⁻¹ else 0) * wordCoeff 1 (G z) :=
    fun u => free_repr_of_letter_mul z⁻¹ (z - 1)⁻¹ 0 1 u (G z)
  constructor
  · have h0 := h z hz (FreeMonoid.of 0)
    rwa [key, if_pos rfl, if_neg (by decide), add_zero] at h0
  · have h1 := h z hz (FreeMonoid.of 1)
    rwa [key, if_neg (by decide), if_pos rfl, zero_add] at h1

/-- Both normalised solutions exist (the first half of Lemma 10.1.8). -/
theorem exists_isSolutionAtZero_and_exists_isSolutionAtOne :
    (∃ G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), IsSolutionAtZero G) ∧
      ∃ G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), IsSolutionAtOne G :=
  ⟨⟨_, isSolutionAtZero_kzG0⟩, ⟨_, isSolutionAtOne_kzG1⟩⟩

/-- Uniqueness of the solution normalised at `0` (the second half of Lemma 10.1.8). -/
theorem IsSolutionAtZero.unique {G G' : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h : IsSolutionAtZero G) (h' : IsSolutionAtZero G') {z : ℂ} (hz : z ∈ lens) : G z = G' z :=
  (h.eq_kzG0 hz).trans (h'.eq_kzG0 hz).symm

/-- Uniqueness of the solution normalised at `1` (the second half of Lemma 10.1.8). -/
theorem IsSolutionAtOne.unique {G G' : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h : IsSolutionAtOne G) (h' : IsSolutionAtOne G') {z : ℂ} (hz : z ∈ lens) : G z = G' z :=
  (h.eq_kzG1 hz).trans (h'.eq_kzG1 hz).symm

/-- Every solution of the reduced equation on the domain is the solution normalised at `0`
times a constant series on the right. -/
theorem IsSolution.exists_eq_mul_const
    {G G₀ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h : IsSolution G)
    (h₀ : IsSolutionAtZero G₀) :
    ∃ C : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), ∀ z ∈ lens, G z = G₀ z * C := by
  obtain ⟨C, hC⟩ := free_exists_eq_kzG0_mul (letter 0) (letter 1) h
  exact ⟨C, fun z hz => by rw [hC z hz, h₀.eq_kzG0 hz]⟩

/-- The values of a solution normalised at `1` are invertible series with constant term `1` at
every point of the domain. -/
theorem IsSolutionAtOne.isUnit {G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₁ : IsSolutionAtOne G₁) {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 0 (G₁ z) = 1 ∧
      IsUnit (G₁ z) := by
  rw [h₁.eq_kzG1 hz]
  exact ⟨component_zero_kzG1 _ _ z,
    GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero_kzG1 _ _ z)⟩

/-- The values of a solution normalised at `0` are invertible series with constant term `1` at
every point of the domain. -/
theorem IsSolutionAtZero.isUnit {G₀ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₀ : IsSolutionAtZero G₀) {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 0 (G₀ z) = 1 ∧
      IsUnit (G₀ z) := by
  rw [h₀.eq_kzG0 hz]
  exact ⟨component_zero_kzG0 _ _ z,
    GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero_kzG0 _ _ z)⟩

/-- The term of degree one of the solution normalised at `0` is `log z A + log (1 - z) B`. -/
theorem IsSolutionAtZero.component_one
    {G₀ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h₀ : IsSolutionAtZero G₀)
    {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 (G₀ z) =
      Complex.log z • FreeAlgebra.ι ℂ (0 : Fin 2) +
        Complex.log (1 - z) • FreeAlgebra.ι ℂ (1 : Fin 2) := by
  rw [h₀.eq_kzG0 hz, component_one_kzG0 _ _ hz, add_comm]
  rfl

/-- The term of degree one of the solution normalised at `1` is `log z A + log (1 - z) B`
as well: the two normalised solutions agree up to degree one. -/
theorem IsSolutionAtOne.component_one
    {G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h₁ : IsSolutionAtOne G₁)
    {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 (G₁ z) =
      Complex.log z • FreeAlgebra.ι ℂ (0 : Fin 2) +
        Complex.log (1 - z) • FreeAlgebra.ι ℂ (1 : Fin 2) := by
  rw [h₁.eq_kzG1 hz, kzG1, component_one_kzG0 _ _ (KZAssociator.one_sub_mem_lens hz),
    sub_sub_cancel]
  rfl

/-- The coefficient of the word `i j` in a homogeneous element of degree two written in the
four words of length two. -/
theorem repr_two_words (c : Fin 2 → Fin 2 → ℂ) (i j : Fin 2) :
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
        (∑ k : Fin 2, ∑ l : Fin 2, c k l • (FreeAlgebra.ι ℂ k * FreeAlgebra.ι ℂ l))
        (FreeMonoid.of i * FreeMonoid.of j) = c i j := by
  have hb : ∀ k l : Fin 2, FreeAlgebra.ι ℂ k * FreeAlgebra.ι ℂ l =
      FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.of k * FreeMonoid.of l) := fun k l => by
    rw [FreeAlgebra.basisFreeMonoid_apply, map_mul, FreeMonoid.lift_eval_of,
      FreeMonoid.lift_eval_of]
  have hw : ∀ k l : Fin 2, FreeMonoid.of k * FreeMonoid.of l = FreeMonoid.of i * FreeMonoid.of j ↔
      k = i ∧ l = j := by
    intro k l
    rw [← FreeMonoid.toList.injective.eq_iff]
    simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  classical
  simp only [hb, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, hw, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- The coefficient of the word `A B` in the solution normalised at `1` exceeds the one in the
solution normalised at `0` by `ζ(2) = π ^ 2 / 6`, at every point of the domain: the two
normalisations are different, and their difference in degree two is a constant. -/
theorem IsSolutionAtOne.wordCoeff_sub_wordCoeff
    {G₀ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₁ : IsSolutionAtOne G₁) (h₀ : IsSolutionAtZero G₀) {z : ℂ} (hz : z ∈ lens) :
    wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 1) (G₁ z) -
        wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 1) (G₀ z) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  have hl : (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1).length = 2 := by
    rw [FreeMonoid.length_mul, FreeMonoid.length_of, FreeMonoid.length_of]
  have hz' := KZAssociator.one_sub_mem_lens hz
  have e0 : GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 2
      (kzG0 (letter (0 : Fin 2)) (letter 1) z) =
      ∑ k : Fin 2, ∑ l : Fin 2, (![![Complex.log z ^ 2 / 2, -li2 z],
        ![li2 z + Complex.log (1 - z) * Complex.log z, Complex.log (1 - z) ^ 2 / 2]] k l) •
          (FreeAlgebra.ι ℂ k * FreeAlgebra.ι ℂ l) := by
    rw [component_two_kzG0 _ _ hz]
    simp only [letter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  have e1 : GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 2
      (kzG1 (letter (0 : Fin 2)) (letter 1) z) =
      ∑ k : Fin 2, ∑ l : Fin 2, (![![Complex.log z ^ 2 / 2,
        li2 (1 - z) + Complex.log z * Complex.log (1 - z)],
        ![-li2 (1 - z), Complex.log (1 - z) ^ 2 / 2]] k l) •
          (FreeAlgebra.ι ℂ k * FreeAlgebra.ι ℂ l) := by
    rw [kzG1, component_two_kzG0 _ _ hz', sub_sub_cancel]
    simp only [letter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  rw [h₁.eq_kzG1 hz, h₀.eq_kzG0 hz, wordCoeff, wordCoeff, hl, e0, e1, repr_two_words,
    repr_two_words, ← li2_add_li2_one_sub hz]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- No solution of the reduced equation is normalised at both singular points: the two
normalised solutions are different. -/
theorem IsSolutionAtZero.not_isSolutionAtOne
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h : IsSolutionAtZero G) :
    ¬ IsSolutionAtOne G := fun h' => by
  have h2 := h'.wordCoeff_sub_wordCoeff h half_mem_lens
  rw [sub_self] at h2
  have h3 : ((Real.pi ^ 2 / 6 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (pow_pos Real.pi_pos 2) (by norm_num : (0 : ℝ) < 6)).ne'
  exact h3 h2.symm

/-- The normalisation at `0` fixes the constant right factor: if a solution normalised at `0`
times a constant series is again normalised at `0`, the series is `1`. -/
theorem IsSolutionAtZero.eq_one_of_mul_const
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h : IsSolutionAtZero G)
    {C : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hC : IsSolutionAtZero fun z => G z * C) : C = 1 := by
  have e : G 2⁻¹ * C = G 2⁻¹ := hC.unique h half_mem_lens
  have hu := (h.isUnit half_mem_lens).2
  exact hu.mul_left_cancel (by rw [e, mul_one])

end KZ
