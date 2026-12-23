/-
Tests of the weight of a sequence of labels of a modular Hopf algebra.
-/
import Canon.Hopf.LabelWeight
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.CyclicCharacterPairing
import Canon.Lemmas.Hopf.RepBraiding
import Canon.Lemmas.Hopf.UnitRMatrix
import Canon.Lemmas.Hopf.LatticeAlgebra.SignRMatrix
import Canon.Hopf.NondegenerateLabels
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Tests of the weight of a sequence of labels

* The weight is the printed product: it is `1` on the empty sequence, the quantum dimension
  divided by `X` on a single label, multiplicative under concatenation and independent of the
  order of the terms.
* The role of `X`: for `X = 0` a nonempty sequence has the weight `0`, the other square root
  `-X` changes the weight by the sign `(-1) ^ n`, and when `X` is a nonzero square root of the
  sum of the squares of the quantum dimensions, the squares of the weights of the labels add up
  to `1`.
* The role of the labels: isomorphic labels have the same weights, and the trivial
  representation has the weight `1 / X`.
* The role of the ribbon element: for `v = u` the weight of a label is its dimension divided by
  `X`, and in the group algebra of `ℤ/2` with `R = 1 ⊗ 1` and `v = g` the sign character, of
  dimension `1`, has the weight `-1 / X`.
* Values: the two characters of `ℤ/2` for the triangular R-matrix, over any field and over the
  complex numbers with `X = √2`; the three characters of `ℤ/3` for the R-matrix of a primitive
  cube root of unity, a modular example, in which every label has the weight `1 / X` with
  `X ^ 2 = 3`.
-/

namespace Hopf

namespace LabelWeightSanity

open TensorProduct HopfAlgebra

section General

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (R : A ⊗[k] A) (v : A)
  {ι : Type*} {V : ι → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
  [∀ a, FiniteDimensional k (V a)] (ρ : ∀ a, A →ₐ[k] Module.End k (V a)) (X : k)

/-! ### The printed product -/

/-- The empty sequence has the weight `1`. -/
theorem labelWeight_nil : labelWeight k R v ρ X [] = 1 := by
  simp [labelWeight]

/-- The weight of a single label is its quantum dimension divided by `X`: the trace of the
action of `u v⁻¹` on the label, divided by `X`. -/
theorem labelWeight_singleton (a : ι) :
    labelWeight k R v ρ X [a] =
      LinearMap.trace k (V a) (ρ a (drinfeldElement k R * Ring.inverse v)) / X := by
  simp [labelWeight, quantumTraceB, balancingElement]

/-- The weight of a single label is its quantum dimension at the balancing element, divided by
`X`. -/
theorem labelWeight_singleton_eq_quantumDim (a : ι) :
    labelWeight k R v ρ X [a] = quantumDim (ρ a) (balancingElement k R v) / X := by
  simp [labelWeight, quantumDim]

/-- The weight of a sequence is the weight of its first term times the weight of the rest. -/
theorem labelWeight_cons (a : ι) (l : List ι) :
    labelWeight k R v ρ X (a :: l) = labelWeight k R v ρ X [a] * labelWeight k R v ρ X l := by
  simp [labelWeight]

/-- The weight is multiplicative under concatenation of sequences. -/
theorem labelWeight_append (l l' : List ι) :
    labelWeight k R v ρ X (l ++ l') = labelWeight k R v ρ X l * labelWeight k R v ρ X l' := by
  simp [labelWeight]

/-- The weight does not depend on the order of the terms of the sequence. -/
theorem labelWeight_perm {l l' : List ι} (h : l.Perm l') :
    labelWeight k R v ρ X l = labelWeight k R v ρ X l' :=
  (h.map _).prod_eq

/-- The weight of a sequence of `n` labels is the product of their quantum dimensions divided by
`X ^ n`. -/
theorem labelWeight_eq_prod_div_pow (l : List ι) :
    labelWeight k R v ρ X l =
      (l.map fun a => quantumDim (ρ a) (balancingElement k R v)).prod / X ^ l.length := by
  induction l with
  | nil => simp [labelWeight]
  | cons a l ih =>
    rw [labelWeight_cons, ih, labelWeight_singleton_eq_quantumDim, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]
    field_simp

/-! ### The role of `X` -/

/-- The stated default: for `X = 0` a nonempty sequence has the weight `0`. -/
theorem labelWeight_zero_right {l : List ι} (hl : l ≠ []) : labelWeight k R v ρ 0 l = 0 := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [labelWeight_cons, labelWeight_singleton_eq_quantumDim, div_zero, zero_mul]

/-- The other square root `-X` changes the weight of a sequence of `n` labels by the sign
`(-1) ^ n`. -/
theorem labelWeight_neg_right (l : List ι) :
    labelWeight k R v ρ (-X) l = (-1) ^ l.length * labelWeight k R v ρ X l := by
  rw [labelWeight_eq_prod_div_pow, labelWeight_eq_prod_div_pow, neg_pow]
  rcases Nat.even_or_odd l.length with h | h
  · rw [h.neg_one_pow, one_mul, one_mul]
  · rw [h.neg_one_pow, neg_one_mul, neg_one_mul, div_neg]

/-- **The normalisation of the source.** When `X` is a nonzero square root of the sum of the
squares of the quantum dimensions of a finite family of labels, the squares of the weights of
the labels add up to `1`. -/
theorem sum_labelWeight_singleton_sq [Fintype ι] (hX : X ≠ 0)
    (h : X ^ 2 = ∑ a, quantumDim (ρ a) (balancingElement k R v) ^ 2) :
    ∑ a, labelWeight k R v ρ X [a] ^ 2 = 1 := by
  simp only [labelWeight_singleton_eq_quantumDim, div_eq_mul_inv, mul_pow]
  rw [← Finset.sum_mul, ← h, ← mul_pow, mul_inv_cancel₀ hX, one_pow]

/-- With the normalisation of the source the squares of the weights of the pairs of labels add
up to `1` as well. -/
theorem sum_labelWeight_pair_sq [Fintype ι] (hX : X ≠ 0)
    (h : X ^ 2 = ∑ a, quantumDim (ρ a) (balancingElement k R v) ^ 2) :
    ∑ a, ∑ b, labelWeight k R v ρ X [a, b] ^ 2 = 1 := by
  have h1 := sum_labelWeight_singleton_sq R v ρ X hX h
  simp only [labelWeight_cons R v ρ X _ [_], mul_pow, ← Finset.mul_sum, h1, mul_one]

/-! ### Dependence on the labels -/

/-- Isomorphic labels have the same weights: the weight of a sequence does not change when
every label is replaced by an isomorphic representation. -/
theorem labelWeight_congr {W : ι → Type*} [∀ a, AddCommGroup (W a)] [∀ a, Module k (W a)]
    [∀ a, FiniteDimensional k (W a)] (σ : ∀ a, A →ₐ[k] Module.End k (W a))
    (e : ∀ a, V a ≃ₗ[k] W a)
    (he : ∀ a x, (e a).toLinearMap ∘ₗ ρ a x = σ a x ∘ₗ (e a).toLinearMap) (l : List ι) :
    labelWeight k R v σ X l = labelWeight k R v ρ X l := by
  rw [labelWeight_eq_prod_div_pow, labelWeight_eq_prod_div_pow]
  simp only [quantumDim_congr (ρ _) (σ _) (e _) (he _)]

/-- A sequence of labels of a family reindexed along a map has the weight of its image. -/
theorem labelWeight_comp {κ : Type*} (f : κ → ι) (l : List κ) :
    labelWeight k R v (fun b => ρ (f b)) X l = labelWeight k R v ρ X (l.map f) := by
  simp [labelWeight, Function.comp_def]

/-- The trivial representation, which is a label of every modular Hopf algebra, has the weight
`1 / X` in a ribbon Hopf algebra. -/
theorem labelWeight_trivialRep (hv : IsRibbonElement k R v) :
    labelWeight k R v (fun _ : Unit => trivialRep k A) X [()] = 1 / X := by
  rw [labelWeight_singleton_eq_quantumDim, quantumDim_trivialRep,
    hv.isPivotalElem_balancingElement.counit_eq_one]

/-- When the ribbon element is the Drinfeld element, the balancing element is `1` and the
weight of a label is its dimension divided by `X`. -/
theorem labelWeight_drinfeldElement (hR : IsUniversalRMatrix k R) (a : ι) :
    labelWeight k R (drinfeldElement k R) ρ X [a] = (Module.finrank k (V a) : k) / X := by
  rw [labelWeight_singleton_eq_quantumDim, hR.balancingElement_drinfeldElement, quantumDim_one]

end General

/-! ### The group of order two: the quantum dimension is not the dimension -/

section CyclicTwo

variable (K : Type*) [Field K]

/-- The group algebra of `ℤ/2` with the two-tensor `1 ⊗ 1` and its generator `g` as the element
`v` is a ribbon Hopf algebra. -/
theorem isRibbonElement_one_gen :
    IsRibbonElement K (1 : MonoidAlgebra K (Multiplicative (ZMod 2)) ⊗[K] _) (CyclicTwo.gen K) := by
  have hR : IsUniversalRMatrix K (1 : MonoidAlgebra K (Multiplicative (ZMod 2)) ⊗[K] _) :=
    isUniversalRMatrix_one
  refine hR.isRibbonElement_of_antipode_eq
    (IsUnit.of_mul_eq_one _ (CyclicTwo.gen_mul_gen K)) (fun x => mul_comm _ _) ?_
    (CyclicTwo.antipode_gen K)
  rw [comm_one, one_mul, mul_one, (CyclicTwo.isGroupLikeElem_gen K).comul_eq_tmul_self]

/-- Value. With the two-tensor `1 ⊗ 1` and the ribbon element `g`, the generator of `ℤ/2`, the
balancing element is `g`, and a character `χ`, a label of dimension `1`, has the weight
`χ(g) / X`. -/
theorem labelWeight_one_gen (χ : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₐ[K] K) (X : K) :
    labelWeight K (1 : MonoidAlgebra K (Multiplicative (ZMod 2)) ⊗[K] _) (CyclicTwo.gen K)
      (fun _ : Unit => scalarRep 1 χ) X [()] = χ (CyclicTwo.gen K) / X := by
  rw [labelWeight_singleton_eq_quantumDim,
    balancingElement_one_tmul_one (CyclicTwo.gen_mul_gen K), quantumDim_eq_trace,
    trace_scalarRep, Nat.cast_one, mul_one]

/-- **The quantum dimension is not the dimension.** In the ribbon Hopf algebra of the group of
order two with the two-tensor `1 ⊗ 1` and the ribbon element `g`, the sign character, a label of
dimension `1`, has the weight `-1 / X`. -/
theorem labelWeight_one_gen_sign (X : K) :
    labelWeight K (1 : MonoidAlgebra K (Multiplicative (ZMod 2)) ⊗[K] _) (CyclicTwo.gen K)
      (fun _ : Unit => scalarRep 1 (CyclicTwo.signCharacter K)) X [()] = -1 / X := by
  rw [labelWeight_one_gen, CyclicTwo.signCharacter_gen]

/-- **The quantum dimension is not the dimension.** In that ribbon Hopf algebra the weight of the
sign character is not its dimension `1` divided by `X`, when `X` and `2` are not zero. -/
theorem labelWeight_one_gen_sign_ne [NeZero (2 : K)] {X : K} (hX : X ≠ 0) :
    labelWeight K (1 : MonoidAlgebra K (Multiplicative (ZMod 2)) ⊗[K] _) (CyclicTwo.gen K)
      (fun _ : Unit => scalarRep 1 (CyclicTwo.signCharacter K)) X [()] ≠
        (Module.finrank K (Fin 1 → K) : K) / X := by
  rw [labelWeight_one_gen_sign, Module.finrank_fin_fun, Nat.cast_one, Ne, div_left_inj' hX,
    neg_eq_iff_add_eq_zero, one_add_one_eq_two]
  exact NeZero.ne 2

variable [Invertible (2 : K)]

/-- Value. The group algebra of `ℤ/2` with the triangular R-matrix
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` of its generator `g` and the ribbon element `1`: the trivial
character has the quantum dimension `1`, the sign character the quantum dimension `-1`, and a
sequence of `n` of these two labels in which the sign character occurs `m` times has the weight
`(-1) ^ m / X ^ n`. -/
theorem labelWeight_cyclicTwo (X : K) (l : List (Fin 2)) :
    labelWeight K (Bicharacter.rMatrix K (CyclicTwo.gen K) (CyclicTwo.gen K)) 1
        (fun a : Fin 2 => scalarRep 1 (CyclicTwo.character K a)) X l =
      (l.map fun a : Fin 2 => (-1 : K) ^ (a : ℕ)).prod / X ^ l.length := by
  rw [labelWeight_eq_prod_div_pow]
  congr 3
  funext a
  rw [balancingElement_one, Bicharacter.drinfeldElement_rMatrix_self
    (CyclicTwo.isGroupLikeElem_gen K) (CyclicTwo.gen_mul_gen K), quantumDim_eq_trace,
    trace_scalarRep, Nat.cast_one, mul_one]
  fin_cases a
  · simp [CyclicTwo.character, (CyclicTwo.isGroupLikeElem_gen K).counit_eq_one]
  · simp [CyclicTwo.character, CyclicTwo.signCharacter_gen]

end CyclicTwo

/-! ### Complex values -/

section Complex

/-- Values over the complex numbers. For the ribbon Hopf algebra of the group of order two with
its triangular R-matrix and the ribbon element `1`, the two characters and `X = √2`, whose
square is the sum `1 + 1` of the squares of the quantum dimensions `1` and `-1`: the sign
character has the weight `-1 / √2`, the sequence of two sign characters the weight `1 / 2`, and
the sequence of the trivial and the sign character the weight `-1 / 2`. -/
theorem labelWeight_cyclicTwo_sqrt_two :
    IsRibbonElement ℂ (Bicharacter.rMatrix ℂ (CyclicTwo.gen ℂ) (CyclicTwo.gen ℂ)) 1 ∧
      labelWeight ℂ (Bicharacter.rMatrix ℂ (CyclicTwo.gen ℂ) (CyclicTwo.gen ℂ)) 1
        (fun a : Fin 2 => scalarRep 1 (CyclicTwo.character ℂ a)) ((Real.sqrt 2 : ℝ) : ℂ) [1] =
          -1 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
      labelWeight ℂ (Bicharacter.rMatrix ℂ (CyclicTwo.gen ℂ) (CyclicTwo.gen ℂ)) 1
        (fun a : Fin 2 => scalarRep 1 (CyclicTwo.character ℂ a)) ((Real.sqrt 2 : ℝ) : ℂ) [1, 1] =
          1 / 2 ∧
      labelWeight ℂ (Bicharacter.rMatrix ℂ (CyclicTwo.gen ℂ) (CyclicTwo.gen ℂ)) 1
        (fun a : Fin 2 => scalarRep 1 (CyclicTwo.character ℂ a)) ((Real.sqrt 2 : ℝ) : ℂ) [0, 1] =
          -1 / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨isRibbonElement_one_iff.2 (Bicharacter.isTriangular_rMatrix_self
    (CyclicTwo.isGroupLikeElem_gen ℂ) (CyclicTwo.gen_mul_gen ℂ)), ?_, ?_, ?_⟩ <;>
  · rw [labelWeight_cyclicTwo]
    norm_num [h2]

end Complex

/-! ### A modular example: the group of order three -/

section CyclicThree

variable (K : Type*) [Field K] [Invertible (3 : K)] {ζ : K}

/-- Value. The group algebra of `ℤ/3` with the R-matrix `R = ⅓ ∑ ζ^(-i j) g^i ⊗ g^j`, for a
root `ζ` of `X² + X + 1`, and its Drinfeld element as ribbon element: each of the three
characters `g ↦ ζ^a` has the quantum dimension `1`, and a sequence of `n` of them the weight
`1 / X ^ n`. -/
theorem labelWeight_cyclicThree (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1) (X : K)
    (l : List (Fin 3)) :
    labelWeight K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))
        (fun a : Fin 3 => scalarRep 1 (CyclicThree.powerCharacter K hζ3 a)) X l =
      1 / X ^ l.length := by
  rw [labelWeight_eq_prod_div_pow]
  congr 1
  simp only [(CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen K)
    (CyclicThree.gen_pow_three K)).balancingElement_drinfeldElement, quantumDim_one,
    Module.finrank_fin_fun, Nat.cast_one, List.map_const', List.prod_replicate, one_pow]

/-- **Example of the source's kind.** The group algebra of `ℤ/3` with the R-matrix
`⅓ ∑ ζ^(-i j) g^i ⊗ g^j` and its Drinfeld element is a ribbon Hopf algebra, its three characters
`g ↦ ζ^a`, among them the trivial one, are a nondegenerate family of labels, and the sum of the
squares of their quantum dimensions is `3`. For `X` with `X ^ 2 = 3` every label has the weight
`1 / X`, the squares of the weights of the labels add up to `1`, and a sequence of two labels
has the weight `1 / 3`. -/
theorem labelWeight_cyclicThree_modular (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1) {X : K}
    (hX : X ^ 2 = 3) :
    IsRibbonElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))) ∧
      IsNondegenerateLabelFamily K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))
        (fun a : Fin 3 => scalarRep 1 (CyclicThree.powerCharacter K hζ3 a)) ∧
      (∑ a : Fin 3, quantumDim (scalarRep 1 (CyclicThree.powerCharacter K hζ3 a))
        (balancingElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
          (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))) ^ 2 = X ^ 2) ∧
      (∀ a : Fin 3, labelWeight K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))
        (fun a : Fin 3 => scalarRep 1 (CyclicThree.powerCharacter K hζ3 a)) X [a] = 1 / X) ∧
      (∑ a : Fin 3, labelWeight K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))
        (fun a : Fin 3 => scalarRep 1 (CyclicThree.powerCharacter K hζ3 a)) X [a] ^ 2 = 1) ∧
      ∀ a b : Fin 3, labelWeight K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))
        (fun a : Fin 3 => scalarRep 1 (CyclicThree.powerCharacter K hζ3 a)) X [a, b] = 1 / 3 := by
  have hR := CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen K)
    (CyclicThree.gen_pow_three K)
  have h3 : (3 : K) ≠ 0 := (isUnit_of_invertible (3 : K)).ne_zero
  have hX0 : X ≠ 0 := fun h => h3 (by rw [← hX, h, zero_pow two_ne_zero])
  have hdim : (∑ a : Fin 3, quantumDim (scalarRep 1 (CyclicThree.powerCharacter K hζ3 a))
      (balancingElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))) ^ 2 = X ^ 2) := by
    simp only [hR.balancingElement_drinfeldElement, quantumDim_one, Module.finrank_fin_fun,
      Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hX]
    norm_num
  refine ⟨CyclicThree.isRibbonElement_drinfeldElement K hζ, ?_, hdim, fun a => ?_,
    sum_labelWeight_singleton_sq _ _ _ X hX0 hdim.symm, fun a b => ?_⟩
  · have hS : ∀ a b : Fin 3, hopfLinkScalar K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))
        (scalarRep 1 (CyclicThree.powerCharacter K hζ3 a))
        (scalarRep 1 (CyclicThree.powerCharacter K hζ3 b)) = ζ ^ (2 * ((a : ℕ) * (b : ℕ))) := by
      intro a b
      rw [hopfLinkScalar, hR.balancingElement_drinfeldElement]
      exact CyclicThree.mul'_map_quantumCharacter_monodromy K hζ hζ3 a.is_lt b.is_lt
    rw [IsNondegenerateLabelFamily]
    simp only [hS]
    exact CyclicThree.isUnit_of_pow_two_mul hζ
  · rw [labelWeight_cyclicThree K hζ hζ3, List.length_singleton, pow_one]
  · rw [labelWeight_cyclicThree K hζ hζ3, List.length_cons, List.length_singleton, hX]

end CyclicThree

end LabelWeightSanity

end Hopf
