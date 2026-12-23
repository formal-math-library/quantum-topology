import Canon.KhovanovRozansky.TensorPowerGrading
import Canon.Lemmas.KhovanovRozansky.TensorPowerSpan
import Canon.KhovanovRozansky.Resolution.Sanity
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic

/-!
# Tests for the grading of the tensor powers of `ℚ[X]/(Xⁿ)`

The part of degree `j` of the `k`-th tensor power is spanned by the basis tensors
`X^{a₁} ⊗ ⋯ ⊗ X^{a_k}`, all `a_i < n`, with `∑ (2 a_i + 1 - n) = j`; such a tensor lies in no
other part, and the tensor power is the direct sum of its parts.  For `k = 1` the parts are those
of the algebra as the source grades it: `1` in degree `1 - n`, `Xⁱ` in degree `2 i + 1 - n`, the
unit map and the trace map of degree `1 - n`, the multiplication of degree `n - 1`, the graded
dimension of the factorization of a circle.  For `n = 2` the part of degree `2 m - k` has
dimension `k` choose `m`.
-/

namespace KhovanovRozansky

open scoped TensorProduct Polynomial

namespace CohomologyRing

/-- Property. The tensor power has the basis of the tensors `X^{a₁} ⊗ ⋯ ⊗ X^{a_k}` with all
`a_i < n`, and the part of degree `j` is spanned by the basis tensors whose degrees
`2 a_i + 1 - n` add up to `j`: exponents from `n` on give nothing new. -/
theorem exists_basis_tensorPowerHomogeneousSubmodule_eq_span (n k : ℕ) :
    ∃ b : Module.Basis (Fin k → Fin n) ℚ (⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ n : ℚ[X]))),
      (∀ a, b a = PiTensorProduct.tprod ℚ fun i => X n ^ (a i : ℕ)) ∧
      ∀ j : ℤ, tensorPowerHomogeneousSubmodule n k j
        = Submodule.span ℚ (b '' {a | ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = j}) := by
  obtain ⟨b, hb⟩ := exists_basis_tensorPower_cohomologyRing n k
  refine ⟨b, hb, fun j => ?_⟩
  rw [tensorPowerHomogeneousSubmodule_eq_span]
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.2 ?_
    rintro t ⟨a, ha, rfl⟩
    by_cases h : ∀ i, a i < n
    · refine Submodule.subset_span ⟨fun i => ⟨a i, h i⟩, ha, ?_⟩
      rw [hb]
    · obtain ⟨i, hi⟩ := not_forall.1 h
      rw [not_lt] at hi
      have h0 : (PiTensorProduct.tprod ℚ fun i => X n ^ a i) = 0 :=
        (PiTensorProduct.tprod ℚ).map_coord_zero i (X_pow_eq_zero_of_le hi)
      rw [h0]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.2 ?_
    rintro t ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨fun i => (a i : ℕ), ha, hb a⟩

/-- Property. In the basis of the tensors `X^{a₁} ⊗ ⋯ ⊗ X^{a_k}` with all `a_i < n`, a tensor
lies in the part of degree `j` exactly when all the basis tensors that occur in it have degree
`j`. -/
theorem exists_basis_mem_tensorPowerHomogeneousSubmodule_iff (n k : ℕ) :
    ∃ b : Module.Basis (Fin k → Fin n) ℚ (⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ n : ℚ[X]))),
      (∀ a, b a = PiTensorProduct.tprod ℚ fun i => X n ^ (a i : ℕ)) ∧
      ∀ (j : ℤ) (t : ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ n : ℚ[X]))),
        t ∈ tensorPowerHomogeneousSubmodule n k j ↔
        ∀ a, b.repr t a ≠ 0 → ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = j := by
  obtain ⟨b, hb, hspan⟩ := exists_basis_tensorPowerHomogeneousSubmodule_eq_span n k
  refine ⟨b, hb, fun j t => ?_⟩
  rw [hspan, Module.Basis.mem_span_image]
  constructor
  · intro h a ha
    exact h (Finsupp.mem_support_iff.2 ha)
  · intro h a ha
    exact h a (Finsupp.mem_support_iff.1 ha)

/-- Value. The tensor `X^{a₁} ⊗ ⋯ ⊗ X^{a_k}` with all `a_i < n` lies in the part of degree `j`
exactly when `j = ∑ (2 a_i + 1 - n)`: it has this degree and no other. -/
theorem tprod_X_pow_mem_iff (n k : ℕ) (a : Fin k → Fin n) (j : ℤ) :
    (PiTensorProduct.tprod ℚ fun i => X n ^ (a i : ℕ)) ∈ tensorPowerHomogeneousSubmodule n k j ↔
      ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = j := by
  obtain ⟨b, hb, hmem⟩ := exists_basis_mem_tensorPowerHomogeneousSubmodule_iff n k
  rw [← hb a, hmem]
  constructor
  · intro h
    exact h a (by rw [Module.Basis.repr_self, Finsupp.single_eq_same]; exact one_ne_zero)
  · intro h c hc
    rw [Module.Basis.repr_self] at hc
    by_cases hca : c = a
    · rw [hca]
      exact h
    · rw [Finsupp.single_eq_of_ne hca] at hc
      exact absurd rfl hc

/-- Property. The tensor power is the direct sum of its parts: they are independent and span.
So a linear bijection onto the tensor power that carries the summand of every degree into the
part of that degree carries it onto that part. -/
theorem isInternal_tensorPowerHomogeneousSubmodule (n k : ℕ) :
    DirectSum.IsInternal (tensorPowerHomogeneousSubmodule n k) := by
  classical
  obtain ⟨b, -, hspan⟩ := exists_basis_tensorPowerHomogeneousSubmodule_eq_span n k
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun j => ?_) ?_
  · have h : ⨆ (j') (_ : j' ≠ j), tensorPowerHomogeneousSubmodule n k j' = Submodule.span ℚ
        (b '' {a | ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) ≠ j}) := by
      simp_rw [hspan]
      rw [← Submodule.span_iUnion₂, ← Set.image_iUnion₂]
      congr 2
      ext a
      simp
    rw [h, hspan]
    exact b.linearIndependent.disjoint_span_image (Set.disjoint_left.2 fun a ha ha' => ha' ha)
  · have h : ⨆ j, tensorPowerHomogeneousSubmodule n k j = Submodule.span ℚ (b '' Set.univ) := by
      simp_rw [hspan]
      rw [← Submodule.span_iUnion, ← Set.image_iUnion]
      congr 2
      ext a
      simp
    rw [h, Set.image_univ, b.span_eq]

/-- Value. The dimension of the part of degree `j` is the number of exponents
`(a₁, …, a_k)`, all `a_i < n`, with `∑ (2 a_i + 1 - n) = j`. -/
theorem finrank_tensorPowerHomogeneousSubmodule (n k : ℕ) (j : ℤ) :
    Module.finrank ℚ (tensorPowerHomogeneousSubmodule n k j)
      = Nat.card {a : Fin k → Fin n // ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = j} := by
  classical
  obtain ⟨b, -, hspan⟩ := exists_basis_tensorPowerHomogeneousSubmodule_eq_span n k
  rw [hspan]
  have hli : LinearIndependent ℚ
      (fun a : {a : Fin k → Fin n // ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = j} => b a) :=
    b.linearIndependent.comp _ Subtype.val_injective
  have hr : Set.range (fun a : {a : Fin k → Fin n // ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = j} =>
      b a) = b '' {a | ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = j} := by
    ext t
    simp
  rw [← hr, finrank_span_eq_card hli, Nat.card_eq_fintype_card]

/-- The subsets of `Fin k` as the exponents `(a₁, …, a_k)` with all `a_i < 2`. -/
def exponentEquivFinset (k : ℕ) : (Fin k → Fin 2) ≃ Finset (Fin k) where
  toFun a := Finset.univ.filter fun i => a i = 1
  invFun s := fun i => if i ∈ s then 1 else 0
  left_inv a := by
    funext i
    by_cases h : a i = 1
    · simp [h]
    · have h0 : a i = 0 := by omega
      simp [h0]
  right_inv s := by
    ext i
    simp

/-- Value. For `n = 2`, the case of the cohomology ring of the sphere, the part of degree
`2 m - k` of the `k`-th tensor power has dimension `k` choose `m`: its basis tensors have `X`
in `m` places and `1` in the others. -/
theorem finrank_tensorPowerHomogeneousSubmodule_two (k m : ℕ) :
    Module.finrank ℚ (tensorPowerHomogeneousSubmodule 2 k (2 * m - k)) = Nat.choose k m := by
  classical
  rw [finrank_tensorPowerHomogeneousSubmodule]
  have hx : ∀ x : Fin 2, ((x : ℕ) : ℤ) = if x = 1 then 1 else 0 := by
    intro x
    fin_cases x <;> simp
  have key : ∀ a : Fin k → Fin 2, ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - (2 : ℕ))
      = 2 * ((exponentEquivFinset k a).card : ℤ) - k := by
    intro a
    have h1 : ((exponentEquivFinset k a).card : ℤ) = ∑ i, ((a i : ℕ) : ℤ) := by
      simp only [exponentEquivFinset, Equiv.coe_fn_mk, Finset.card_filter, Nat.cast_sum, hx]
      push_cast
      rfl
    rw [h1, Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Nat.card_congr ((exponentEquivFinset k).subtypeEquiv (q := fun s => s.card = m) fun a => by
    rw [key]
    constructor
    · intro h
      omega
    · intro h
      rw [h]), Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

/-- Value. For `n = 2` and `k = 2` the parts of degrees `-2`, `0`, `2` have dimensions
`1`, `2`, `1`. -/
theorem finrank_tensorPowerHomogeneousSubmodule_two_two :
    Module.finrank ℚ (tensorPowerHomogeneousSubmodule 2 2 (-2)) = 1 ∧
      Module.finrank ℚ (tensorPowerHomogeneousSubmodule 2 2 0) = 2 ∧
      Module.finrank ℚ (tensorPowerHomogeneousSubmodule 2 2 2) = 1 :=
  ⟨finrank_tensorPowerHomogeneousSubmodule_two 2 0, finrank_tensorPowerHomogeneousSubmodule_two 2 1,
    finrank_tensorPowerHomogeneousSubmodule_two 2 2⟩

/-- Value. For `k = 1` the degrees are those of the source: the power `Xⁱ` with `i < n` lies in
the part of degree `j` exactly when `j = 2 i + 1 - n`. -/
theorem tprod_X_pow_mem_one_iff (n i : ℕ) (hi : i < n) (j : ℤ) :
    (PiTensorProduct.tprod ℚ fun _ : Fin 1 => X n ^ i) ∈ tensorPowerHomogeneousSubmodule n 1 j ↔
      j = 2 * (i : ℤ) + 1 - n := by
  have h := tprod_X_pow_mem_iff n 1 (fun _ => ⟨i, hi⟩) j
  rw [Fin.sum_univ_one] at h
  rw [h]
  exact eq_comm

/-- Value. For `k = 1` the unit `1` lies in the part of degree `1 - n`. -/
theorem tprod_one_mem_one (n : ℕ) :
    (PiTensorProduct.tprod ℚ fun _ : Fin 1 => (1 : AdjoinRoot (Polynomial.X ^ n : ℚ[X])))
      ∈ tensorPowerHomogeneousSubmodule n 1 (1 - n) := by
  rw [tensorPowerHomogeneousSubmodule_eq_span]
  exact Submodule.subset_span ⟨fun _ => 0, by simp, by simp⟩

/-- Value. For `n = 2` and `k = 1`, the cohomology ring of the sphere: `1` has degree `-1` and
`X` has degree `1`. -/
theorem tprod_one_mem_two_and_tprod_X_mem_two :
    (PiTensorProduct.tprod ℚ fun _ : Fin 1 => (1 : AdjoinRoot (Polynomial.X ^ 2 : ℚ[X])))
        ∈ tensorPowerHomogeneousSubmodule 2 1 (-1) ∧
      (PiTensorProduct.tprod ℚ fun _ : Fin 1 => X 2) ∈ tensorPowerHomogeneousSubmodule 2 1 1 := by
  refine ⟨tprod_one_mem_one 2, ?_⟩
  have h := (tprod_X_pow_mem_one_iff 2 1 (by norm_num) 1).2 (by norm_num)
  simpa using h

/-- Value. For `n = 3` and `k = 1`, the cohomology ring of the projective plane: `1`, `X`, `X²`
have the degrees `-2`, `0`, `2`. -/
theorem tprod_X_pow_mem_three :
    (PiTensorProduct.tprod ℚ fun _ : Fin 1 => (1 : AdjoinRoot (Polynomial.X ^ 3 : ℚ[X])))
        ∈ tensorPowerHomogeneousSubmodule 3 1 (-2) ∧
      (PiTensorProduct.tprod ℚ fun _ : Fin 1 => X 3) ∈ tensorPowerHomogeneousSubmodule 3 1 0 ∧
      (PiTensorProduct.tprod ℚ fun _ : Fin 1 => X 3 ^ 2)
        ∈ tensorPowerHomogeneousSubmodule 3 1 2 := by
  refine ⟨tprod_one_mem_one 3, ?_, ?_⟩
  · have h := (tprod_X_pow_mem_one_iff 3 1 (by norm_num) 0).2 (by norm_num)
    simpa using h
  · exact (tprod_X_pow_mem_one_iff 3 2 (by norm_num) 2).2 (by norm_num)

/-- Value. For `n = 3` and `k = 2` the part of degree `0` has dimension `3`: its basis tensors
are `1 ⊗ X²`, `X ⊗ X` and `X² ⊗ 1`. -/
theorem finrank_tensorPowerHomogeneousSubmodule_three_two_zero :
    Module.finrank ℚ (tensorPowerHomogeneousSubmodule 3 2 0) = 3 := by
  rw [finrank_tensorPowerHomogeneousSubmodule, Nat.card_eq_fintype_card]
  decide

/-- Value. For `n = 2` and `k = 1` nothing but zero has degree `0`. -/
theorem tensorPowerHomogeneousSubmodule_two_one_zero :
    tensorPowerHomogeneousSubmodule 2 1 0 = ⊥ := by
  obtain ⟨b, -, hspan⟩ := exists_basis_tensorPowerHomogeneousSubmodule_eq_span 2 1
  rw [hspan]
  have h : {a : Fin 1 → Fin 2 | ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - (2 : ℕ)) = 0} = ∅ := by
    ext a
    simp only [Fin.sum_univ_one, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [h, Set.image_empty, Submodule.span_empty]

/-- Value. For `k = 0` the tensor power is `ℚ`, all of it in degree `0`. -/
theorem tensorPowerHomogeneousSubmodule_zero_zero (n : ℕ) :
    tensorPowerHomogeneousSubmodule n 0 0 = ⊤ := by
  obtain ⟨b, -, hspan⟩ := exists_basis_tensorPowerHomogeneousSubmodule_eq_span n 0
  rw [hspan]
  have h : {a : Fin 0 → Fin n | ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = 0} = Set.univ := by
    ext a
    simp
  rw [h, Set.image_univ, b.span_eq]

/-- Value. For `k = 0` the parts of degree other than `0` vanish. -/
theorem tensorPowerHomogeneousSubmodule_zero_of_ne (n : ℕ) {j : ℤ} (hj : j ≠ 0) :
    tensorPowerHomogeneousSubmodule n 0 j = ⊥ := by
  obtain ⟨b, -, hspan⟩ := exists_basis_tensorPowerHomogeneousSubmodule_eq_span n 0
  rw [hspan]
  have h : {a : Fin 0 → Fin n | ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = j} = ∅ := by
    ext a
    simp [hj.symm]
  rw [h, Set.image_empty, Submodule.span_empty]

/-- Value. The unit `1 ⊗ ⋯ ⊗ 1` of the `k`-th tensor power has degree `k (1 - n)`. -/
theorem one_mem_tensorPowerHomogeneousSubmodule (n k : ℕ) :
    (1 : ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ n : ℚ[X])))
      ∈ tensorPowerHomogeneousSubmodule n k (k * (1 - n)) := by
  rw [tensorPowerHomogeneousSubmodule_eq_span]
  exact Submodule.subset_span ⟨fun _ => 0, by simp; ring, by simp [PiTensorProduct.one_def]; rfl⟩

/-- Non-example. For `n = 2` and `k = 2` the tensor `X ⊗ 1` is not in the part of degree `-2`,
and `1 ⊗ 1` is not in the part of degree `0`. -/
theorem tprod_X_one_notMem_and_tprod_one_one_notMem :
    (PiTensorProduct.tprod ℚ ![X 2, 1]) ∉ tensorPowerHomogeneousSubmodule 2 2 (-2) ∧
      (PiTensorProduct.tprod ℚ ![(1 : AdjoinRoot (Polynomial.X ^ 2 : ℚ[X])), 1])
        ∉ tensorPowerHomogeneousSubmodule 2 2 0 := by
  have h1 : (fun i => X 2 ^ ((![1, 0] : Fin 2 → Fin 2) i : ℕ)) = ![X 2, 1] := by
    funext i
    fin_cases i <;> simp
  have h2 : (fun i => X 2 ^ ((![0, 0] : Fin 2 → Fin 2) i : ℕ))
      = ![(1 : AdjoinRoot (Polynomial.X ^ 2 : ℚ[X])), 1] := by
    funext i
    fin_cases i <;> simp
  constructor
  · rw [← h1, tprod_X_pow_mem_iff]
    simp [Fin.sum_univ_two]
  · rw [← h2, tprod_X_pow_mem_iff]
    simp [Fin.sum_univ_two]

/-- Property. The multiplication of the tensor power has degree `k (n - 1)`: the product of
elements of degrees `j` and `j'` has degree `j + j' + k (n - 1)`.  For `k = 1` this is the
source's statement that the multiplication of the algebra has degree `n - 1`. -/
theorem mul_mem_tensorPowerHomogeneousSubmodule (n k : ℕ) {j j' : ℤ}
    {x y : ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ n : ℚ[X]))}
    (hx : x ∈ tensorPowerHomogeneousSubmodule n k j)
    (hy : y ∈ tensorPowerHomogeneousSubmodule n k j') :
    x * y ∈ tensorPowerHomogeneousSubmodule n k (j + j' + k * (n - 1)) := by
  rw [tensorPowerHomogeneousSubmodule_eq_span] at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [PiTensorProduct.tprod_mul_tprod]
      refine Submodule.subset_span ⟨fun i => a i + b i, ?_, ?_⟩
      · rw [← ha, ← hb]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_add]
        ring
      · congr 1
        funext i
        simp [pow_add]
    | zero => simp
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

/-- Property. For `k = 1` the parts are those of the algebra itself: an element `x` of
`ℚ[X]/(Xⁿ)`, seen in the first tensor power, has degree `j` exactly when it lies in the span of
the powers `Xⁱ` with `2 i + 1 - n = j`. -/
theorem tprod_mem_one_iff (n : ℕ) (j : ℤ) (x : AdjoinRoot (Polynomial.X ^ n : ℚ[X])) :
    (PiTensorProduct.tprod ℚ fun _ : Fin 1 => x) ∈ tensorPowerHomogeneousSubmodule n 1 j ↔
      x ∈ Submodule.span ℚ {y | ∃ i : ℕ, 2 * (i : ℤ) + 1 - n = j ∧ y = X n ^ i} := by
  have hS : (PiTensorProduct.subsingletonEquiv (R := ℚ)
      (s := fun _ : Fin 1 => AdjoinRoot (Polynomial.X ^ n : ℚ[X]))
      0).toLinearMap '' {t | ∃ a : Fin 1 → ℕ, ∑ i, (2 * (a i : ℤ) + 1 - n) = j ∧
        t = PiTensorProduct.tprod ℚ fun i => X n ^ a i}
      = {y | ∃ i : ℕ, 2 * (i : ℤ) + 1 - n = j ∧ y = X n ^ i} := by
    ext y
    constructor
    · rintro ⟨t, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a 0, by rwa [Fin.sum_univ_one] at ha, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨fun _ => i, by rwa [Fin.sum_univ_one], rfl⟩, by simp⟩
  have hmap : (tensorPowerHomogeneousSubmodule n 1 j).map
      (PiTensorProduct.subsingletonEquiv (R := ℚ)
        (s := fun _ : Fin 1 => AdjoinRoot (Polynomial.X ^ n : ℚ[X]))
        0).toLinearMap
      = Submodule.span ℚ {y | ∃ i : ℕ, 2 * (i : ℤ) + 1 - n = j ∧ y = X n ^ i} := by
    rw [tensorPowerHomogeneousSubmodule_eq_span, Submodule.map_span, hS]
  rw [← hmap]
  constructor
  · intro h
    exact ⟨_, h, by simp⟩
  · rintro ⟨t, ht, hx⟩
    have e : t = PiTensorProduct.tprod ℚ fun _ : Fin 1 => x := by
      apply (PiTensorProduct.subsingletonEquiv (R := ℚ)
        (s := fun _ : Fin 1 => AdjoinRoot (Polynomial.X ^ n : ℚ[X])) 0).injective
      rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
      exact hx
    rw [← e]
    exact ht

/-- Property. For `k = 1` the parts are those of the algebra, shifted down by `n - 1`: an element
`x` of `ℚ[X]/(Xⁿ)`, seen in the first tensor power, has degree `j` exactly when it lies in the
part `(CohomologyRing n).2.1.1 (j + (n - 1))` of the algebra. -/
theorem tprod_mem_one_iff_mem_cohomologyRing (n : ℕ) (j : ℤ)
    (x : AdjoinRoot (Polynomial.X ^ n : ℚ[X])) :
    (PiTensorProduct.tprod ℚ fun _ : Fin 1 => x) ∈ tensorPowerHomogeneousSubmodule n 1 j ↔
      x ∈ (CohomologyRing n).2.1.1 (j + (n - 1)) := by
  have hS : {y | ∃ i : ℕ, 2 * (i : ℤ) + 1 - n = j ∧ y = X n ^ i}
      = {a | ∃ i : ℕ, 2 * (i : ℤ) = j + (n - 1) ∧
          a = AdjoinRoot.root (Polynomial.X ^ n : ℚ[X]) ^ i} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by linarith, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by linarith, rfl⟩
  rw [tprod_mem_one_iff, hS]
  rfl

/-- Value. The graded dimension of `A = ℚ[X]/(Xⁿ)`: for `k = 1` the part of degree `j` has
dimension `1` if `j` is one of `1 - n, 3 - n, …, n - 1`, and `0` otherwise. -/
theorem finrank_tensorPowerHomogeneousSubmodule_one (n : ℕ) (j : ℤ) :
    Module.finrank ℚ (tensorPowerHomogeneousSubmodule n 1 j)
      = if ∃ i : Fin n, j = 2 * (i : ℤ) + 1 - n then 1 else 0 := by
  rw [finrank_tensorPowerHomogeneousSubmodule]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext (funext fun x => ?_)⟩, ⟨⟨fun _ => i, ?_⟩⟩⟩
    · have ha := a.2
      have hb := b.2
      rw [Fin.sum_univ_one] at ha hb
      rw [Fin.fin_one_eq_zero x]
      exact Fin.ext (by omega)
    · rw [Fin.sum_univ_one]
      exact hi.symm
  · have : IsEmpty {a : Fin 1 → Fin n // ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - n) = j} :=
      ⟨fun a => h ⟨a.1 0, by have ha := a.2; rw [Fin.sum_univ_one] at ha; exact ha.symm⟩⟩
    exact Nat.card_of_isEmpty

/-- Example. The circle: the source assigns to a circle without marks the graded space `A⟨1⟩`,
and the part of degree `j` of `A` has the dimension of the cohomology of degree `j`, in odd
parity, of the factorization of a circle. -/
theorem finrank_tensorPowerHomogeneousSubmodule_one_eq_finrank_cohomology (ι : Type) (n : ℕ)
    (j : ℤ) :
    Module.finrank ℚ (tensorPowerHomogeneousSubmodule n 1 j)
      = Module.finrank ℚ ((loopFactor ι n).cohomology 1 j) := by
  rw [finrank_tensorPowerHomogeneousSubmodule_one, finrank_cohomology_loopFactor]
  simp

/-- Value. The unit map `ι : ℚ → A` of the source has degree `1 - n`: it takes `ℚ`, which is in
degree `0`, into the part of degree `1 - n`. -/
theorem tprod_algebraMap_mem_one (n : ℕ) (q : ℚ) :
    (PiTensorProduct.tprod ℚ fun _ : Fin 1 => algebraMap ℚ (AdjoinRoot (Polynomial.X ^ n : ℚ[X])) q)
      ∈ tensorPowerHomogeneousSubmodule n 1 (1 - n) := by
  rw [tprod_mem_one_iff, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, by simp⟩)

/-- Value. The trace map `ε : A → ℚ` of the source has degree `1 - n`: a linear form that
vanishes on the powers `Xⁱ` with `i ≠ n - 1` vanishes on every part of degree other than
`n - 1`, the only degree that it can take to the degree `0` of `ℚ`. -/
theorem trace_eq_zero_of_tprod_mem_one (n : ℕ) (ε : AdjoinRoot (Polynomial.X ^ n : ℚ[X]) →ₗ[ℚ] ℚ)
    (hε : ∀ i, i ≠ n - 1 → ε (X n ^ i) = 0) {j : ℤ} (hj : j ≠ n - 1)
    {x : AdjoinRoot (Polynomial.X ^ n : ℚ[X])}
    (hx : (PiTensorProduct.tprod ℚ fun _ : Fin 1 => x) ∈ tensorPowerHomogeneousSubmodule n 1 j) :
    ε x = 0 := by
  have h := (tprod_mem_one_iff n j x).1 hx
  have hle : Submodule.span ℚ {y | ∃ i : ℕ, 2 * (i : ℤ) + 1 - n = j ∧ y = X n ^ i}
      ≤ LinearMap.ker ε := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · show ε (X n ^ i) = 0
      rw [X_pow_eq_zero_of_le (by omega), map_zero]
    · exact hε i (by omega)
  exact hle h

/-- Property. A tensor of homogeneous elements has the sum of their degrees: if `x i` has degree
`d i` in `ℚ[X]/(Xⁿ)` for every `i`, then `x₁ ⊗ ⋯ ⊗ x_k` has degree `∑ d i`. -/
theorem tprod_mem_of_forall_tprod_mem_one (n k : ℕ)
    (x : Fin k → AdjoinRoot (Polynomial.X ^ n : ℚ[X])) (d : Fin k → ℤ)
    (hx : ∀ i, (PiTensorProduct.tprod ℚ fun _ : Fin 1 => x i)
      ∈ tensorPowerHomogeneousSubmodule n 1 (d i)) :
    PiTensorProduct.tprod ℚ x ∈ tensorPowerHomogeneousSubmodule n k (∑ i, d i) := by
  have key : ∀ i, x i = 0 ∨ ∃ (c : ℚ) (m : ℕ), 2 * (m : ℤ) + 1 - n = d i ∧ x i = c • X n ^ m := by
    intro i
    have h := (tprod_mem_one_iff n (d i) (x i)).1 (hx i)
    by_cases hm : ∃ m : ℕ, 2 * (m : ℤ) + 1 - n = d i
    · obtain ⟨m, hm⟩ := hm
      have hle : Submodule.span ℚ {y | ∃ i' : ℕ, 2 * (i' : ℤ) + 1 - n = d i ∧ y = X n ^ i'}
          ≤ Submodule.span ℚ {X n ^ m} := by
        refine Submodule.span_mono ?_
        rintro y ⟨i', hi', rfl⟩
        have e : i' = m := by omega
        rw [e]
        exact Set.mem_singleton _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle h)
      exact Or.inr ⟨c, m, hm, hc.symm⟩
    · have hempty : {y | ∃ i' : ℕ, 2 * (i' : ℤ) + 1 - n = d i ∧ y = X n ^ i'} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i', hi', -⟩
        exact hm ⟨i', hi'⟩
      rw [hempty, Submodule.span_empty] at h
      exact Or.inl h
  by_cases h0 : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [(PiTensorProduct.tprod ℚ).map_coord_zero i hi]
    exact Submodule.zero_mem _
  · have key' : ∀ i, ∃ (c : ℚ) (m : ℕ), 2 * (m : ℤ) + 1 - n = d i ∧ x i = c • X n ^ m :=
      fun i => (key i).resolve_left fun h => h0 ⟨i, h⟩
    choose c m hm hxc using key'
    have e : x = fun i => c i • X n ^ m i := funext hxc
    rw [e, MultilinearMap.map_smul_univ, tensorPowerHomogeneousSubmodule_eq_span]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_, rfl⟩)
    exact Finset.sum_congr rfl fun i _ => hm i

end CohomologyRing

end KhovanovRozansky
