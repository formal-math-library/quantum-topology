/-
The graded parts of the lattice `L(λ) ⊗ L(μ)`.
-/
import Canon.Lemmas.Crystal.Loop.Graded
import Canon.Lemmas.Crystal.Loop.Invariant

/-!
# The graded parts of `L(λ) ⊗ L(μ)`

For a set `S` of pairs of weights, `tensorLatticeOn C n m S` is the part of the lattice
`L(λ) ⊗ L(μ)` of `V(λ) ⊗ V(μ)` with weights in `S`.

* `mem_tensorLatticeOn_of_mem`: a vector of `L(λ) ⊗ L(μ)` that is a sum of vectors with weights
  in `S` lies in `tensorLatticeOn C n m S`.
* `sub_mem_tensorLatticeOn_innerWeights`: a vector `z` of `L(λ) ⊗ L(μ)` of weight
  `λ + μ - ξ`, `ξ ≠ 0`, is the sum of `S z ⊗ v_μ`, of `v_λ ⊗ S' z` and of a vector with both
  weights nonzero.
* `LoopInv.productForm_mem`, `LoopInv.evalZero_productForm_mono`: the product form on
  `L(λ) ⊗ L(μ)` under the induction hypothesis of the grand loop.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise TensorProduct

variable {I : Type*} {C : CartanDatum I} {n m : I → ℕ}

/-!
## Vectors with weights in a set
-/

/-- The part of `L(λ) ⊗ L(μ)` with weights in `S` consists of sums of vectors with weights in
`S`. -/
theorem mem_iSup_tensorWeightSpace_of_mem {S : Set ((I →₀ ℕ) × (I →₀ ℕ))}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLatticeOn C n m S) : z ∈ ⨆ p ∈ S, tensorWeightSpace C n m p.1 p.2 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, hp, x, -, y, -, hx, hy, rfl⟩ := hz
    exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp
      (tmul_mem_tensorWeightSpace hx hy))
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul a b _ hb =>
    rw [Subalgebra.smul_def]
    exact Submodule.smul_mem _ _ hb

/-- The part of `L(λ) ⊗ L(μ)` of weight `(λ - ξ', μ - ξ'')` lies in the part with weights in
`S` when `(ξ', ξ'')` is in `S`. -/
theorem tensorLatticeAt_le_tensorLatticeOn {S : Set ((I →₀ ℕ) × (I →₀ ℕ))}
    {p : (I →₀ ℕ) × (I →₀ ℕ)} (hp : p ∈ S) :
    tensorLatticeAt C n m p.1 p.2 ≤ tensorLatticeOn C n m S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, hx', y, hy, hy', rfl⟩
  exact tmul_mem_tensorLatticeOn (ξ' := p.1) (ξ'' := p.2) hp hx hx' hy hy'

/-- Every vector of `V(λ) ⊗ V(μ)` is the sum of finitely many of its projections onto the
weight spaces. -/
theorem exists_finset_sum_tensorWeightProjector
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    ∃ s : Finset ((I →₀ ℕ) × (I →₀ ℕ)),
      z = ∑ p ∈ s, tensorWeightProjector C n m p.1 p.2 z := by
  classical
  have hz : z ∈ ⨆ ξ', ⨆ ξ'', tensorWeightSpace C n m ξ' ξ'' := by
    rw [iSup_tensorWeightSpace]
    trivial
  suffices h : ∃ s : Finset ((I →₀ ℕ) × (I →₀ ℕ)),
      (∀ p, p ∉ s → tensorWeightProjector C n m p.1 p.2 z = 0) ∧
        z = ∑ p ∈ s, tensorWeightProjector C n m p.1 p.2 z from ⟨h.choose, h.choose_spec.2⟩
  have hadd : ∀ a b : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m,
      (∃ s : Finset ((I →₀ ℕ) × (I →₀ ℕ)),
        (∀ p, p ∉ s → tensorWeightProjector C n m p.1 p.2 a = 0) ∧
          a = ∑ p ∈ s, tensorWeightProjector C n m p.1 p.2 a) →
      (∃ s : Finset ((I →₀ ℕ) × (I →₀ ℕ)),
        (∀ p, p ∉ s → tensorWeightProjector C n m p.1 p.2 b = 0) ∧
          b = ∑ p ∈ s, tensorWeightProjector C n m p.1 p.2 b) →
      ∃ s : Finset ((I →₀ ℕ) × (I →₀ ℕ)),
        (∀ p, p ∉ s → tensorWeightProjector C n m p.1 p.2 (a + b) = 0) ∧
          a + b = ∑ p ∈ s, tensorWeightProjector C n m p.1 p.2 (a + b) := by
    rintro a b ⟨s, hs0, hs⟩ ⟨t, ht0, ht⟩
    refine ⟨s ∪ t, fun p hp => ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hp
      rw [map_add, hs0 p hp.1, ht0 p hp.2, add_zero]
    · simp only [map_add]
      rw [Finset.sum_add_distrib,
        ← Finset.sum_subset Finset.subset_union_left (fun p _ hp => hs0 p hp),
        ← Finset.sum_subset Finset.subset_union_right (fun p _ hp => ht0 p hp), ← hs, ← ht]
  refine Submodule.iSup_induction _ (motive := fun z =>
    ∃ s : Finset ((I →₀ ℕ) × (I →₀ ℕ)),
      (∀ p, p ∉ s → tensorWeightProjector C n m p.1 p.2 z = 0) ∧
        z = ∑ p ∈ s, tensorWeightProjector C n m p.1 p.2 z) hz ?_ ?_ hadd
  · intro ξ' z hz
    refine Submodule.iSup_induction _ (motive := fun z =>
      ∃ s : Finset ((I →₀ ℕ) × (I →₀ ℕ)),
        (∀ p, p ∉ s → tensorWeightProjector C n m p.1 p.2 z = 0) ∧
          z = ∑ p ∈ s, tensorWeightProjector C n m p.1 p.2 z) hz ?_ ?_ hadd
    · intro ξ'' z hz
      refine ⟨{(ξ', ξ'')}, fun p hp => ?_, ?_⟩
      · refine tensorWeightProjector_of_mem_of_ne C n m ?_ hz
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        exact hp (Finset.mem_singleton.mpr (Prod.ext hcon.1.symm hcon.2.symm))
      · rw [Finset.sum_singleton, tensorWeightProjector_of_mem C n m hz]
    · exact ⟨∅, fun p _ => map_zero _, by rw [Finset.sum_empty]⟩
  · exact ⟨∅, fun p _ => map_zero _, by rw [Finset.sum_empty]⟩

/-- The projection onto the space of weight `(λ - ξ', μ - ξ'')` kills the sums of vectors with
weights in a set `S` that does not contain `(ξ', ξ'')`. -/
theorem tensorWeightProjector_of_mem_iSup {S : Set ((I →₀ ℕ) × (I →₀ ℕ))}
    {p : (I →₀ ℕ) × (I →₀ ℕ)} (hp : p ∉ S)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ ⨆ p ∈ S, tensorWeightSpace C n m p.1 p.2) :
    tensorWeightProjector C n m p.1 p.2 z = 0 := by
  have hle : ⨆ p ∈ S, tensorWeightSpace C n m p.1 p.2 ≤
      LinearMap.ker (tensorWeightProjector C n m p.1 p.2) := by
    refine iSup₂_le fun p' hp' w hw => ?_
    rw [LinearMap.mem_ker]
    refine tensorWeightProjector_of_mem_of_ne C n m ?_ hw
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hp (by rwa [← Prod.ext hcon.1 hcon.2])
  exact LinearMap.mem_ker.mp (hle hz)

/-- A vector of `L(λ) ⊗ L(μ)` that is a sum of vectors with weights in `S` lies in the part of
`L(λ) ⊗ L(μ)` with weights in `S`. -/
theorem mem_tensorLatticeOn_of_mem {S : Set ((I →₀ ℕ) × (I →₀ ℕ))}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m} (hz : z ∈ tensorLattice C n m)
    (hzS : z ∈ ⨆ p ∈ S, tensorWeightSpace C n m p.1 p.2) : z ∈ tensorLatticeOn C n m S := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_sum_tensorWeightProjector z
  rw [hs]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : p ∈ S
  · exact tensorLatticeAt_le_tensorLatticeOn hp
      (tensorWeightProjector_mem_tensorLatticeAt C n m p.1 p.2 hz)
  · rw [tensorWeightProjector_of_mem_iSup hp hzS]
    exact zero_mem _

/-- A vector of `q (L(λ) ⊗ L(μ))` that is a sum of vectors with weights in `S` lies in `q` times
the part of `L(λ) ⊗ L(μ)` with weights in `S`. -/
theorem mem_smul_tensorLatticeOn_of_mem {S : Set ((I →₀ ℕ) × (I →₀ ℕ))}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m)
    (hzS : z ∈ ⨆ p ∈ S, tensorWeightSpace C n m p.1 p.2) :
    z ∈ (RatFunc.X : RatFunc ℚ) • tensorLatticeOn C n m S := by
  obtain ⟨z', hz1, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have h1 : z' ∈ ⨆ p ∈ S, tensorWeightSpace C n m p.1 p.2 := by
    have h2 := Submodule.smul_mem _ (RatFunc.X : RatFunc ℚ)⁻¹ hzS
    rwa [smul_smul, inv_mul_cancel₀ RatFunc.X_ne_zero, one_smul] at h2
  exact Submodule.smul_mem_pointwise_smul _ _ _ (mem_tensorLatticeOn_of_mem hz1 h1)

/-!
## The two projections `S` and `S'`
-/

/-- A vector of weight `λ` of `V(λ)` is its coefficient times the highest weight vector. -/
theorem eq_counit_smul_vector_of_mem_weightSpace {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n 0) : x = counit C n x • vector C n := by
  rw [show weightSpace C n 0 = _ from weightSpace_zero C n] at hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, counit_vector, smul_eq_mul, mul_one]

/-- The map `S' : V(λ) ⊗ V(μ) → V(μ)` maps `L(λ) ⊗ L(μ)` into `L(μ)`. -/
theorem tensorProjRight_mem_crystalLattice
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLattice C n m) : tensorProjRight C n m z ∈ crystalLattice C m := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    rw [tensorProjRight_tmul]
    exact (crystalLattice C m).smul_mem ⟨counit C n x, counit_mem_regularAtZero C n hx⟩ hy
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add z z' _ _ hz hz' =>
    rw [map_add]
    exact add_mem hz hz'
  | smul a z _ hz =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hz

/-- The map `S' : V(λ) ⊗ V(μ) → V(μ)` maps `q (L(λ) ⊗ L(μ))` into `q L(μ)`. -/
theorem tensorProjRight_mem_smul_crystalLattice
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) :
    tensorProjRight C n m z ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m := by
  obtain ⟨z', hz', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  rw [map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (tensorProjRight_mem_crystalLattice hz')

/-- The map `S` sends the part of `L(λ) ⊗ L(μ)` of weight `λ + μ - ξ` into the part of `L(λ)`
of weight `λ - ξ`. -/
theorem tensorProj_mem_of_mem_tensorLatticeOn {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLatticeOn C n m (totalWeights ξ)) :
    tensorProj C n m z ∈ crystalLattice C n ∧ tensorProj C n m z ∈ weightSpace C n ξ := by
  refine ⟨tensorProj_mem_crystalLattice C n m (tensorLatticeOn_le _ hz), ?_⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, hp, x, -, y, -, hx, hy, rfl⟩ := hz
    rw [tensorProj_tmul]
    by_cases h2 : p.2 = 0
    · have hp' : p.1 + p.2 = ξ := hp
      rw [h2, add_zero] at hp'
      rw [← hp']
      exact Submodule.smul_mem _ _ hx
    · rw [counit_eq_zero_of_mem_weightSpace C m h2 hy, zero_smul]
      exact zero_mem _
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | smul a b _ hb =>
    rw [Subalgebra.smul_def, map_smul]
    exact Submodule.smul_mem _ _ hb

/-- The map `S'` sends the part of `L(λ) ⊗ L(μ)` of weight `λ + μ - ξ` into the part of `L(μ)`
of weight `μ - ξ`. -/
theorem tensorProjRight_mem_of_mem_tensorLatticeOn {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLatticeOn C n m (totalWeights ξ)) :
    tensorProjRight C n m z ∈ crystalLattice C m ∧
      tensorProjRight C n m z ∈ weightSpace C m ξ := by
  refine ⟨tensorProjRight_mem_crystalLattice (tensorLatticeOn_le _ hz), ?_⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, hp, x, -, y, -, hx, hy, rfl⟩ := hz
    rw [tensorProjRight_tmul]
    by_cases h1 : p.1 = 0
    · have hp' : p.1 + p.2 = ξ := hp
      rw [h1, zero_add] at hp'
      rw [← hp']
      exact Submodule.smul_mem _ _ hy
    · rw [counit_eq_zero_of_mem_weightSpace C n h1 hx, zero_smul]
      exact zero_mem _
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | smul a b _ hb =>
    rw [Subalgebra.smul_def, map_smul]
    exact Submodule.smul_mem _ _ hb

/-- The three parts of a vector `z` of `L(λ) ⊗ L(μ)` of weight `λ + μ - ξ`, `ξ ≠ 0`: it is the
sum of `S z ⊗ v_μ`, of `v_λ ⊗ S' z` and of a vector of the part of the lattice whose two weights
are both nonzero. -/
theorem sub_mem_tensorLatticeOn_innerWeights {ξ : I →₀ ℕ} (hξ : ξ ≠ 0)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLatticeOn C n m (totalWeights ξ)) :
    z - tensorProj C n m z ⊗ₜ[RatFunc ℚ] vector C m -
        vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m z ∈
      tensorLatticeOn C n m (innerWeights ξ) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, hp, x, hxL, y, hyL, hx, hy, rfl⟩ := hz
    have hp' : p.1 + p.2 = ξ := hp
    rw [tensorProj_tmul, tensorProjRight_tmul]
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := by
        intro h2
        rw [h1, h2, add_zero] at hp'
        exact hξ hp'.symm
      rw [h1] at hx
      rw [counit_eq_zero_of_mem_weightSpace C m h2 hy, zero_smul, TensorProduct.zero_tmul,
        sub_zero, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        ← eq_counit_smul_vector_of_mem_weightSpace hx, sub_self]
      exact zero_mem _
    · by_cases h2 : p.2 = 0
      · rw [h2] at hy
        rw [counit_eq_zero_of_mem_weightSpace C n h1 hx, zero_smul, TensorProduct.tmul_zero,
          sub_zero, TensorProduct.smul_tmul, ← eq_counit_smul_vector_of_mem_weightSpace hy,
          sub_self]
        exact zero_mem _
      · rw [counit_eq_zero_of_mem_weightSpace C n h1 hx,
          counit_eq_zero_of_mem_weightSpace C m h2 hy, zero_smul, zero_smul,
          TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, sub_zero]
        exact tmul_mem_tensorLatticeOn (ξ' := p.1) (ξ'' := p.2)
          (show (p.1, p.2) ∈ innerWeights ξ from ⟨hp', h1, h2⟩) hxL hx hyL hy
  | zero =>
    rw [map_zero, map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero,
      sub_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    have e : a + b - tensorProj C n m (a + b) ⊗ₜ[RatFunc ℚ] vector C m -
          vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m (a + b) =
        (a - tensorProj C n m a ⊗ₜ[RatFunc ℚ] vector C m -
          vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m a) +
        (b - tensorProj C n m b ⊗ₜ[RatFunc ℚ] vector C m -
          vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m b) := by
      rw [map_add, map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    rw [e]
    exact add_mem ha hb
  | smul c b _ hb =>
    have e : c • b - tensorProj C n m (c • b) ⊗ₜ[RatFunc ℚ] vector C m -
          vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m (c • b) =
        c • (b - tensorProj C n m b ⊗ₜ[RatFunc ℚ] vector C m -
          vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m b) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, map_smul, map_smul,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub, smul_sub]
    rw [e]
    exact Submodule.smul_mem _ c hb

/-!
## The product form under the induction hypothesis
-/

/-- Under the induction hypothesis at height `l`, the polarization of two weight vectors of
`L(λ)`, one of them of height at most `l`, lies in `A₀`. -/
theorem LoopInv.polarization_mem {l : ℕ} (h : LoopInv C l) {ξ ν : I →₀ ℕ} (hξ : ξ.degree ≤ l)
    {x x' : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) (hxν : x ∈ weightSpace C n ν)
    (hx' : x' ∈ crystalLattice C n) (hxξ : x' ∈ weightSpace C n ξ) :
    polarization C n x x' ∈ Crystal.regularAtZero := by
  by_cases hν : ν = ξ
  · subst hν
    exact h.form_mem n ν hξ x hx hxν x' hx' hxξ
  · rw [polarization_eq_zero_of_mem_weightSpace C n hxν hxξ hν]
    exact zero_mem _

/-- Under the induction hypothesis at height `l`, the product form has its values in `A₀` on
`L(λ) ⊗ L(μ)` against the part of `L(λ) ⊗ L(μ)` with weights of heights at most `l`. -/
theorem LoopInv.productForm_mem {l : ℕ} (h : LoopInv C l) {S : Set ((I →₀ ℕ) × (I →₀ ℕ))}
    (hS : ∀ p ∈ S, p.1.degree ≤ l ∧ p.2.degree ≤ l)
    {z z' : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLattice C n m) (hz' : z' ∈ tensorLatticeOn C n m S) :
    productForm C n m z z' ∈ Crystal.regularAtZero := by
  induction hz' using Submodule.span_induction with
  | mem z' hz' =>
    obtain ⟨p, hp, x', hx', y', hy', hx'p, hy'p, rfl⟩ := hz'
    rw [tensorLattice_eq_span_monomial] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, rfl⟩ := hz
      rw [productForm_tmul]
      exact mul_mem
        (h.polarization_mem (hS p hp).1 (monomial_mem_crystalLattice C n r.1)
          (monomial_mem_weightSpace C n r.1) hx' hx'p)
        (h.polarization_mem (hS p hp).2 (monomial_mem_crystalLattice C m r.2)
          (monomial_mem_weightSpace C m r.2) hy' hy'p)
    | zero =>
      rw [map_zero, LinearMap.zero_apply]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add, LinearMap.add_apply]
      exact add_mem ha hb
    | smul a b _ hb =>
      rw [Subalgebra.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_mem a.2 hb
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | smul a b _ hb =>
    rw [Subalgebra.smul_def, map_smul, smul_eq_mul]
    exact mul_mem a.2 hb

/-- Under the induction hypothesis at height `l`, the product form of a vector of
`q (L(λ) ⊗ L(μ))` with a vector of the part of `L(λ) ⊗ L(μ)` with weights of heights at most
`l` vanishes at `q = 0`. -/
theorem LoopInv.evalZero_productForm_of_mem_smul {l : ℕ} (h : LoopInv C l)
    {S : Set ((I →₀ ℕ) × (I →₀ ℕ))} (hS : ∀ p ∈ S, p.1.degree ≤ l ∧ p.2.degree ≤ l)
    {z z' : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m)
    (hz' : z' ∈ tensorLatticeOn C n m S) :
    Crystal.evalZero (productForm C n m z z') = 0 := by
  obtain ⟨t, ht, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Crystal.evalZero_X_mul (h.productForm_mem hS ht hz')

/-- Under the induction hypothesis at height `l`, the norm of a monomial of length at most `l`
that is not in `q L(λ)` is `1` at `q = 0`. -/
theorem LoopInv.evalZero_polarization_mono {l : ℕ} (h : LoopInv C l) {w : List I}
    (hw : w.length ≤ l) (h1 : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    polarization C n (mono C n w) (mono C n w) ∈ Crystal.regularAtZero ∧
      Crystal.evalZero (polarization C n (mono C n w) (mono C n w)) = 1 :=
  ⟨h.form_mem n _ (by rw [degree_weight]; exact hw) _ (mono_mem_crystalLattice C n w)
      (mono_mem_weightSpace C n w) _ (mono_mem_crystalLattice C n w) (mono_mem_weightSpace C n w),
    (h.form_mono n w w hw rfl h1 h1).1 (by rw [sub_self]; exact zero_mem _)⟩

/-- Under the induction hypothesis at height `l`, the product form of two tensors of monomials
at `q = 0`: it is `1` if the two tensors are congruent modulo `q (L(λ) ⊗ L(μ))` and `0`
otherwise.  The monomials are not in `q L`, the first two have length at most `l`, and the two
tensors have the same weight. -/
theorem LoopInv.evalZero_productForm_mono {l : ℕ} (h : LoopInv C l) {w₁ w₂ v₁ v₂ : List I}
    (hw₁ : w₁.length ≤ l) (hw₂ : w₂.length ≤ l)
    (hw : LusztigFree.weight w₁ + LusztigFree.weight w₂ =
      LusztigFree.weight v₁ + LusztigFree.weight v₂)
    (h1 : mono C n w₁ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (h2 : mono C m w₂ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C m)
    (h3 : mono C n v₁ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (h4 : mono C m v₂ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C m) :
    (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ - mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂ ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m →
      Crystal.evalZero (productForm C n m (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂)
        (mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂)) = 1) ∧
    (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ - mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂ ∉
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m →
      Crystal.evalZero (productForm C n m (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂)
        (mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂)) = 0) := by
  have hS : ∀ p ∈ ({(LusztigFree.weight w₁, LusztigFree.weight w₂)} :
      Set ((I →₀ ℕ) × (I →₀ ℕ))), p.1.degree ≤ l ∧ p.2.degree ≤ l := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    rw [hp, degree_weight, degree_weight]
    exact ⟨hw₁, hw₂⟩
  have hab : mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈ tensorLatticeOn C n m
      {(LusztigFree.weight w₁, LusztigFree.weight w₂)} :=
    tmul_mem_tensorLatticeOn (Set.mem_singleton _) (mono_mem_crystalLattice C n w₁)
      (mono_mem_weightSpace C n w₁) (mono_mem_crystalLattice C m w₂)
      (mono_mem_weightSpace C m w₂)
  obtain ⟨hM₁, eM₁⟩ := h.evalZero_polarization_mono hw₁ h1
  obtain ⟨hM₂, eM₂⟩ := h.evalZero_polarization_mono hw₂ h2
  by_cases hA : LusztigFree.weight w₁ = LusztigFree.weight v₁
  · have hB : LusztigFree.weight w₂ = LusztigFree.weight v₂ := by
      rw [hA] at hw
      exact add_left_cancel hw
    have hN₁ : polarization C n (mono C n w₁) (mono C n v₁) ∈ Crystal.regularAtZero :=
      h.form_mem n _ (by rw [degree_weight]; exact hw₁) _ (mono_mem_crystalLattice C n w₁)
        (mono_mem_weightSpace C n w₁) _ (mono_mem_crystalLattice C n v₁)
        (by rw [hA]; exact mono_mem_weightSpace C n v₁)
    have hN₂ : polarization C m (mono C m w₂) (mono C m v₂) ∈ Crystal.regularAtZero :=
      h.form_mem m _ (by rw [degree_weight]; exact hw₂) _ (mono_mem_crystalLattice C m w₂)
        (mono_mem_weightSpace C m w₂) _ (mono_mem_crystalLattice C m v₂)
        (by rw [hB]; exact mono_mem_weightSpace C m v₂)
    have c₁ := h.form_mono n w₁ v₁ hw₁ hA h1 h3
    have c₂ := h.form_mono m w₂ v₂ hw₂ hB h2 h4
    rw [productForm_tmul, Crystal.evalZero_mul hN₁ hN₂]
    constructor
    · intro ht
      have h5 := h.evalZero_productForm_of_mem_smul hS ht hab
      rw [map_sub, LinearMap.sub_apply, productForm_tmul, productForm_tmul,
        polarization_symm C n (mono C n v₁), polarization_symm C m (mono C m v₂),
        Crystal.evalZero_sub (mul_mem hM₁ hM₂) (mul_mem hN₁ hN₂), Crystal.evalZero_mul hM₁ hM₂,
        Crystal.evalZero_mul hN₁ hN₂, eM₁, eM₂, one_mul, sub_eq_zero] at h5
      exact h5.symm
    · intro ht
      by_contra hne
      have d₁ : mono C n w₁ - mono C n v₁ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
        by_contra hd
        exact hne (by rw [c₁.2 hd, zero_mul])
      have d₂ : mono C m w₂ - mono C m v₂ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m := by
        by_contra hd
        exact hne (by rw [c₂.2 hd, mul_zero])
      apply ht
      have e : mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ - mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂ =
          (mono C n w₁ - mono C n v₁) ⊗ₜ[RatFunc ℚ] mono C m w₂ +
            mono C n v₁ ⊗ₜ[RatFunc ℚ] (mono C m w₂ - mono C m v₂) := by
        rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      rw [e]
      exact add_mem (tmul_mem_smul_tensorLattice_left d₁ (mono_mem_crystalLattice C m w₂))
        (tmul_mem_smul_tensorLattice_right (mono_mem_crystalLattice C n v₁) d₂)
  · have h0 : productForm C n m (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂)
        (mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂) = 0 := by
      rw [productForm_tmul, polarization_eq_zero_of_mem_weightSpace C n
        (mono_mem_weightSpace C n w₁) (mono_mem_weightSpace C n v₁) hA, zero_mul]
    rw [h0, Crystal.evalZero_zero]
    refine ⟨fun ht => ?_, fun _ => rfl⟩
    exfalso
    obtain ⟨t, ht', hte⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht
    have h5 := congrArg (tensorWeightProjector C n m (LusztigFree.weight w₁)
      (LusztigFree.weight w₂)) hte
    rw [map_smul, map_sub, tensorWeightProjector_of_mem C n m
        (tmul_mem_tensorWeightSpace (mono_mem_weightSpace C n w₁) (mono_mem_weightSpace C m w₂)),
      tensorWeightProjector_of_mem_of_ne C n m (Or.inl (Ne.symm hA))
        (tmul_mem_tensorWeightSpace (mono_mem_weightSpace C n v₁) (mono_mem_weightSpace C m v₂)),
      sub_zero] at h5
    have h6 : mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
      rw [← h5]
      exact Submodule.smul_mem_pointwise_smul _ _ _ (tensorLatticeAt_le_tensorLattice C n m _ _
        (tensorWeightProjector_mem_tensorLatticeAt C n m _ _ ht'))
    have h7 := h.evalZero_productForm_of_mem_smul hS h6 hab
    rw [productForm_tmul, Crystal.evalZero_mul hM₁ hM₂, eM₁, eM₂, one_mul] at h7
    exact one_ne_zero h7

end IntegrableModule.RootForm

end QuantumGroup
