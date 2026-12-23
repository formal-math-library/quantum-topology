import Canon.Lemmas.Crystal.Loop.StepCommon

/-!
# The grand loop: statement B one level up

This file proves step 3 of the inductive step of Kashiwara's grand loop: given the induction
hypothesis at height `l` and statement **A** at height `l + 1` (the operators `ẽ_i` preserve
the lattices `L(λ)` up to height `l + 1`), statement **B** holds at height `l + 1`: for every
word `w` of length at most `l + 1`, the vector `ẽ_i m_w` of `V(λ)` is congruent modulo `q L(λ)`
to zero or to a monomial.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.LoopInv.evalZero_productForm_congr`: modulo `q`, the product
  form on `L(λ) ⊗ L(μ)` depends only on classes modulo `q`.
* `QuantumGroup.IntegrableModule.RootForm.LoopInv.raiseMonomial_of_split`: statement **B** for a word
  of length `l + 1` in a module `V(λ + μ)` in which the last letter `j₀` of the word has
  `λ_(j₀) = 0` and `λ` is positive at some letter of the word.
* `QuantumGroup.IntegrableModule.RootForm.LoopInv.raiseMonomial_succ`: statement **B** at height
  `l + 1` in every module.

## Outline of the proof

For a word `w = w' ++ [j₀]` of length `l + 1` whose weight is not a multiple of `α_(j₀)`, pick
a letter `j ≠ j₀` of `w` and split `λ + α_j^∨ = λ' + μ'` with `μ' = (λ + α_j^∨)_(j₀) ω_(j₀)`.
In `V(λ' + μ')` the image `Φ m_w` is congruent to zero or to a tensor `m_(w₁) ⊗ m_(w₂)` of
two monomials of lengths at most `l` (`LoopInv.tensorMap_mono_split`), so that the tensor
product rule and the induction hypothesis compute `ẽ_i` of it as zero or a tensor of monomials
`m_(v₁) ⊗ m_(v₂)`; this is congruent to `Φ m_u` for a word `u`, or is orthogonal modulo `q` to
the images of all monomials, and then `ẽ_i m_w` lies in `q L` by the self-duality of the
lattice. The result descends from `V(λ + α_j^∨)` to `V(λ)` through the projection `p`, which
commutes with `ẽ_i` modulo `q` on the monomials in question
(`LoopInv.weightProj_kashiwaraE_mono`). Multiples of `α_(j₀)` are covered by the pure powers.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise TensorProduct

variable {I : Type*} {C : CartanDatum I}

section Step

open Crystal (evalZero)

variable {l : ℕ} {n m : I → ℕ}

/-- A tensor of two monomials lies in the part of `L(λ) ⊗ L(μ)` of its weight. -/
theorem mono_tmul_mono_mem_tensorLatticeOn {w₁ w₂ : List I} {ξ : I →₀ ℕ}
    (h : LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ) :
    mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈ tensorLatticeOn C n m (totalWeights ξ) :=
  tmul_mem_tensorLatticeOn (show (LusztigFree.weight w₁, LusztigFree.weight w₂) ∈ totalWeights ξ
    from h) (mono_mem_crystalLattice C n w₁) (mono_mem_weightSpace C n w₁)
    (mono_mem_crystalLattice C m w₂) (mono_mem_weightSpace C m w₂)

/-- A tensor of two monomials whose first factor lies in `q L(λ)` lies in `q` times the part of
`L(λ) ⊗ L(μ)` of its weight. -/
theorem mono_tmul_mono_mem_smul_of_left {w₁ w₂ : List I} {ξ : I →₀ ℕ}
    (h : LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ)
    (h1 : mono C n w₁ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈
      (RatFunc.X : RatFunc ℚ) • tensorLatticeOn C n m (totalWeights ξ) := by
  rw [Crystal.mem_X_smul_iff] at h1 ⊢
  rw [TensorProduct.smul_tmul']
  exact tmul_mem_tensorLatticeOn (show (LusztigFree.weight w₁, LusztigFree.weight w₂) ∈
    totalWeights ξ from h) h1 (Submodule.smul_mem _ _ (mono_mem_weightSpace C n w₁))
    (mono_mem_crystalLattice C m w₂) (mono_mem_weightSpace C m w₂)

/-- A tensor of two monomials whose second factor lies in `q L(μ)` lies in `q` times the part of
`L(λ) ⊗ L(μ)` of its weight. -/
theorem mono_tmul_mono_mem_smul_of_right {w₁ w₂ : List I} {ξ : I →₀ ℕ}
    (h : LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ)
    (h2 : mono C m w₂ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m) :
    mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈
      (RatFunc.X : RatFunc ℚ) • tensorLatticeOn C n m (totalWeights ξ) := by
  rw [Crystal.mem_X_smul_iff] at h2 ⊢
  rw [← TensorProduct.tmul_smul]
  exact tmul_mem_tensorLatticeOn (show (LusztigFree.weight w₁, LusztigFree.weight w₂) ∈
    totalWeights ξ from h) (mono_mem_crystalLattice C n w₁) (mono_mem_weightSpace C n w₁) h2
    (Submodule.smul_mem _ _ (mono_mem_weightSpace C m w₂))

/-- Modulo `q`, the product form of two vectors of `L(λ) ⊗ L(μ)` of heights at most `l` depends
only on their classes modulo `q (L(λ) ⊗ L(μ))`. -/
theorem LoopInv.evalZero_productForm_congr (h : LoopInv C l) {η : I →₀ ℕ} (hη : η.degree ≤ l)
    {z z' t t' : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z - t ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) (ht : t ∈ tensorLattice C n m)
    (hz' : z' ∈ tensorLatticeOn C n m (totalWeights η))
    (ht' : t' ∈ tensorLatticeOn C n m (totalWeights η))
    (hzt' : z' - t' ∈ (RatFunc.X : RatFunc ℚ) • tensorLatticeOn C n m (totalWeights η)) :
    evalZero (productForm C n m z z') = evalZero (productForm C n m t t') := by
  have hS : ∀ p ∈ totalWeights η, p.1.degree ≤ l ∧ p.2.degree ≤ l := fun p hp =>
    ⟨(degree_le_of_mem_totalWeights hp).1.trans hη, (degree_le_of_mem_totalWeights hp).2.trans hη⟩
  rw [Crystal.mem_X_smul_iff] at hz hzt'
  have h1 := h.productForm_mem hS hz hz'
  have h2 := h.productForm_mem hS ht hzt'
  have h3 := h.productForm_mem hS ht ht'
  have e : productForm C n m z z' = productForm C n m t t' +
      ((RatFunc.X : RatFunc ℚ) * productForm C n m ((RatFunc.X : RatFunc ℚ)⁻¹ • (z - t)) z' +
        (RatFunc.X : RatFunc ℚ) *
          productForm C n m t ((RatFunc.X : RatFunc ℚ)⁻¹ • (z' - t'))) := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_inv_cancel_left₀ RatFunc.X_ne_zero, mul_inv_cancel_left₀ RatFunc.X_ne_zero, map_sub,
      map_sub, LinearMap.sub_apply]
    ring
  rw [e, Crystal.evalZero_add h3 (add_mem (mul_mem Crystal.X_mem_regularAtZero h1)
    (mul_mem Crystal.X_mem_regularAtZero h2)),
    Crystal.evalZero_add (mul_mem Crystal.X_mem_regularAtZero h1)
      (mul_mem Crystal.X_mem_regularAtZero h2), Crystal.evalZero_X_mul h1,
    Crystal.evalZero_X_mul h2, add_zero, add_zero]

/-- Statement **B** at height `l + 1` in a module `V(λ + μ)` adapted to the word: the last letter
`j₀` of the word `w` has `λ_(j₀) = 0`, and `λ` is positive at some letter of `w`. -/
theorem LoopInv.raiseMonomial_of_split (h : LoopInv C l)
    (hA : ∀ n : I → ℕ, RaiseStable C n (l + 1)) {n m ν : I → ℕ} (hν : n + m = ν) (i : I)
    {w' : List I} {j₀ : I} (hw : (w' ++ [j₀]).length = l + 1) (hn₀ : n j₀ = 0)
    (hn : ∃ j ∈ (LusztigFree.weight (w' ++ [j₀])).support, 1 ≤ n j) {η : I →₀ ℕ}
    (hη : η + Finsupp.single i 1 = LusztigFree.weight (w' ++ [j₀])) :
    kashiwaraE C ν i (mono C ν (w' ++ [j₀])) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ν ∨
      ∃ u : List I, kashiwaraE C ν i (mono C ν (w' ++ [j₀])) - mono C ν u ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C ν := by
  subst hν
  have hξdeg : (LusztigFree.weight (w' ++ [j₀])).degree = l + 1 := by rw [degree_weight, hw]
  have hηdeg : η.degree = l := by
    have := congrArg Finsupp.degree hη
    rw [degree_add_single, hξdeg] at this
    omega
  have hx : mono C (n + m) (w' ++ [j₀]) ∈
      latticePart C (n + m) (LusztigFree.weight (w' ++ [j₀])) := mono_mem_latticePart C _ _
  have hyL : kashiwaraE C (n + m) i (mono C (n + m) (w' ++ [j₀])) ∈ crystalLattice C (n + m) :=
    hA (n + m) i _ hξdeg.le _ hx
  have hyW : kashiwaraE C (n + m) i (mono C (n + m) (w' ++ [j₀])) ∈ weightSpace C (n + m) η := by
    have h1 := hx.2
    rw [← hη] at h1
    exact kashiwaraE_mem_weightSpace C (n + m) i h1
  -- it is enough to show that `Φ (ẽ_i m_w)` lies in `q (L ⊗ L)`
  have key : tensorKashiwaraE C n m i (tensorMap C n m (mono C (n + m) (w' ++ [j₀]))) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m →
      kashiwaraE C (n + m) i (mono C (n + m) (w' ++ [j₀])) ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + m) := by
    intro hΦ
    rw [← tensorMap_kashiwaraE] at hΦ
    exact h.mem_smul_of_tensorMap_mem hηdeg.le hyL hyW hΦ
  rcases h.tensorMap_mono_split (m := m) hn₀ hw.le hn with
    hz | ⟨w₁, w₂, hww, hl₁, hl₂, -, -, hz⟩
  · refine Or.inl (key (h.tensorKashiwaraE_mem_smul_succ hA i hξdeg.le ?_))
    rw [Crystal.mem_X_smul_iff] at hz ⊢
    exact mem_tensorLatticeOn_totalWeights hz
      (Submodule.smul_mem _ _ (tensorMap_mem_tensorTotalWeightSpace C n m hx.2))
  have hE1 := h.tensorKashiwaraE_mem_smul_succ hA i hξdeg.le hz
  rw [map_sub] at hE1
  rcases h.tensorKashiwaraE_mono (n := n) (m := m) i hl₁ hl₂ with hT | ⟨v₁, v₂, hvv, hT⟩
  · refine Or.inl (key ?_)
    have := add_mem hE1 hT
    rwa [sub_add_cancel] at this
  have hvη : LusztigFree.weight v₁ + LusztigFree.weight v₂ = η := by
    rw [hww, ← hη] at hvv
    exact add_right_cancel hvv
  have hΦy : tensorKashiwaraE C n m i (tensorMap C n m (mono C (n + m) (w' ++ [j₀]))) -
      mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂ ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
    have := add_mem hE1 hT
    rwa [sub_add_sub_cancel] at this
  by_cases h3 : mono C n v₁ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  · refine Or.inl (key ?_)
    have := add_mem hΦy (mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn
      (mono_tmul_mono_mem_smul_of_left (m := m) hvη h3))
    rwa [sub_add_cancel] at this
  by_cases h4 : mono C m v₂ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m
  · refine Or.inl (key ?_)
    have := add_mem hΦy (mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn
      (mono_tmul_mono_mem_smul_of_right (n := n) hvη h4))
    rwa [sub_add_cancel] at this
  have hv₁ : v₁.length ≤ l := by
    have := congrArg Finsupp.degree hvη
    rw [map_add, degree_weight, degree_weight, hηdeg] at this
    omega
  have hv₂ : v₂.length ≤ l := by
    have := congrArg Finsupp.degree hvη
    rw [map_add, degree_weight, degree_weight, hηdeg] at this
    omega
  by_cases hex : ∃ u u₁ u₂ : List I, LusztigFree.weight u = η ∧
      LusztigFree.weight u₁ + LusztigFree.weight u₂ = η ∧
      tensorMap C n m (mono C (n + m) u) - mono C n u₁ ⊗ₜ[RatFunc ℚ] mono C m u₂ ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m ∧
      mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂ - mono C n u₁ ⊗ₜ[RatFunc ℚ] mono C m u₂ ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m
  · obtain ⟨u, u₁, u₂, hu, -, hΦu, hcong⟩ := hex
    refine Or.inr ⟨u, ?_⟩
    have huW : mono C (n + m) u ∈ weightSpace C (n + m) η := by
      rw [← hu]
      exact mono_mem_weightSpace C (n + m) u
    refine h.mem_smul_of_tensorMap_mem hηdeg.le (sub_mem hyL (mono_mem_crystalLattice C _ u))
      (sub_mem hyW huW) ?_
    rw [map_sub, tensorMap_kashiwaraE]
    have := sub_mem (add_mem hΦy hcong) hΦu
    rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
  · refine Or.inl (h.mem_smul_of_form hηdeg.le hyL hyW fun u hu hu0 => ?_)
    have huW : mono C (n + m) u ∈ weightSpace C (n + m) η := by
      rw [← hu]
      exact mono_mem_weightSpace C (n + m) u
    have hulen : u.length ≤ l + 1 := by
      rw [← degree_weight, hu, hηdeg]
      omega
    have hInj : tensorMap C n m (mono C (n + m) u) ∉
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := fun hc =>
      hu0 (h.mem_smul_of_tensorMap_mem hηdeg.le (mono_mem_crystalLattice C _ u) huW hc)
    rcases h.tensorMap_mono (n := n) (m := m) (w := u) hulen with hzu | ⟨u₁, u₂, huu, hzu⟩
    · exact absurd (mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn hzu) hInj
    rw [hu] at huu hzu
    have hu1 : mono C n u₁ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      intro hc
      apply hInj
      have := add_mem (mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn hzu)
        (mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn
          (mono_tmul_mono_mem_smul_of_left (m := m) huu hc))
      rwa [sub_add_cancel] at this
    have hu2 : mono C m u₂ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C m := by
      intro hc
      apply hInj
      have := add_mem (mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn hzu)
        (mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn
          (mono_tmul_mono_mem_smul_of_right (n := n) huu hc))
      rwa [sub_add_cancel] at this
    have hnc : mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂ -
        mono C n u₁ ⊗ₜ[RatFunc ℚ] mono C m u₂ ∉
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := fun hc =>
      hex ⟨u, u₁, u₂, hu, huu, mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn hzu, hc⟩
    have h0 := (h.evalZero_productForm_mono (n := n) (m := m) hv₁ hv₂ (hvη.trans huu.symm)
      h3 h4 hu1 hu2).2 hnc
    rw [← productForm_tensorMap, tensorMap_kashiwaraE,
      h.evalZero_productForm_congr hηdeg.le hΦy
        (tensorLatticeOn_le _ (mono_tmul_mono_mem_tensorLatticeOn hvη))
        (h.tensorMap_mem (hηdeg.le.trans (Nat.le_succ l)) (mono_mem_crystalLattice C _ u) huW)
        (mono_tmul_mono_mem_tensorLatticeOn huu) hzu]
    exact h0

/-- Statement **B** of the grand loop at height `l + 1`: if the induction hypothesis holds at
height `l` and the operators `ẽ_i` preserve the lattices `L(λ)` up to height `l + 1`, then for
every word `w` of length at most `l + 1` the vector `ẽ_i m_w` is congruent modulo `q L(λ)` to
zero or to a monomial. -/
theorem LoopInv.raiseMonomial_succ (h : LoopInv C l)
    (hA : ∀ n : I → ℕ, RaiseStable C n (l + 1)) (ν : I → ℕ) : RaiseMonomial C ν (l + 1) := by
  classical
  intro i w hw
  rcases Nat.lt_or_ge w.length (l + 1) with hlt | hge
  · exact h.raise_mono ν w (by omega) i
  have hlen : w.length = l + 1 := by omega
  by_cases hi : LusztigFree.weight w i = 0
  · left
    rw [kashiwaraE_eq_zero_of_mem_weightSpace C ν i (mono_mem_weightSpace C ν w) hi]
    exact zero_mem _
  obtain ⟨η, hη⟩ : ∃ η : I →₀ ℕ, η + Finsupp.single i 1 = LusztigFree.weight w :=
    ⟨LusztigFree.weight w - Finsupp.single i 1, Finsupp.sub_add_single_one_cancel hi⟩
  have hne : w ≠ [] := by
    rintro rfl
    simp at hlen
  obtain ⟨w', j₀, rfl⟩ : ∃ w' j₀, w = w' ++ [j₀] :=
    ⟨w.dropLast, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  rcases LusztigFree.weight_eq_single_or (w' ++ [j₀]) j₀ with hpp | ⟨j, hj, hjne⟩
  · rw [LusztigFree.eq_replicate_of_weight_eq_single hpp]
    exact raiseMonomial_replicate C ν i j₀ _
  have hξdeg : (LusztigFree.weight (w' ++ [j₀])).degree = l + 1 := by rw [degree_weight, hlen]
  have hηdeg : η.degree = l := by
    have := congrArg Finsupp.degree hη
    rw [degree_add_single, hξdeg] at this
    omega
  have hmW := mono_mem_weightSpace C ν (w' ++ [j₀])
  by_cases hm0 : mono C ν (w' ++ [j₀]) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ν
  · exact Or.inl ((hA ν).kashiwaraE_mem_X_smul i hξdeg.le hm0 hmW)
  -- statement **B** in the module `V(λ + α_j^∨)`, split along the last letter
  have hB := h.raiseMonomial_of_split hA (n := Function.update (ν + Pi.single j 1) j₀ 0)
    (m := Pi.single j₀ ((ν + Pi.single j 1 : I → ℕ) j₀)) (ν := ν + Pi.single j 1)
    (by
      funext k
      by_cases hk : k = j₀
      · subst hk
        rw [Pi.add_apply, Function.update_self, Pi.single_eq_same, zero_add]
      · rw [Pi.add_apply, Function.update_of_ne hk, Pi.single_eq_of_ne hk, add_zero])
    i hlen (Function.update_self _ _ _)
    ⟨j, hj, by
      rw [Function.update_of_ne hjne, Pi.add_apply, Pi.single_eq_same]
      omega⟩ hη
  -- descent to `V(λ)` through `p`
  have hyW := mono_mem_weightSpace C (ν + Pi.single j 1) (w' ++ [j₀])
  have hD1 := h.weightProj_mono (n := ν) (m := Pi.single j 1) (w := w' ++ [j₀]) hlen.le
  have hpyW := weightProj_mem_weightSpace C ν (Pi.single j 1) hyW
  have hpy : weightProj C ν (Pi.single j 1) (mono C (ν + Pi.single j 1) (w' ++ [j₀])) ∉
      (RatFunc.X : RatFunc ℚ) • crystalLattice C ν := by
    intro hc
    apply hm0
    have := sub_mem hc hD1
    rwa [sub_sub_cancel] at this
  have hPE := h.weightProj_kashiwaraE_mono hA i (n := ν) (m := Pi.single j 1) hlen.le hpy
  have hE3 := (hA ν).kashiwaraE_mem_X_smul i hξdeg.le hD1 (sub_mem hpyW hmW)
  rw [map_sub] at hE3
  have hcong : kashiwaraE C ν i (mono C ν (w' ++ [j₀])) -
      weightProj C ν (Pi.single j 1) (kashiwaraE C (ν + Pi.single j 1) i
        (mono C (ν + Pi.single j 1) (w' ++ [j₀]))) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C ν := by
    have := neg_mem (add_mem hPE hE3)
    rwa [sub_add_sub_cancel, neg_sub] at this
  have heyW : kashiwaraE C (ν + Pi.single j 1) i (mono C (ν + Pi.single j 1) (w' ++ [j₀])) ∈
      weightSpace C (ν + Pi.single j 1) η := by
    rw [← hη] at hyW
    exact kashiwaraE_mem_weightSpace C _ i hyW
  have hzero : kashiwaraE C (ν + Pi.single j 1) i (mono C (ν + Pi.single j 1) (w' ++ [j₀])) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C (ν + Pi.single j 1) →
      kashiwaraE C ν i (mono C ν (w' ++ [j₀])) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ν := by
    intro hb
    have := add_mem hcong (h.weightProj_mem_smul (n := ν) (m := Pi.single j 1)
      (by omega : η.degree ≤ l + 1) hb heyW)
    rwa [sub_add_cancel] at this
  rcases hB with hb | ⟨u, hb⟩
  · exact Or.inl (hzero hb)
  · by_cases hu : LusztigFree.weight u = η
    · refine Or.inr ⟨u, ?_⟩
      have huW : mono C (ν + Pi.single j 1) u ∈ weightSpace C (ν + Pi.single j 1) η := by
        rw [← hu]
        exact mono_mem_weightSpace C _ u
      have h1 := h.weightProj_mem_smul (n := ν) (m := Pi.single j 1)
        (by omega : η.degree ≤ l + 1) hb (sub_mem heyW huW)
      rw [map_sub] at h1
      have h2 := h.weightProj_mono (n := ν) (m := Pi.single j 1) (w := u)
        (by rw [← degree_weight, hu, hηdeg]; omega)
      have := add_mem (add_mem hcong h1) h2
      rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this
    · exact Or.inl (hzero (mem_smul_crystalLattice_of_sub_mem C _ (Ne.symm hu) heyW
        (mono_mem_weightSpace C _ u) hb))

end Step

end IntegrableModule.RootForm

end QuantumGroup
