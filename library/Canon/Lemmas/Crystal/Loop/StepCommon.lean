/-
Kashiwara's grand loop: lemmas shared by the steps that follow statement `A` at height `l + 1`.
-/
import Canon.Lemmas.Crystal.Loop.StepStable

/-!
# The grand loop: common lemmas for the steps at height `l + 1`

Under the induction hypothesis `LoopInv C l`, and given statement `A` at height `l + 1` for all
the modules (`hA : ∀ n, RaiseStable C n (l + 1)`, step 1):

* `LoopInv.tensorKashiwaraE_mem_succ`, `LoopInv.tensorKashiwaraE_mem_smul_succ`: `ẽ_i` maps the
  part of `L(λ) ⊗ L(μ)` of total height at most `l + 1` into `L(λ) ⊗ L(μ)`, and `q` times it into
  `q (L(λ) ⊗ L(μ))`; `LoopInv.tensorKashiwaraF_mem`: `f̃_i` in total height at most `l`.
* `LoopInv.tensorMap_mono_split`: for a monomial `m_w` of `V(λ + μ)` of length at most `l + 1`
  whose first letter `j₀` has `⟨h_j₀, λ⟩ = 0`, with `λ` positive somewhere on the support of the
  weight, `Φ (m_w)` is congruent modulo `q (L(λ) ⊗ L(μ))` to zero or to a tensor
  `m_{w₁} ⊗ m_{w₂}` of two monomials of lengths at most `l`, both outside `q L`.
* `LoopInv.weightProj_kashiwaraE_mono`: `p ẽ_i (m_w) ≡ ẽ_i p (m_w)` modulo `q L(λ)` for the
  monomials `m_w` of `V(λ + μ)` of length at most `l + 1` with `p (m_w) ∉ q L(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise TensorProduct

variable {I : Type*} {C : CartanDatum I}

/-! ### The operators of Kashiwara on `L(λ) ⊗ L(μ)` -/

section Tensor

variable {l : ℕ} {n m : I → ℕ}

/-- Given `A` at height `l + 1`, `ẽ_i` maps the part of `L ⊗ L` of total weight `ξ`,
`|ξ| ≤ l + 1`, into `L ⊗ L`. -/
theorem LoopInv.tensorKashiwaraE_mem_succ (h : LoopInv C l)
    (hA : ∀ n : I → ℕ, RaiseStable C n (l + 1)) (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l + 1)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLatticeOn C n m (totalWeights ξ)) :
    tensorKashiwaraE C n m i z ∈ tensorLattice C n m := by
  refine Crystal.map_mem_of_mem_span (tensorKashiwaraE C n m i) ?_ hz
  rintro _ ⟨p, hp, x, hx, y, hy, hxp, hyp, rfl⟩
  have hd := degree_le_of_mem_totalWeights hp
  have h1 := (h.smul_tensorKashiwara_mem i (n := n) (m := m) (by omega : p.1.degree ≤ l + 1)
    (by omega : p.2.degree ≤ l + 1) hxp hyp 1 1 (by rwa [one_smul])
    (by rw [one_smul]; exact hA n i p.1 (by omega) x ⟨hx, hxp⟩) (by rwa [one_smul])
    (by rw [one_smul]; exact hA m i p.2 (by omega) y ⟨hy, hyp⟩)).1
  rwa [one_mul, one_smul] at h1

/-- `f̃_i` maps the part of `L ⊗ L` of total weight `ξ`, `|ξ| ≤ l`, into `L ⊗ L`. -/
theorem LoopInv.tensorKashiwaraF_mem (h : LoopInv C l) (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLatticeOn C n m (totalWeights ξ)) :
    tensorKashiwaraF C n m i z ∈ tensorLattice C n m := by
  refine Crystal.map_mem_of_mem_span (tensorKashiwaraF C n m i) ?_ hz
  rintro _ ⟨p, hp, x, hx, y, hy, hxp, hyp, rfl⟩
  have hd := degree_le_of_mem_totalWeights hp
  have h1 := (h.smul_tensorKashiwara_mem i (n := n) (m := m) (by omega : p.1.degree ≤ l + 1)
    (by omega : p.2.degree ≤ l + 1) hxp hyp 1 1 (by rwa [one_smul])
    (by rw [one_smul]; exact h.stable n p.1 (by omega) i x hx hxp) (by rwa [one_smul])
    (by rw [one_smul]; exact h.stable m p.2 (by omega) i y hy hyp)).2
  rwa [one_mul, one_smul] at h1

end Tensor

section Monomials

variable {l : ℕ} {n m : I → ℕ}

/-- A weight with `ξ i ≠ 0` is of the form `η + α_i`. -/
theorem exists_eq_add_single {ξ : I →₀ ℕ} {i : I} (hi : ξ i ≠ 0) :
    ∃ η : I →₀ ℕ, ξ = η + Finsupp.single i 1 := by
  refine ⟨ξ - Finsupp.single i 1, (tsub_add_cancel_of_le ?_).symm⟩
  rw [Finsupp.single_le_iff]
  omega

/-- A vector of `L ⊗ L` of total weight `ξ` lies in the part of `L ⊗ L` with weights of sum
`ξ`. -/
theorem mem_tensorLatticeOn_totalWeights {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m} (hz : z ∈ tensorLattice C n m)
    (hzξ : z ∈ tensorTotalWeightSpace C n m ξ) : z ∈ tensorLatticeOn C n m (totalWeights ξ) := by
  refine mem_tensorLatticeOn_of_mem hz ?_
  exact (iSup_le fun ξ' => iSup_le fun ξ'' => iSup_le fun hξ =>
    le_iSup₂_of_le (f := fun (p : (I →₀ ℕ) × (I →₀ ℕ)) (_ : p ∈ totalWeights ξ) =>
      tensorWeightSpace C n m p.1 p.2) (ξ', ξ'') hξ le_rfl :
    tensorTotalWeightSpace C n m ξ ≤ _) hzξ

/-- `q` times the part of `L ⊗ L` with weights in `S` lies in `q (L ⊗ L)`. -/
theorem mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn {S : Set ((I →₀ ℕ) × (I →₀ ℕ))}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLatticeOn C n m S) :
    z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  rw [Crystal.mem_X_smul_iff] at hz ⊢
  exact tensorLatticeOn_le S hz

/-- Given `A` at height `l + 1`, `ẽ_i` maps `q` times the part of `L ⊗ L` of total weight `ξ`,
`|ξ| ≤ l + 1`, into `q (L ⊗ L)`. -/
theorem LoopInv.tensorKashiwaraE_mem_smul_succ (h : LoopInv C l)
    (hA : ∀ n : I → ℕ, RaiseStable C n (l + 1)) (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l + 1)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLatticeOn C n m (totalWeights ξ)) :
    tensorKashiwaraE C n m i z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m :=
  Crystal.map_mem_X_smul (tensorKashiwaraE C n m i)
    (fun _ hx => h.tensorKashiwaraE_mem_succ hA i hξ hx) hz

/-- `p` maps the vectors of `q L(λ + μ)` of weight `ξ`, `|ξ| ≤ l + 1`, into `q L(λ)`. -/
theorem LoopInv.weightProj_mem_smul (h : LoopInv C l) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l + 1)
    {y : IntegrableModule.RootForm C (n + m)} (hy : y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + m))
    (hyξ : y ∈ weightSpace C (n + m) ξ) :
    weightProj C n m y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  rw [Crystal.mem_X_smul_iff] at hy ⊢
  rw [← map_smul]
  exact h.weightProj_mem hξ hy (Submodule.smul_mem _ _ hyξ)

/-- The image under `Φ` of a monomial of `V(λ + μ)` of length `l + 1` whose first letter `j₀`
has `⟨h_j₀, λ⟩ = 0`, when `λ` is positive somewhere on the support of the weight: modulo
`q (L ⊗ L)` it is `0` or a tensor of two monomials of lengths at most `l` outside `q L`. -/
theorem LoopInv.tensorMap_mono_split (h : LoopInv C l) {j₀ : I} (hn : n j₀ = 0) {w : List I}
    (hw : (w ++ [j₀]).length ≤ l + 1)
    (hj : ∃ j ∈ (LusztigFree.weight (w ++ [j₀])).support, 1 ≤ n j) :
    tensorMap C n m (mono C (n + m) (w ++ [j₀])) ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m ∨
      ∃ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ =
          LusztigFree.weight (w ++ [j₀]) ∧ w₁.length ≤ l ∧ w₂.length ≤ l ∧
        mono C n w₁ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∧
        mono C m w₂ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C m ∧
        tensorMap C n m (mono C (n + m) (w ++ [j₀])) - mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈
          (RatFunc.X : RatFunc ℚ) •
            tensorLatticeOn C n m (totalWeights (LusztigFree.weight (w ++ [j₀]))) := by
  classical
  have hξd : (LusztigFree.weight (w ++ [j₀])).degree ≤ l + 1 := by rwa [degree_weight]
  have hx := mono_mem_crystalLattice C (n + m) (w ++ [j₀])
  have hxξ := mono_mem_weightSpace C (n + m) (w ++ [j₀])
  rcases h.tensorMap_mono (n := n) (m := m) hw with h1 | ⟨w₁, w₂, hw12, h1⟩
  · exact Or.inl (mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn h1)
  have h1' := mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn h1
  by_cases hm1 : mono C n w₁ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  · left
    have h2 := add_mem h1' (tmul_mem_smul_tensorLattice_left hm1 (mono_mem_crystalLattice C m w₂))
    rwa [sub_add_cancel] at h2
  by_cases hm2 : mono C m w₂ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m
  · left
    have h2 := add_mem h1' (tmul_mem_smul_tensorLattice_right (mono_mem_crystalLattice C n w₁) hm2)
    rwa [sub_add_cancel] at h2
  have hlen : w₁.length + w₂.length = (w ++ [j₀]).length := by
    rw [← degree_weight, ← degree_weight, ← degree_weight, ← map_add, hw12]
  have hw₂ : w₂ ≠ [] := by
    rintro rfl
    apply hm1
    -- `S Φ m_w ≡ m_w₁` and `S Φ m_w ≡ 0`
    have h2 := tensorProj_mem_smul_crystalLattice C n m h1'
    rw [map_sub, tensorProj_tmul, mono_nil, counit_vector, one_smul, ← weightProj_apply] at h2
    have h3 := h.weightProj_mono (n := n) (m := m) hw
    rw [mono_append_singleton_eq_zero hn, sub_zero] at h3
    have h4 := sub_mem h3 h2
    rwa [sub_sub_cancel] at h4
  have hw₁ : w₁ ≠ [] := by
    rintro rfl
    apply hm2
    have h2 := tensorProjRight_mem_smul_crystalLattice h1'
    rw [map_sub, tensorProjRight_tmul, mono_nil, counit_vector, one_smul] at h2
    obtain ⟨y', hy', e⟩ := h.tensorProjRight_tensorMap_mem (n := n) (m := m) hξd hx hxξ
    set E : ℕ := (LusztigFree.weight (w ++ [j₀])).sum fun j k => k * (C.d j * n j) with hE
    have hE1 : 1 ≤ E := by
      obtain ⟨j, hj, hnj⟩ := hj
      set ξ : I →₀ ℕ := LusztigFree.weight (w ++ [j₀])
      have h3 : ξ j * (C.d j * n j) ≤ E :=
        Finset.single_le_sum (f := fun j => ξ j * (C.d j * n j)) (fun _ _ => Nat.zero_le _) hj
      have h4 : 1 ≤ ξ j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      have h5 := C.d_pos j
      calc 1 = 1 * (1 * 1) := by norm_num
        _ ≤ ξ j * (C.d j * n j) := Nat.mul_le_mul h4 (Nat.mul_le_mul h5 hnj)
        _ ≤ E := h3
    obtain ⟨E', hE'⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    have h3 : tensorProjRight C n m (tensorMap C n m (mono C (n + m) (w ++ [j₀]))) ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C m := by
      rw [e, hE', pow_succ', mul_smul]
      exact Submodule.smul_mem_pointwise_smul _ _ _
        ((crystalLattice C m).smul_mem
          ⟨(RatFunc.X : RatFunc ℚ) ^ E', pow_mem Crystal.X_mem_regularAtZero E'⟩ hy')
    have h4 := sub_mem h3 h2
    rwa [sub_sub_cancel] at h4
  have hl1 : 1 ≤ w₁.length := List.length_pos_iff.mpr hw₁
  have hl2 : 1 ≤ w₂.length := List.length_pos_iff.mpr hw₂
  exact Or.inr ⟨w₁, w₂, hw12, by omega, by omega, hm1, hm2, h1⟩

/-- `p ẽ_i ≡ ẽ_i p` modulo `q L(λ)` on the monomials of `V(λ + μ)` of length at most `l + 1`
whose image under `p` is not in `q L(λ)`. -/
theorem LoopInv.weightProj_kashiwaraE_mono (h : LoopInv C l)
    (hA : ∀ n : I → ℕ, RaiseStable C n (l + 1)) (i : I) {w : List I} (hw : w.length ≤ l + 1)
    (hp : weightProj C n m (mono C (n + m) w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    weightProj C n m (kashiwaraE C (n + m) i (mono C (n + m) w)) -
        kashiwaraE C n i (weightProj C n m (mono C (n + m) w)) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  classical
  have hξd : (LusztigFree.weight w).degree ≤ l + 1 := by rwa [degree_weight]
  rcases h.tensorMap_mono (n := n) (m := m) hw with h1 | ⟨w₁, w₂, hw12, h1⟩
  · exact absurd (tensorProj_mem_smul_crystalLattice C n m
      (mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn h1)) hp
  have h1' := mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn h1
  have h2 := tensorProj_mem_smul_crystalLattice C n m h1'
  rw [map_sub, tensorProj_tmul, ← weightProj_apply] at h2
  have hw₂ : w₂ = [] := by
    by_contra hne
    have h0 : counit C m (mono C m w₂) = 0 := by
      rw [mono, counit_monomial, if_neg hne]
    rw [h0, zero_smul, sub_zero] at h2
    exact hp h2
  subst hw₂
  rw [mono_nil, counit_vector, one_smul] at h2
  rw [LusztigFree.weight_nil, add_zero] at hw12
  -- `h2 : p y - m_w₁ ∈ q L(λ)`
  have hm1ξ : mono C n w₁ ∈ weightSpace C n (LusztigFree.weight w) :=
    hw12 ▸ mono_mem_weightSpace C n w₁
  have h3 := h.tensorKashiwaraE_mem_smul_succ hA i hξd h1
  rw [map_sub, ← tensorMap_kashiwaraE, mono_nil] at h3
  have h4 := tensorProj_mem_smul_crystalLattice C n m h3
  rw [map_sub, ← weightProj_apply] at h4
  have h5 := h.smul_tensorProj_tensorKashiwaraE_sub (m := m) i hξd hm1ξ 1
    (by rw [one_smul]; exact mono_mem_crystalLattice C n w₁)
    (by rw [one_smul]
        exact hA n i _ hξd _ ⟨mono_mem_crystalLattice C n w₁, hm1ξ⟩)
  rw [one_smul] at h5
  have h6 := (hA n).kashiwaraE_mem_X_smul i hξd h2
    (sub_mem (weightProj_mem_weightSpace C n m (mono_mem_weightSpace C (n + m) w)) hm1ξ)
  rw [map_sub] at h6
  have h7 := sub_mem (add_mem h4 h5) h6
  convert h7 using 1
  abel

end Monomials

end IntegrableModule.RootForm

end QuantumGroup
