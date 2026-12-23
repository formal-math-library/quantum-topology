/-
Steps 4 and 5 of Kashiwara's grand loop: `f̃_i ẽ_i ≡ 1` on monomials in height `l + 1`.
-/
import Canon.Lemmas.Crystal.Loop.StepCommon
import Canon.Lemmas.Crystal.Loop.AdjointLattice

/-!
# The grand loop, steps 4 and 5: statement `N` at height `l + 1`

From the induction hypothesis `LoopInv C l` and statement `A` at height `l + 1` we prove statement
`N` at height `l + 1` (`LoopInv.lowerRaise_succ`): for a word `w` of length at most `l + 1` with
`m_w ∉ q L(λ)` and `ẽ_i m_w ∉ q L(λ)`, one has `f̃_i ẽ_i m_w ≡ m_w` modulo `q L(λ)`.

* `LoopInv.lowerRaise_split` (step 4): the statement in `V(λ + μ)` when the first letter `j₀` of
  `w` has `⟨h_j₀, λ⟩ = 0`, `λ` and `μ` are positive somewhere on the support of the weight of
  `w`, and `V(λ + μ)` has no singular vectors up to that weight.  There `Φ` is injective modulo
  `q` in height `l + 1`, `Φ (m_w)` is a tensor of two shorter monomials modulo `q`, and the
  statement holds for tensors of shorter monomials.
* Step 5: a general highest weight is reached from a large one through the projection
  `p : V(λ + μ) → V(λ)`, which commutes with `f̃_i` and, on monomials, with `ẽ_i`, modulo `q`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise TensorProduct

variable {I : Type*} {C : CartanDatum I}

section StepLower

variable {l : ℕ} {n m : I → ℕ}

/-- **Step 4 of the grand loop**: `N` at height `l + 1` for the monomials of `V(λ + μ)` whose
first letter `j₀` has `⟨h_j₀, λ⟩ = 0`, when `λ` and `μ` are positive somewhere on the support of
the weight and `V(λ + μ)` has no singular vectors up to that weight. -/
theorem LoopInv.lowerRaise_split (h : LoopInv C l) (hA : ∀ n : I → ℕ, RaiseStable C n (l + 1))
    (i : I) {j₀ : I} (hn : n j₀ = 0) {w : List I} (hw : (w ++ [j₀]).length ≤ l + 1)
    (hj : ∃ j ∈ (LusztigFree.weight (w ++ [j₀])).support, 1 ≤ n j)
    (hm : ∃ j ∈ (LusztigFree.weight (w ++ [j₀])).support, 1 ≤ m j)
    (hgood : NoSingular C (n + m) (LusztigFree.weight (w ++ [j₀])))
    (hx : mono C (n + m) (w ++ [j₀]) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + m))
    (he : kashiwaraE C (n + m) i (mono C (n + m) (w ++ [j₀])) ∉
      (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + m)) :
    kashiwaraF C (n + m) i (kashiwaraE C (n + m) i (mono C (n + m) (w ++ [j₀]))) -
      mono C (n + m) (w ++ [j₀]) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + m) := by
  have hξd : (LusztigFree.weight (w ++ [j₀])).degree ≤ l + 1 := by rwa [degree_weight]
  have hxL := mono_mem_crystalLattice C (n + m) (w ++ [j₀])
  have hxξ := mono_mem_weightSpace C (n + m) (w ++ [j₀])
  have hi : LusztigFree.weight (w ++ [j₀]) i ≠ 0 := fun h0 => he (by
    rw [kashiwaraE_eq_zero_of_mem_weightSpace C (n + m) i hxξ h0]
    exact zero_mem _)
  obtain ⟨η, hη⟩ := exists_eq_add_single hi
  have hηd : η.degree ≤ l := by rw [hη, degree_add_single] at hξd; omega
  have heL : kashiwaraE C (n + m) i (mono C (n + m) (w ++ [j₀])) ∈ crystalLattice C (n + m) :=
    hA (n + m) i _ hξd _ ⟨hxL, hxξ⟩
  have heξ : kashiwaraE C (n + m) i (mono C (n + m) (w ++ [j₀])) ∈ weightSpace C (n + m) η :=
    kashiwaraE_mem_weightSpace C (n + m) i (hη ▸ hxξ)
  rcases h.tensorMap_mono_split (m := m) hn hw hj with
    h1 | ⟨w₁, w₂, hw12, hl1, hl2, hm1, hm2, h1⟩
  · exact absurd (h.mem_smul_of_tensorMap_mem_succ hξd hgood hj hm hxL hxξ h1) hx
  have h1' := mem_smul_tensorLattice_of_mem_smul_tensorLatticeOn h1
  -- `ẽ_i Φ x ≡ ẽ_i (m_w₁ ⊗ m_w₂)`
  have h2 := h.tensorKashiwaraE_mem_smul_succ hA i hξd h1
  rw [map_sub, ← tensorMap_kashiwaraE] at h2
  have h3 : tensorKashiwaraE C n m i (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) ∉
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
    intro hcon
    have h4 := add_mem h2 hcon
    rw [sub_add_cancel] at h4
    exact he (h.mem_smul_of_tensorMap_mem hηd heL heξ h4)
  have h5 := h.tensorKashiwaraF_tensorKashiwaraE_mono i hl1 hl2 h3
  -- `f̃_i ẽ_i` maps `Φ x - m_w₁ ⊗ m_w₂` into `q (L ⊗ L)`
  have h6 : tensorKashiwaraF C n m i (tensorKashiwaraE C n m i
      (tensorMap C n m (mono C (n + m) (w ++ [j₀])) -
        mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂)) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
    obtain ⟨z', hz', e⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
    rw [← e, map_smul, map_smul]
    refine Submodule.smul_mem_pointwise_smul _ _ _ ?_
    have h7 := h.tensorKashiwaraE_mem_succ hA i hξd hz'
    have h8 : tensorKashiwaraE C n m i z' ∈ tensorTotalWeightSpace C n m η :=
      tensorKashiwaraE_mem_tensorTotalWeightSpace i
        (hη ▸ mem_tensorTotalWeightSpace_of_mem_tensorLatticeOn hz')
    exact h.tensorKashiwaraF_mem i hηd (mem_tensorLatticeOn_totalWeights h7 h8)
  have h9 : tensorMap C n m (kashiwaraF C (n + m) i (kashiwaraE C (n + m) i
      (mono C (n + m) (w ++ [j₀]))) - mono C (n + m) (w ++ [j₀])) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
    rw [map_sub, tensorMap_kashiwaraF, tensorMap_kashiwaraE]
    rw [map_sub, map_sub] at h6
    have h10 := sub_mem (add_mem h6 h5) h1'
    convert h10 using 1
    abel
  refine h.mem_smul_of_tensorMap_mem_succ hξd hgood hj hm
    (sub_mem (kashiwaraF_mem_crystalLattice C (n + m) i heL) hxL) (sub_mem ?_ hxξ) h9
  have h11 := kashiwaraF_mem_weightSpace C (n + m) i heξ
  rwa [← hη] at h11

open Classical in
/-- **Steps 4 and 5 of the grand loop**: `N` at height `l + 1`. -/
theorem LoopInv.lowerRaise_succ (h : LoopInv C l) (hA : ∀ n : I → ℕ, RaiseStable C n (l + 1))
    (n : I → ℕ) : LowerRaise C n (l + 1) := by
  intro i w hw hm he
  rcases Nat.lt_or_ge l w.length with hl | hl
  swap
  · exact h.lower_raise n w hl i he
  rcases List.eq_nil_or_concat w with rfl | ⟨w', j₀, rfl⟩
  · simp at hl
  rw [List.concat_eq_append] at hw hm he hl ⊢
  have hξd : (LusztigFree.weight (w' ++ [j₀])).degree ≤ l + 1 := by rwa [degree_weight]
  have hj₀ : j₀ ∈ (LusztigFree.weight (w' ++ [j₀])).support :=
    mem_support_of_weight_append_singleton rfl
  have hxL := mono_mem_crystalLattice C n (w' ++ [j₀])
  have hxξ := mono_mem_weightSpace C n (w' ++ [j₀])
  have hi : LusztigFree.weight (w' ++ [j₀]) i ≠ 0 := fun h0 => he (by
    rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i hxξ h0]
    exact zero_mem _)
  obtain ⟨η, hη⟩ := exists_eq_add_single hi
  have hηd : η.degree ≤ l := by rw [hη, degree_add_single] at hξd; omega
  by_cases hnp : ∃ j ∈ (LusztigFree.weight (w' ++ [j₀])).support, j ≠ j₀
  · obtain ⟨j₁, hj₁, hj₁₀⟩ := hnp
    obtain ⟨μ, hμ, hgood⟩ := exists_add_noSingular C n (LusztigFree.weight (w' ++ [j₀])) 1
    have hsplit : Function.update (n + μ) j₀ 0 + Pi.single j₀ ((n + μ) j₀) = n + μ := by
      funext j'
      by_cases hjj : j' = j₀
      · subst hjj
        rw [Pi.add_apply, Function.update_self, Pi.single_eq_same, zero_add]
      · rw [Pi.add_apply, Function.update_of_ne hjj, Pi.single_eq_of_ne hjj, add_zero]
    have hj' : ∃ j ∈ (LusztigFree.weight (w' ++ [j₀])).support,
        1 ≤ Function.update (n + μ) j₀ 0 j := by
      refine ⟨j₁, hj₁, ?_⟩
      rw [Function.update_of_ne hj₁₀, Pi.add_apply]
      have := hμ j₁ hj₁
      omega
    have hm' : ∃ j ∈ (LusztigFree.weight (w' ++ [j₀])).support,
        1 ≤ (Pi.single j₀ ((n + μ) j₀) : I → ℕ) j := by
      refine ⟨j₀, hj₀, ?_⟩
      rw [Pi.single_eq_same, Pi.add_apply]
      have := hμ j₀ hj₀
      omega
    have key := h.lowerRaise_split (n := Function.update (n + μ) j₀ 0)
      (m := Pi.single j₀ ((n + μ) j₀)) hA i (Function.update_self ..) hw hj' hm'
      (by rw [hsplit]; exact hgood)
    rw [hsplit] at key
    have hyL := mono_mem_crystalLattice C (n + μ) (w' ++ [j₀])
    have hyξ := mono_mem_weightSpace C (n + μ) (w' ++ [j₀])
    have hp1 := h.weightProj_mono (n := n) (m := μ) hw
    have hpy : weightProj C n μ (mono C (n + μ) (w' ++ [j₀])) ∉
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      intro hcon
      have h1 := sub_mem hcon hp1
      rw [sub_sub_cancel] at h1
      exact hm h1
    have hy : mono C (n + μ) (w' ++ [j₀]) ∉
        (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + μ) := fun hcon =>
      hpy (h.weightProj_mem_smul hξd hcon hyξ)
    have hPE := h.weightProj_kashiwaraE_mono (n := n) (m := μ) hA i hw hpy
    have h5 := (hA n).kashiwaraE_mem_X_smul i hξd hp1
      (sub_mem (weightProj_mem_weightSpace C n μ hyξ) hxξ)
    rw [map_sub] at h5
    have h6 := add_mem hPE h5
    rw [sub_add_sub_cancel] at h6
    -- `h6 : p (ẽ_i y) - ẽ_i m_w ∈ q L(λ)`
    have heyη : kashiwaraE C (n + μ) i (mono C (n + μ) (w' ++ [j₀])) ∈ weightSpace C (n + μ) η :=
      kashiwaraE_mem_weightSpace C (n + μ) i (hη ▸ hyξ)
    have hey : kashiwaraE C (n + μ) i (mono C (n + μ) (w' ++ [j₀])) ∉
        (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + μ) := by
      intro hcon
      have h7 := h.weightProj_mem_smul (n := n) (m := μ) (by omega : η.degree ≤ l + 1) hcon heyη
      have h8 := sub_mem h7 h6
      rw [sub_sub_cancel] at h8
      exact he h8
    have h4 := key hy hey
    have heyL : kashiwaraE C (n + μ) i (mono C (n + μ) (w' ++ [j₀])) ∈ crystalLattice C (n + μ) :=
      hA (n + μ) i _ hξd _ ⟨hyL, hyξ⟩
    have hfeξ : kashiwaraF C (n + μ) i (kashiwaraE C (n + μ) i (mono C (n + μ) (w' ++ [j₀]))) ∈
        weightSpace C (n + μ) (LusztigFree.weight (w' ++ [j₀])) := by
      have h11 := kashiwaraF_mem_weightSpace C (n + μ) i heyη
      rwa [← hη] at h11
    have h8 := h.weightProj_mem_smul (n := n) (m := μ) hξd h4 (sub_mem hfeξ hyξ)
    rw [map_sub] at h8
    have h9 := h.tensorProj_tensorKashiwaraF (n := n) (m := μ) i hηd
      (h.tensorMap_mem (by omega : η.degree ≤ l + 1) heyL heyη)
    rw [← tensorMap_kashiwaraF, ← weightProj_apply, ← weightProj_apply] at h9
    have h10 := kashiwaraF_mem_X_smul C n i h6
    rw [map_sub] at h10
    have h12 := add_mem (sub_mem (sub_mem h8 h9) h10) hp1
    convert h12 using 1
    abel
  · -- the pure powers
    have hsingle : LusztigFree.weight (w' ++ [j₀]) =
        Finsupp.single j₀ (LusztigFree.weight (w' ++ [j₀]) j₀) := by
      ext j
      by_cases hj : j = j₀
      · subst hj
        rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hj]
        by_contra hne
        exact hnp ⟨j, Finsupp.mem_support_iff.mpr hne, hj⟩
    have hij : i = j₀ := by
      by_contra hne
      apply hi
      rw [hsingle, Finsupp.single_eq_of_ne hne]
    subst hij
    have hrep := LusztigFree.eq_replicate_of_weight_eq_single hsingle
    set c := LusztigFree.weight (w' ++ [i]) i with hc
    have hm0 : ∀ c : ℕ, mono C n (List.replicate c i) =
        (kashiwaraF C n i ^ c) (vector C n) := by
      intro c
      induction c with
      | zero => rw [List.replicate_zero, mono_nil, pow_zero, Module.End.one_apply]
      | succ c ih => rw [List.replicate_succ, mono_cons, ih, pow_succ', Module.End.mul_apply]
    rw [hrep, hm0] at he ⊢
    obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [hc'] at he ⊢
    rcases Nat.lt_or_ge c' (n i) with hcn | hcn
    · rw [kashiwaraE_kashiwaraF_pow_vector C n i hcn, pow_succ', Module.End.mul_apply, sub_self]
      exact zero_mem _
    · exfalso
      apply he
      rw [kashiwaraF_pow_vector,
        dividedPower_theta_smul_vector_eq_zero C n i (Nat.lt_succ_of_le hcn), map_zero]
      exact zero_mem _

end StepLower

end IntegrableModule.RootForm

end QuantumGroup
