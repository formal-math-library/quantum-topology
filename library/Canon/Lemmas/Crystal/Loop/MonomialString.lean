/-
Monomials and heads of strings in the grand loop.
-/
import Canon.Lemmas.Crystal.Loop.Consequences

/-!
# Monomials and heads of strings below the level of the induction

Consequences of the statements **A**, **B**, **N** of Kashiwara's grand loop for one module
`V(λ)`, in the weights of height at most `l`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.RaiseStable.kashiwaraE_kashiwaraF_mem`: the composite
  `ẽ_i f̃_i` maps `L(λ)_ξ` into `L(λ)`.
* `QuantumGroup.IntegrableModule.RootForm.RaiseStable.exists_sub_mem_X_smul_of_kashiwaraE_mem`: a vector
  of `L(λ)_ξ` with `ẽ_i x ∈ q L(λ)` is congruent modulo `q L(λ)` to a vector of `L(λ)_ξ` killed
  by `E_i`.
* `QuantumGroup.IntegrableModule.RootForm.exists_mono_sub_dividedPowerInt_mem`: a monomial outside
  `q L(λ)` is congruent modulo `q L(λ)` to a divided power `F_i^(a) u` of a vector `u` of `L(λ)`
  killed by `E_i`.
* `QuantumGroup.IntegrableModule.RootForm.kashiwaraE_kashiwaraF_mono_sub_mem`: `ẽ_i f̃_i m_w ≡ m_w`
  modulo `q L(λ)` when `f̃_i m_w ∉ q L(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {n : I → ℕ}

/-! ### Divided powers of a vector killed by `E_i` -/

/-- `f̃_i (F_i^(a) u) = F_i^(a+1) u` for a weight vector `u` killed by `E_i` with
`F_i^(a) u ≠ 0`. -/
theorem kashiwaraF_dividedPowerInt_of_ne_zero (i : I) {η : I →₀ ℕ} {u : IntegrableModule.RootForm C n}
    (hu : u ∈ weightSpace C n η) (hE : opE C n i u = 0) {a : ℕ}
    (h0 : Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) (a : ℤ) u ≠ 0) :
    kashiwaraF C n i
        (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) (a : ℤ) u) =
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) ((a + 1 : ℕ) : ℤ) u := by
  rw [dividedPowerInt_opF_apply] at h0
  obtain ⟨m, ham, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h0
  rw [dividedPowerInt_opF_apply, dividedPowerInt_opF_apply]
  exact kashiwaraF_dividedPower_smul C n i ham hE hK

/-- `ẽ_i (F_i^(a+1) u) = F_i^(a) u` for a weight vector `u` killed by `E_i` with
`F_i^(a+1) u ≠ 0`. -/
theorem kashiwaraE_dividedPowerInt_succ_of_ne_zero (i : I) {η : I →₀ ℕ}
    {u : IntegrableModule.RootForm C n} (hu : u ∈ weightSpace C n η) (hE : opE C n i u = 0) {a : ℕ}
    (h0 : Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) ((a + 1 : ℕ) : ℤ) u ≠ 0) :
    kashiwaraE C n i
        (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) ((a + 1 : ℕ) : ℤ) u) =
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) (a : ℤ) u := by
  rw [dividedPowerInt_opF_apply] at h0
  obtain ⟨m, ham, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h0
  rw [dividedPowerInt_opF_apply, dividedPowerInt_opF_apply]
  exact kashiwaraE_dividedPower_succ_smul C n i ham hE hK

/-! ### The composite `ẽ_i f̃_i` on the lattice -/

/-- If `ẽ_i` maps the parts of `L(λ)` of height at most `l` into `L(λ)`, then the composite
`ẽ_i f̃_i` maps `L(λ)_ξ`, `|ξ| ≤ l`, into `L(λ)`, although `f̃_i` maps it into a part of height
`|ξ| + 1`. -/
theorem RaiseStable.kashiwaraE_kashiwaraF_mem {l : ℕ} (hA : RaiseStable C n l) (i : I)
    {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n} (hx : x ∈ latticePart C n ξ) :
    kashiwaraE C n i (kashiwaraF C n i x) ∈ crystalLattice C n := by
  obtain ⟨u, hu⟩ := exists_isString C n i hx.2
  have hA' : ∀ j, 0 ≤ j → ∀ y ∈ crystalLattice C n,
      y ∈ weightSpace C n (ξ - Finsupp.single i j) → kashiwaraE C n i y ∈ crystalLattice C n :=
    fun j _ y hy hyW => hA i _ ((degree_sub_single_le ξ i j).trans hξ) y ⟨hy, hyW⟩
  have hk : ∀ k : ℕ, Crystal.dividedPowerInt
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) (k : ℤ) (u k) ∈
        crystalLattice C n := by
    intro k
    have h := hu.smul_dividedPowerInt_mem 1 0 hA'
      (by rw [pow_zero, Module.End.one_apply, one_smul]; exact hx.1) (Nat.zero_le k)
      (Nat.zero_le k)
    rwa [one_smul, Nat.cast_zero, sub_zero] at h
  rw [hu.kashiwaraF_eq, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have e : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [e]
  by_cases h0 : Crystal.dividedPowerInt
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
      ((k + 1 : ℕ) : ℤ) (u k) = 0
  · rw [h0, map_zero]
    exact zero_mem _
  · rw [kashiwaraE_dividedPowerInt_succ_of_ne_zero i (hu.mem_weightSpace k)
      (hu.raise_eq_zero k) h0]
    exact hk k

/-- If `ẽ_i` maps the parts of `L(λ)` of height at most `l` into `L(λ)`, then the composite
`ẽ_i f̃_i` maps the vectors of `q L(λ)` of weight `λ - ξ`, `|ξ| ≤ l`, into `q L(λ)`. -/
theorem RaiseStable.kashiwaraE_kashiwaraF_mem_X_smul {l : ℕ} (hA : RaiseStable C n l) (i : I)
    {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) (hxW : x ∈ weightSpace C n ξ) :
    kashiwaraE C n i (kashiwaraF C n i x) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  rw [Crystal.mem_X_smul_iff] at hx ⊢
  rw [← map_smul, ← map_smul]
  exact hA.kashiwaraE_kashiwaraF_mem i hξ ⟨hx, Submodule.smul_mem _ _ hxW⟩

/-! ### Vectors of the lattice that `ẽ_i` maps into `q L(λ)` -/

/-- If `ẽ_i` maps the parts of `L(λ)` of height at most `l` into `L(λ)`, then a vector `x` of
`L(λ)_ξ`, `|ξ| ≤ l`, with `ẽ_i x ∈ q L(λ)` is congruent modulo `q L(λ)` to a vector of `L(λ)_ξ`
killed by `E_i`: the first member of its string decomposition. -/
theorem RaiseStable.exists_sub_mem_X_smul_of_kashiwaraE_mem {l : ℕ} (hA : RaiseStable C n l)
    (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ latticePart C n ξ)
    (he : kashiwaraE C n i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ u ∈ latticePart C n ξ, opE C n i u = 0 ∧
      x - u ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨u, hu⟩ := exists_isString C n i hx.2
  have hA' : ∀ j, 1 ≤ j → ∀ y ∈ crystalLattice C n,
      y ∈ weightSpace C n (ξ - Finsupp.single i j) → kashiwaraE C n i y ∈ crystalLattice C n :=
    fun j _ y hy hyW => hA i _ ((degree_sub_single_le ξ i j).trans hξ) y ⟨hy, hyW⟩
  have hxa : (RatFunc.X : RatFunc ℚ)⁻¹ • (kashiwaraE C n i ^ 1) x ∈ crystalLattice C n := by
    rw [pow_one]
    exact (Crystal.mem_X_smul_iff _ _).mp he
  have hsub : x - u 0 = ∑ k ∈ Finset.range (ξ i),
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) ((k + 1 : ℕ) : ℤ) (u (k + 1)) := by
    conv_lhs => rw [hu.sum_eq, Finset.sum_range_succ']
    rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply, add_sub_cancel_right]
  have hmem : x - u 0 ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    rw [hsub]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Crystal.mem_X_smul_iff]
    have h := hu.smul_dividedPowerInt_mem (RatFunc.X : RatFunc ℚ)⁻¹ 1 hA' hxa
      (k := k + 1) (j := 0) (by omega) (by omega)
    rwa [Nat.cast_zero, sub_zero] at h
  refine ⟨u 0, ⟨?_, ?_⟩, hu.raise_eq_zero 0, hmem⟩
  · have h := sub_mem hx.1 (Crystal.X_smul_le _ hmem)
    rwa [sub_sub_cancel] at h
  · have h := hu.mem_weightSpace 0
    rwa [Finsupp.single_zero, tsub_zero] at h

/-! ### Monomials are congruent to divided powers of vectors killed by `E_i` -/

/-- Under the statements **A**, **B**, **N** at level `l`, a monomial `m_w`, `|w| ≤ l`, outside
`q L(λ)` is congruent modulo `q L(λ)` to `F_i^(a) u` for a vector `u` of `L(λ)` killed by `E_i`,
of weight `λ - η` with `η + a α_i = |w|`. -/
theorem exists_mono_sub_dividedPowerInt_mem {l : ℕ} (hA : RaiseStable C n l)
    (hB : RaiseMonomial C n l) (hN : LowerRaise C n l) (i : I) {w : List I} (hw : w.length ≤ l)
    (hm : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ (a : ℕ) (η : I →₀ ℕ) (u : IntegrableModule.RootForm C n),
      η + Finsupp.single i a = LusztigFree.weight w ∧ u ∈ crystalLattice C n ∧
        u ∈ weightSpace C n η ∧ opE C n i u = 0 ∧
          mono C n w - Crystal.dividedPowerInt
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) (a : ℤ) u ∈
              (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  suffices H : ∀ (k : ℕ) (w : List I), LusztigFree.weight w i = k → w.length ≤ l →
      mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      ∃ (a : ℕ) (η : I →₀ ℕ) (u : IntegrableModule.RootForm C n),
        η + Finsupp.single i a = LusztigFree.weight w ∧ u ∈ crystalLattice C n ∧
          u ∈ weightSpace C n η ∧ opE C n i u = 0 ∧
            mono C n w - Crystal.dividedPowerInt
              (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
              (a : ℤ) u ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n from H _ w rfl hw hm
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hk hw hm
    by_cases he : kashiwaraE C n i (mono C n w) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
    · obtain ⟨u, hu, hE, hsub⟩ := hA.exists_sub_mem_X_smul_of_kashiwaraE_mem i
        (by rw [degree_weight]; exact hw) (mono_mem_latticePart C n w) he
      refine ⟨0, LusztigFree.weight w, u, by rw [Finsupp.single_zero, add_zero], hu.1, hu.2, hE,
        ?_⟩
      rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply]
      exact hsub
    · obtain hcon | ⟨w', hw'⟩ := hB i w hw
      · exact absurd hcon he
      have hm' : mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun hcon =>
        he (by have h := add_mem hw' hcon; rwa [sub_add_cancel] at h)
      have hi : 1 ≤ LusztigFree.weight w i := by
        by_contra hcon
        refine he ?_
        rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i (mono_mem_weightSpace C n w)
          (by omega)]
        exact zero_mem _
      have hcancel : LusztigFree.weight w - Finsupp.single i 1 + Finsupp.single i 1 =
          LusztigFree.weight w := Finsupp.sub_add_single_one_cancel (by omega)
      have hweight : LusztigFree.weight w' + Finsupp.single i 1 = LusztigFree.weight w := by
        by_contra hne
        refine he (mem_smul_crystalLattice_of_sub_mem C n (fun h => hne ?_)
          (kashiwaraE_mem_weightSpace_sub C n i (mono_mem_weightSpace C n w))
          (mono_mem_weightSpace C n w') hw')
        rw [← h, hcancel]
      have hlen : w'.length ≤ l := by
        have h := congrArg Finsupp.degree hweight
        rw [map_add, Finsupp.degree_single, degree_weight, degree_weight] at h
        omega
      have hk' : LusztigFree.weight w' i < k := by
        have h := DFunLike.congr_fun hweight i
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
        omega
      obtain ⟨a, η, u, hη, huL, huW, hE, hsub⟩ := ih _ hk' w' rfl hlen hm'
      have h0 : Crystal.dividedPowerInt
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) (a : ℤ) u ≠
            0 := by
        intro h0
        rw [h0, sub_zero] at hsub
        exact hm' hsub
      refine ⟨a + 1, η, u, by rw [Finsupp.single_add, ← add_assoc, hη, hweight], huL, huW, hE,
        ?_⟩
      have h1 := hN i w hw hm he
      have h2 := kashiwaraF_mem_X_smul C n i hw'
      have h3 := kashiwaraF_mem_X_smul C n i hsub
      rw [map_sub] at h2 h3
      rw [kashiwaraF_dividedPowerInt_of_ne_zero i huW hE h0] at h3
      have h4 := add_mem (add_mem (neg_mem h1) h2) h3
      have e : mono C n w - Crystal.dividedPowerInt
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
          ((a + 1 : ℕ) : ℤ) u =
          -(kashiwaraF C n i (kashiwaraE C n i (mono C n w)) - mono C n w) +
            (kashiwaraF C n i (kashiwaraE C n i (mono C n w)) - kashiwaraF C n i (mono C n w')) +
            (kashiwaraF C n i (mono C n w') - Crystal.dividedPowerInt
              (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
              ((a + 1 : ℕ) : ℤ) u) := by
        abel
      rw [e]
      exact h4

/-- Under the induction hypothesis at level `l`, a monomial `m_w`, `|w| ≤ l`, outside `q L(λ)`
is congruent modulo `q L(λ)` to `F_i^(a) u` for a vector `u` of `L(λ)` killed by `E_i`, of weight
`λ - η` with `η + a α_i = |w|`. -/
theorem LoopInv.exists_mono_sub_dividedPowerInt_mem {l : ℕ} (h : LoopInv C l) (n : I → ℕ) (i : I)
    {w : List I} (hw : w.length ≤ l)
    (hm : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ (a : ℕ) (η : I →₀ ℕ) (u : IntegrableModule.RootForm C n),
      η + Finsupp.single i a = LusztigFree.weight w ∧ u ∈ crystalLattice C n ∧
        u ∈ weightSpace C n η ∧ opE C n i u = 0 ∧
          mono C n w - Crystal.dividedPowerInt
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) (a : ℤ) u ∈
              (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
  IntegrableModule.RootForm.exists_mono_sub_dividedPowerInt_mem (h.raiseStable n) (h.raiseMonomial n)
    (h.lowerRaise n) i hw hm

/-! ### `ẽ_i f̃_i` on the monomials -/

/-- Under the statements **A**, **B**, **N** at level `l`: for a word `w` of length at most `l`
with `f̃_i m_w ∉ q L(λ)`, the vector `ẽ_i f̃_i m_w` is congruent to `m_w` modulo `q L(λ)`. -/
theorem kashiwaraE_kashiwaraF_mono_sub_mem {l : ℕ} (hA : RaiseStable C n l)
    (hB : RaiseMonomial C n l) (hN : LowerRaise C n l) (i : I) {w : List I} (hw : w.length ≤ l)
    (hm : kashiwaraF C n i (mono C n w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    kashiwaraE C n i (kashiwaraF C n i (mono C n w)) - mono C n w ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  have hm0 : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun h =>
    hm (kashiwaraF_mem_X_smul C n i h)
  obtain ⟨a, η, u, hη, -, huW, hE, hsub⟩ :=
    exists_mono_sub_dividedPowerInt_mem hA hB hN i hw hm0
  have hξ : (LusztigFree.weight w).degree ≤ l := by rw [degree_weight]; exact hw
  have hyW : Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) (a : ℤ) u ∈ weightSpace C n (LusztigFree.weight w) := by
    rw [dividedPowerInt_opF_apply, ← hη]
    exact dividedPower_theta_smul_mem_weightSpace C n i a huW
  have h0 : Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) (a : ℤ) u ≠ 0 := by
    intro h0
    rw [h0, sub_zero] at hsub
    exact hm0 hsub
  have h1 := hA.kashiwaraE_kashiwaraF_mem_X_smul i hξ hsub
    (sub_mem (mono_mem_weightSpace C n w) hyW)
  have h2 := kashiwaraF_mem_X_smul C n i hsub
  rw [map_sub, kashiwaraF_dividedPowerInt_of_ne_zero i huW hE h0] at h2
  rw [map_sub, map_sub, kashiwaraF_dividedPowerInt_of_ne_zero i huW hE h0] at h1
  have h00 : Crystal.dividedPowerInt
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
      ((a + 1 : ℕ) : ℤ) u ≠ 0 := by
    intro h00
    rw [h00, sub_zero] at h2
    exact hm h2
  rw [kashiwaraE_dividedPowerInt_succ_of_ne_zero i huW hE h00] at h1
  have h3 := sub_mem h1 hsub
  rwa [sub_sub_sub_cancel_right] at h3

/-- Under the induction hypothesis at level `l`: for a word `w` of length at most `l` with
`f̃_i m_w ∉ q L(λ)`, the vector `ẽ_i f̃_i m_w` is congruent to `m_w` modulo `q L(λ)`. -/
theorem LoopInv.kashiwaraE_kashiwaraF_mono {l : ℕ} (h : LoopInv C l) {n : I → ℕ} {w : List I}
    (hw : w.length ≤ l) (i : I)
    (hm : kashiwaraF C n i (mono C n w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    kashiwaraE C n i (kashiwaraF C n i (mono C n w)) - mono C n w ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
  kashiwaraE_kashiwaraF_mono_sub_mem (h.raiseStable n) (h.raiseMonomial n) (h.lowerRaise n) i hw
    hm

end IntegrableModule.RootForm

end QuantumGroup
