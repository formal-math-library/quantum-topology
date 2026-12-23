/-
Descent through the projections of the tensor product in Kashiwara's grand loop.
-/
import Canon.Lemmas.Crystal.Loop.TensorGraded
import Canon.Lemmas.Crystal.Loop.TensorStep
import Canon.Lemmas.Crystal.Loop.MonomialString
import Canon.Lemmas.Crystal.Loop.SelfDual
import Canon.Lemmas.Crystal.Loop.PurePower

/-!
# Descent through the projections `S`, `S'` and `p`

Consequences of the induction hypothesis `LoopInv C l` of Kashiwara's grand loop for the maps
`S : V(λ) ⊗ V(μ) → V(λ)` (`tensorProj`), `S' : V(λ) ⊗ V(μ) → V(μ)` (`tensorProjRight`),
`Φ : V(λ + μ) → V(λ) ⊗ V(μ)` (`tensorMap`) and `p = S ∘ Φ : V(λ + μ) → V(λ)` (`weightProj`).

## Main results

* `LoopInv.tensorProj_tensorKashiwaraF`: `S f̃_i ≡ f̃_i S` modulo `q L(λ)` on the part of
  `L(λ) ⊗ L(μ)` of height at most `l`.
* `LoopInv.weightProj_mono`, `LoopInv.weightProj_mem`, `LoopInv.exists_weightProj_eq` (**P**):
  `p (m_w) ≡ m_w` modulo `q L(λ)` for `|w| ≤ l + 1`, and `p` maps the part of `L(λ + μ)` of
  weight `λ + μ - ξ`, `|ξ| ≤ l + 1`, onto the part of `L(λ)` of weight `λ - ξ`.
* `LoopInv.mem_smul_of_tensorMap_mem` (**Inj**): a vector of weight `λ + μ - ξ`, `|ξ| ≤ l`, whose
  image under `Φ` lies in `q (L(λ) ⊗ L(μ))` lies in `q L(λ + μ)`.
* `LoopInv.smul_tensorProj_tensorKashiwaraE_sub`, `tensorProj_tensorKashiwaraE_vector_tmul`: the
  map `S` and `ẽ_i` on the vectors `x ⊗ v_μ` and `v_λ ⊗ y`.
* `LoopInv.tensorProjRight_tensorMap_mem`: `S' Φ` maps the part of `L(λ + μ)` of weight
  `λ + μ - ξ` into `q ^ (ξ, λ) L(μ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise TensorProduct

variable {I : Type*} {C : CartanDatum I}

variable {l : ℕ} {n m : I → ℕ}

/-! ### Preliminaries -/

/-- The vectors of weight `λ + μ - ξ` are the sums of vectors of weights `(λ - ξ', μ - ξ'')` with
`ξ' + ξ'' = ξ`. -/
theorem tensorTotalWeightSpace_eq_iSup (ξ : I →₀ ℕ) :
    tensorTotalWeightSpace C n m ξ = ⨆ p ∈ totalWeights ξ, tensorWeightSpace C n m p.1 p.2 := by
  apply le_antisymm
  · exact iSup_le fun ξ' => iSup_le fun ξ'' => iSup_le fun hξ =>
      le_iSup₂_of_le (ξ', ξ'') hξ le_rfl
  · exact iSup₂_le fun p hp => tensorWeightSpace_le_tensorTotalWeightSpace hp

/-- The part of `L(λ) ⊗ L(μ)` with weights of sum `ξ` consists of vectors of weight
`λ + μ - ξ`. -/
theorem mem_tensorTotalWeightSpace_of_mem_tensorLatticeOn {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLatticeOn C n m (totalWeights ξ)) : z ∈ tensorTotalWeightSpace C n m ξ := by
  rw [tensorTotalWeightSpace_eq_iSup]
  exact mem_iSup_tensorWeightSpace_of_mem hz

/-- `K_i v_λ = q_i ^ (n i) v_λ`, with the scalar written as a power of the unit `q_i`. -/
theorem opK_vector_units (n : I → ℕ) (i : I) :
    opK C n i (vector C n) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (n i : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • vector C n := by
  rw [opK_vector, X_pow_mul_eq_val_zpow]

/-! ### The projection `S` and `f̃_i` -/

/-- `S (f̃_i (x ⊗ v_μ)) ≡ f̃_i x` modulo `q L(λ)` for `x` in the part of `L(λ)` made of complete
`i`-strings. -/
theorem tensorProj_tensorKashiwaraF_tmul_vector_sub_mem (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n)) :
    tensorProj C n m (tensorKashiwaraF C n m i (x ⊗ₜ[RatFunc ℚ] vector C m)) -
      kashiwaraF C n i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  have key := Crystal.map_mem_of_mem_span
    (tensorProj C n m ∘ₗ tensorKashiwaraF C n m i ∘ₗ
      (TensorProduct.mk (RatFunc ℚ) (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)).flip
        (vector C m) - kashiwaraF C n i)
    (L' := (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ?_ hx
  · simpa using key
  rintro _ ⟨u, k, a, hEu, hKu, hL, rfl⟩
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  have hu : u ∈ crystalLattice C n := by
    have := hL 0
    rwa [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply] at this
  have hrule := tensorKashiwaraF_tmul_sub_mem C n m i hu hEu hKu (vector_mem_crystalLattice C m)
    (opE_vector C m i) (opK_vector_units m i) a 0
  rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply] at hrule
  have hS := tensorProj_mem_smul_crystalLattice C n m hrule
  rw [map_sub] at hS
  rcases Nat.lt_or_ge a k with hak | hak
  · rw [if_pos (by omega), tensorProj_tmul, counit_vector, one_smul] at hS
    have e : kashiwaraF C n i (Crystal.dividedPowerInt
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) a u) =
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) ((a + 1 : ℕ) : ℤ) u := by
      rw [Nat.cast_succ]
      rw [← IntegrableModule.RootForm.lowerTilde_eq C n i]
      exact Crystal.lowerTilde_dividedPower (isSl2 C n i) hak.le hEu hKu
    rw [e]
    exact hS
  · rw [if_neg (by omega), tensorProj_tmul] at hS
    have e0 : counit C m (Crystal.dividedPowerInt
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C m i)
        ((0 + 1 : ℕ) : ℤ) (vector C m)) = 0 := by
      rw [zero_add, Nat.cast_one, Crystal.dividedPowerInt_one, opF_apply, counit_theta_smul]
    rw [e0, zero_smul, sub_zero] at hS
    have e : kashiwaraF C n i (Crystal.dividedPowerInt
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) a u) = 0 := by
      rcases Nat.eq_or_lt_of_le hak with rfl | hlt
      · have e1 : kashiwaraF C n i (Crystal.dividedPowerInt
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) k u) =
            Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (opF C n i) ((k + 1 : ℕ) : ℤ) u := by
          rw [Nat.cast_succ]
          rw [← IntegrableModule.RootForm.lowerTilde_eq C n i]
          exact Crystal.lowerTilde_dividedPower (isSl2 C n i) le_rfl hEu hKu
        rw [e1, (isSl2 C n i).dividedPowerInt_eq_zero_of_lt hEu hKu (Nat.lt_succ_self k)]
      · rw [(isSl2 C n i).dividedPowerInt_eq_zero_of_lt hEu hKu hlt, map_zero]
    rw [e, sub_zero]
    exact hS

/-- **The projection `S` and `f̃_i`.**  Under the induction hypothesis at height `l`, modulo
`q L(λ)` the map `S : V(λ) ⊗ V(μ) → V(λ)` commutes with `f̃_i` on the part of `L(λ) ⊗ L(μ)` of
weight `λ + μ - ξ`, `|ξ| ≤ l`. -/
theorem LoopInv.tensorProj_tensorKashiwaraF (h : LoopInv C l) (i : I) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l) {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLatticeOn C n m (totalWeights ξ)) :
    tensorProj C n m (tensorKashiwaraF C n m i z) - kashiwaraF C n i (tensorProj C n m z) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  have key := Crystal.map_mem_of_mem_span
    (tensorProj C n m ∘ₗ tensorKashiwaraF C n m i - kashiwaraF C n i ∘ₗ tensorProj C n m)
    (L' := (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ?_
    (mem_span_mono_tmul_mono C n m (tensorLatticeOn_le _ hz)
      (mem_tensorTotalWeightSpace_of_mem_tensorLatticeOn hz))
  · simpa using key
  rintro _ ⟨w₁, w₂, hww, rfl⟩
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  have hlen : w₁.length + w₂.length ≤ l := by
    rw [← degree_weight, ← degree_weight (w := w₂), ← map_add, hww]
    exact hξ
  have hAn : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C n, x ∈ weightSpace C n ξ →
      kashiwaraE C n i x ∈ crystalLattice C n := fun ξ hξ x hx hxW => h.stable n ξ hξ i x hx hxW
  have hAm : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C m, x ∈ weightSpace C m ξ →
      kashiwaraE C m i x ∈ crystalLattice C m := fun ξ hξ x hx hxW => h.stable m ξ hξ i x hx hxW
  cases w₂ with
  | nil =>
    rw [mono_nil, tensorProj_tmul, counit_vector, one_smul]
    exact tensorProj_tensorKashiwaraF_tmul_vector_sub_mem i
      (mem_stringPart_crystalLattice C n i hAn (by rw [degree_weight]; omega)
        (mono_mem_crystalLattice C n w₁) (mono_mem_weightSpace C n w₁))
  | cons a w₂ =>
    rw [tensorProj_tmul, mono_cons C m a w₂, counit_kashiwaraF, zero_smul, map_zero, sub_zero,
      ← mono_cons C m a w₂]
    rcases tensorKashiwaraF_mono_tmul_mono C n m i hAn hAm
      (fun w hw hm => h.exists_mono_sub_dividedPowerInt_mem n i hw hm)
      (fun w hw hm => h.exists_mono_sub_dividedPowerInt_mem m i hw hm)
      (w₁ := w₁) (w₂ := a :: w₂) (by omega) (by omega) with h1 | h1
    · have hS := tensorProj_mem_smul_crystalLattice C n m h1
      rwa [map_sub, tensorProj_tmul, mono_cons C m a w₂, counit_kashiwaraF, zero_smul,
        sub_zero] at hS
    · have hS := tensorProj_mem_smul_crystalLattice C n m h1
      rwa [map_sub, tensorProj_tmul, mono_cons C m i (a :: w₂), counit_kashiwaraF, zero_smul,
        sub_zero] at hS

/-! ### The projection `p` on the lattices -/

/-- **P, on monomials.**  Under the induction hypothesis at height `l`, the projection
`p : V(λ + μ) → V(λ)` maps the monomial `m_w` to the monomial `m_w` modulo `q L(λ)`, for
`|w| ≤ l + 1`. -/
theorem LoopInv.weightProj_mono (h : LoopInv C l) {w : List I} (hw : w.length ≤ l + 1) :
    weightProj C n m (mono C (n + m) w) - mono C n w ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  induction w with
  | nil =>
    rw [mono_nil, mono_nil, weightProj_vector, sub_self]
    exact zero_mem _
  | cons i w ih =>
    rw [List.length_cons] at hw
    have hwl : (LusztigFree.weight w).degree ≤ l := by
      rw [degree_weight]
      omega
    have h4 := h.tensorProj_tensorKashiwaraF (n := n) (m := m) i hwl
      (h.tensorMap_mem (hwl.trans (Nat.le_succ l))
        (mono_mem_crystalLattice C (n + m) w) (mono_mem_weightSpace C (n + m) w))
    have h5 := kashiwaraF_mem_X_smul C n i (ih (by omega))
    rw [map_sub] at h5
    rw [mono_cons, mono_cons, weightProj_apply, tensorMap_kashiwaraF]
    have := add_mem h4 h5
    rwa [← weightProj_apply, sub_add_sub_cancel] at this

/-- **P.**  Under the induction hypothesis at height `l`, the projection `p : V(λ + μ) → V(λ)`
maps the part of `L(λ + μ)` of weight `λ + μ - ξ`, `|ξ| ≤ l + 1`, into `L(λ)`. -/
theorem LoopInv.weightProj_mem (h : LoopInv C l) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l + 1)
    {y : IntegrableModule.RootForm C (n + m)} (hy : y ∈ crystalLattice C (n + m))
    (hyξ : y ∈ weightSpace C (n + m) ξ) : weightProj C n m y ∈ crystalLattice C n := by
  have hy' : y ∈ latticePart C (n + m) ξ := ⟨hy, hyξ⟩
  rw [latticePart_eq_span] at hy'
  refine Crystal.map_mem_of_mem_span (weightProj C n m) ?_ hy'
  rintro _ ⟨w, hw, rfl⟩
  have hw' : LusztigFree.weight w = ξ := hw
  have h1 := Crystal.X_smul_le _ (h.weightProj_mono (n := n) (m := m) (w := w)
    (by rw [← degree_weight, hw']; exact hξ))
  have := add_mem h1 (mono_mem_crystalLattice C n w)
  rwa [sub_add_cancel] at this

/-- **P, surjectivity.**  Under the induction hypothesis at height `l`, the projection
`p : V(λ + μ) → V(λ)` maps the part of `L(λ + μ)` of weight `λ + μ - ξ`, `|ξ| ≤ l + 1`, onto the
part of `L(λ)` of weight `λ - ξ`. -/
theorem LoopInv.exists_weightProj_eq (h : LoopInv C l) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l + 1)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) (hxξ : x ∈ weightSpace C n ξ) :
    ∃ y ∈ crystalLattice C (n + m), y ∈ weightSpace C (n + m) ξ ∧ weightProj C n m y = x := by
  have hle : latticePart C n ξ ≤
      (latticePart C (n + m) ξ).map ((weightProj C n m).restrictScalars Crystal.regularAtZero) := by
    refine Crystal.le_of_le_sup_X_smul (latticePart_fg C n ξ) ?_
    rw [latticePart_eq_span C n ξ]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : LusztigFree.weight w = ξ := hw
    have h1 := h.weightProj_mono (n := n) (m := m) (w := w)
      (by rw [← degree_weight, hw']; exact hξ)
    have hW : weightProj C n m (mono C (n + m) w) - mono C n w ∈ weightSpace C n ξ := by
      rw [← hw']
      exact sub_mem (weightProj_mem_weightSpace C n m (mono_mem_weightSpace C (n + m) w))
        (mono_mem_weightSpace C n w)
    have h2 := mem_X_smul_latticePart C n h1 hW
    rw [← latticePart_eq_span C n ξ]
    have e : mono C n w = weightProj C n m (mono C (n + m) w) -
        (weightProj C n m (mono C (n + m) w) - mono C n w) := by abel
    rw [SetLike.mem_coe, e]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right h2)
    refine ⟨mono C (n + m) w, ?_, rfl⟩
    rw [← hw']
    exact mono_mem_latticePart C (n + m) w
  obtain ⟨y, hy, rfl⟩ := hle (show x ∈ latticePart C n ξ from ⟨hx, hxξ⟩)
  exact ⟨y, hy.1, hy.2, rfl⟩

/-! ### Injectivity of `Φ` modulo `q` -/

/-- **Inj.**  Under the induction hypothesis at height `l`, a vector of `L(λ + μ)` of weight
`λ + μ - ξ`, `|ξ| ≤ l`, whose image under `Φ` lies in `q (L(λ) ⊗ L(μ))` lies in
`q L(λ + μ)`. -/
theorem LoopInv.mem_smul_of_tensorMap_mem (h : LoopInv C l) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l)
    {z : IntegrableModule.RootForm C (n + m)} (_hz : z ∈ crystalLattice C (n + m))
    (hzξ : z ∈ weightSpace C (n + m) ξ)
    (hΦ : tensorMap C n m z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) :
    z ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + m) := by
  rw [Crystal.mem_X_smul_iff] at hΦ ⊢
  refine h.mem_of_form_mem hξ (Submodule.smul_mem _ _ hzξ) fun y hy hyξ => ?_
  rw [← productForm_tensorMap, map_smul]
  exact h.productForm_mem (S := totalWeights ξ)
    (fun p hp => ⟨(degree_le_of_mem_totalWeights hp).1.trans hξ,
      (degree_le_of_mem_totalWeights hp).2.trans hξ⟩) hΦ
    (h.tensorMap_mem (hξ.trans (Nat.le_succ l)) hy hyξ)

/-! ### The projection `S` and `ẽ_i` -/

/-- **The projection `S` and `ẽ_i` on `x ⊗ v_μ`.**  Under the induction hypothesis at height
`l`, let `x` be a vector of weight `λ - ξ`, `|ξ| ≤ l + 1`, and `a` a scalar such that `a • x` and
`a • ẽ_i x` lie in `L(λ)`.  Then `a • (S (ẽ_i (x ⊗ v_μ)) - ẽ_i x)` lies in `q L(λ)`. -/
theorem LoopInv.smul_tensorProj_tensorKashiwaraE_sub (h : LoopInv C l) (i : I) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l + 1) {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n ξ)
    (a : RatFunc ℚ) (hax : a • x ∈ crystalLattice C n)
    (hae : a • kashiwaraE C n i x ∈ crystalLattice C n) :
    a • (tensorProj C n m (tensorKashiwaraE C n m i (x ⊗ₜ[RatFunc ℚ] vector C m)) -
      kashiwaraE C n i x) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨u, hu⟩ := exists_isString C n i hx
  have hterm : ∀ k : ℕ, tensorProj C n m (tensorKashiwaraE C n m i
      (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) k (a • u k) ⊗ₜ[RatFunc ℚ] vector C m)) -
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) ((k : ℤ) - 1) (a • u k) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    intro k
    by_cases h0 : u k = 0
    · rw [h0, smul_zero, map_zero, map_zero, TensorProduct.zero_tmul, map_zero, map_zero,
        sub_zero]
      exact zero_mem _
    obtain ⟨-, mk, hkm, hK⟩ := hu.torus k h0
    have hK' : opK C n i (a • u k) =
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (mk : ℤ) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) • a • u k := by
      rw [map_smul, hK, smul_comm]
    have hE' : opE C n i (a • u k) = 0 := by rw [map_smul, hu.raise_eq_zero k, smul_zero]
    have hrule := tensorKashiwaraE_tmul_sub_mem C n m i (h.smul_string_mem hξ hu a hax hae k)
      hE' hK' (vector_mem_crystalLattice C m) (opE_vector C m i) (opK_vector_units m i) hkm
      (Nat.zero_le (m i))
    rw [if_pos (by omega), Nat.cast_zero, Crystal.dividedPowerInt_zero,
      Module.End.one_apply] at hrule
    have hS := tensorProj_mem_smul_crystalLattice C n m hrule
    rwa [map_sub, tensorProj_tmul, counit_vector, one_smul] at hS
  have e : a • (tensorProj C n m (tensorKashiwaraE C n m i (x ⊗ₜ[RatFunc ℚ] vector C m)) -
      kashiwaraE C n i x) = ∑ k ∈ Finset.range (ξ i + 1),
      (tensorProj C n m (tensorKashiwaraE C n m i
        (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) k (a • u k) ⊗ₜ[RatFunc ℚ] vector C m)) -
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) ((k : ℤ) - 1) (a • u k)) := by
    rw [Finset.sum_sub_distrib, smul_sub]
    congr 1
    · conv_lhs => rw [hu.sum_eq]
      rw [TensorProduct.sum_tmul, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    · rw [hu.kashiwaraE_eq, Finset.sum_range_succ', Finset.smul_sum, Nat.cast_zero, zero_sub,
        Crystal.dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      congr 3
      push_cast
      ring
  rw [e]
  exact Submodule.sum_mem _ fun k _ => hterm k

/-! ### The projection `S'` -/

/-- The coefficient of `v_λ` in `K_i x` is `q_i ^ (n i)` times that in `x`. -/
theorem counit_opK (i : I) (x : IntegrableModule.RootForm C n) :
    counit C n (opK C n i x) = (RatFunc.X : RatFunc ℚ) ^ (C.d i * n i) * counit C n x := by
  refine LinearMap.congr_fun (ext_weightSpace C n (f := counit C n ∘ₗ opK C n i)
    (g := ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) • counit C n) fun ν x hx => ?_) x
  rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hν : ν = 0
  · subst hν
    rw [eq_counit_smul_vector_of_mem_weightSpace hx, map_smul, opK_vector, map_smul, map_smul,
      map_smul, counit_vector, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_comm]
  · rw [opK_of_mem_weightSpace C n i hx, map_smul, counit_eq_zero_of_mem_weightSpace C n hν hx,
      smul_zero, mul_zero]

/-- `S' (F_i z) = q_i ^ (n i) F_i (S' z)` for the action of `F_i` on `V(λ) ⊗ V(μ)`. -/
theorem tensorProjRight_tensorF (i : I)
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorProjRight C n m (tensorF C n m i z) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) • opF C m i (tensorProjRight C n m z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [tensorF_tmul, map_add, tensorProjRight_tmul, tensorProjRight_tmul, tensorProjRight_tmul,
      opF_apply C n, counit_theta_smul, zero_smul, zero_add, counit_opK, map_smul, mul_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]

/-- `S' (Φ (P • v)) = q ^ (|P|, λ) P • v_μ`: the projection `S'` of the image of `P • v` under
`Φ` is the twist of `P • v_μ` by the weight of `P`. -/
theorem tensorProjRight_tensorMap_smul_vector (P : LusztigAlgebraB C) :
    tensorProjRight C n m (tensorMap C n m (P • vector C (n + m))) =
      weightTwist C n m (P • vector C m) := by
  induction P using induction_theta C with
  | h1 =>
    rw [one_smul, one_smul, tensorMap_vector, tensorProjRight_tmul, counit_vector, one_smul,
      weightTwist_vector]
  | hθ i Q ih =>
    rw [mul_smul, mul_smul, ← opF_apply, ← opF_apply, tensorMap_opF, tensorProjRight_tensorF, ih,
      weightTwist_opF]
  | hadd Q R hQ hR => rw [add_smul, add_smul, map_add, map_add, map_add, hQ, hR]
  | hsmul a Q hQ =>
    rw [smul_assoc, smul_assoc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, hQ]

/-- **The projection `S'`.**  Under the induction hypothesis at height `l`, the map `S' Φ` sends
the part of `L(λ + μ)` of weight `λ + μ - ξ`, `|ξ| ≤ l + 1`, into `q ^ (ξ, λ) L(μ)`, where
`(ξ, λ) = ∑ j, ξ_j d_j n_j`. -/
theorem LoopInv.tensorProjRight_tensorMap_mem (h : LoopInv C l) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l + 1) {y : IntegrableModule.RootForm C (n + m)}
    (hy : y ∈ crystalLattice C (n + m)) (hyξ : y ∈ weightSpace C (n + m) ξ) :
    ∃ y' ∈ crystalLattice C m, tensorProjRight C n m (tensorMap C n m y) =
      (RatFunc.X : RatFunc ℚ) ^ (ξ.sum fun j k => k * (C.d j * n j)) • y' := by
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_weightSpace C (n + m) hyξ
  refine ⟨P • vector C m, ?_, ?_⟩
  · have hy' : P • vector C (m + n) ∈ crystalLattice C (m + n) := by
      rw [add_comm m n]
      exact hy
    have := h.weightProj_mem (n := m) (m := n) hξ hy' (smul_vector_mem_weightSpace C (m + n) hP)
    rwa [weightProj_smul_vector] at this
  · rw [tensorProjRight_tensorMap_smul_vector,
      weightTwist_of_mem C n m (smul_vector_mem_weightSpace C m hP)]
    congr 2
    refine Finsupp.sum_congr fun j _ => ?_
    rw [mul_comm]

/-- **The projection `S` and `ẽ_i` on `v_λ ⊗ y`.**  For `y` in the part of `L(μ)` of weight
`μ - ξ` with `|ξ| ≥ 2`, the vector `S (ẽ_i (v_λ ⊗ y))` lies in `q L(λ)`. -/
theorem tensorProj_tensorKashiwaraE_vector_tmul (i : I) {ξ : I →₀ ℕ} (hξ : 2 ≤ ξ.degree)
    {y : IntegrableModule.RootForm C m} (hy : y ∈ crystalLattice C m) (hyξ : y ∈ weightSpace C m ξ) :
    tensorProj C n m (tensorKashiwaraE C n m i (vector C n ⊗ₜ[RatFunc ℚ] y)) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  classical
  by_cases hpp : ξ = Finsupp.single i (ξ i)
  · -- `ξ` is a multiple of `α_i`: `y` is a multiple of `F_i^(c) v_μ`
    have hc : 2 ≤ ξ i := by
      rw [hpp, Finsupp.degree_single] at hξ
      exact hξ
    have hy' : y ∈ latticePart C m (Finsupp.single i (ξ i)) := by
      rw [← hpp]
      exact ⟨hy, hyξ⟩
    have key := Crystal.map_mem_of_mem_span
      (tensorProj C n m ∘ₗ tensorKashiwaraE C n m i ∘ₗ
        TensorProduct.mk (RatFunc ℚ) (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m) (vector C n))
      (L' := (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ?_
      (latticePart_single_le_span C m i (ξ i) hy')
    · simpa using key
    rintro _ rfl
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
    rw [mono_replicate, kashiwaraF_pow_vector]
    rcases Nat.lt_or_ge (m i) (ξ i) with hlt | hge
    · rw [dividedPower_theta_smul_vector_eq_zero C m i hlt, TensorProduct.tmul_zero, map_zero,
        map_zero]
      exact zero_mem _
    · have hrule := tensorKashiwaraE_tmul_sub_mem C n m i (vector_mem_crystalLattice C n)
        (opE_vector C n i) (opK_vector_units n i) (vector_mem_crystalLattice C m)
        (opE_vector C m i) (opK_vector_units m i) (Nat.zero_le (n i)) hge
      rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply,
        dividedPowerInt_opF_apply] at hrule
      have hS := tensorProj_mem_smul_crystalLattice C n m hrule
      rw [map_sub] at hS
      have e0 : tensorProj C n m (if 0 + ξ i ≤ n i then
          Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (opF C n i) (0 - 1) (vector C n) ⊗ₜ[RatFunc ℚ]
            (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (LusztigAlgebraB.theta C i) (ξ i) • vector C m)
          else vector C n ⊗ₜ[RatFunc ℚ]
            Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (opF C m i) ((ξ i : ℤ) - 1) (vector C m)) = 0 := by
        split_ifs
        · rw [Crystal.dividedPowerInt_of_neg _ _ (by norm_num : (0 : ℤ) - 1 < 0),
            LinearMap.zero_apply, TensorProduct.zero_tmul, map_zero]
        · obtain ⟨c, hc'⟩ : ∃ c : ℕ, ξ i = c + 1 := ⟨ξ i - 1, by omega⟩
          have e1 : ((ξ i : ℤ) - 1) = (c : ℤ) := by
            rw [hc']
            push_cast
            ring
          rw [e1, tensorProj_tmul, dividedPowerInt_opF_apply,
            counit_eq_zero_of_mem_weightSpace C m (ν := 0 + Finsupp.single i c) ?_
              (dividedPower_theta_smul_mem_weightSpace C m i c (vector_mem_weightSpace C m)),
            zero_smul]
          rw [zero_add]
          intro h0
          have := congrArg (fun f : I →₀ ℕ => f i) h0
          simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at this
          omega
      rwa [e0, sub_zero] at hS
  · -- another letter occurs in `ξ`: the vector is zero
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ ξ j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hpp
      ext k
      by_cases hk : k = i
      · rw [hk, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hk, hcon k hk]
    suffices h0 : tensorProj C n m (tensorKashiwaraE C n m i (vector C n ⊗ₜ[RatFunc ℚ] y)) = 0 by
      rw [h0]
      exact zero_mem _
    obtain ⟨u, hu⟩ := exists_isString C m i hyξ
    rw [hu.sum_eq, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h0 : u k = 0
    · rw [h0, map_zero, TensorProduct.tmul_zero, map_zero, map_zero]
    obtain ⟨-, mk, -, hK⟩ := hu.torus k h0
    have hmem := (isHeadPair C n m i (opE_vector C n i) (opK_vector_units n i)
      (hu.raise_eq_zero k) hK).raiseTilde_mem (Crystal.tmul_mem_tensorStringLattice _
        (opF C n i) (opF C m i) (vector C n) (u k) 0 k)
    rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply] at hmem
    have key := Crystal.map_mem_of_mem_span (tensorProj C n m) (L' := ⊥) ?_ hmem
    · exact (Submodule.mem_bot _).mp key
    rintro _ ⟨p, rfl⟩
    rw [Submodule.mem_bot]
    beta_reduce
    rw [tensorProj_tmul, dividedPowerInt_opF_apply,
      counit_eq_zero_of_mem_weightSpace C m (ν := ξ - Finsupp.single i k + Finsupp.single i p.2)
        ?_ (dividedPower_theta_smul_mem_weightSpace C m i p.2 (hu.mem_weightSpace k)), zero_smul]
    intro h0
    have := congrArg (fun f : I →₀ ℕ => f j) h0
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji,
      Finsupp.zero_apply] at this
    omega

end IntegrableModule.RootForm

end QuantumGroup
