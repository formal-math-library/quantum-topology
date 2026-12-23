/-
The lattice `L(λ) ⊗ L(μ)` of a tensor product of integrable highest weight modules.
-/
import Canon.Lemmas.Crystal.Loop.ProductForm
import Canon.Lemmas.Crystal.Loop.Ladder
import Canon.Lemmas.Crystal.Loop.Lattice
import Canon.Lemmas.Crystal.Sl2Tensor
import Mathlib.Data.Finsupp.Antidiagonal

/-!
# Strings, weights and the lattice of `V(λ) ⊗ V(μ)`

Let `W = V(λ) ⊗ V(μ)` be the tensor product of two integrable highest weight modules of the
quantum group of a Cartan datum, with the operators `tensorE`, `tensorF`, `tensorK` of Kashiwara's
comultiplication.

* `tensor_isSl2`: for every `i` these operators make `W` an integrable module of quantum `sl₂`.
* `tensorKashiwaraE`, `tensorKashiwaraF`: Kashiwara's operators `ẽ_i`, `f̃_i` of `W`; the map
  `Φ : V(λ + μ) → W` commutes with them (`tensorMap_kashiwaraE`, `tensorMap_kashiwaraF`).
* `tensorWeightSpace C n m ξ' ξ''`: the span of the `x ⊗ y` with `x` of weight `λ - ξ'` and `y`
  of weight `μ - ξ''`.
* `tensorLattice C n m`: the lattice `L(λ) ⊗ L(μ)`, the `A₀`-span of the `x ⊗ y` with
  `x ∈ L(λ)` and `y ∈ L(μ)`; the map `S : W → V(λ)` maps it into `L(λ)`.
* `tensorLatticeAt C n m ξ' ξ''`: the part of `L(λ) ⊗ L(μ)` of weight `(λ - ξ', μ - ξ'')`.
* `tensorKashiwaraF_tmul_sub_mem`, `tensorKashiwaraE_tmul_sub_mem`: Kashiwara's tensor product
  rule modulo `q (L(λ) ⊗ L(μ))`, for the vectors `F_i^(a) u ⊗ F_i^(b) w` with `u ∈ L(λ)` and
  `w ∈ L(μ)` killed by `E_i`.
* `tensorKashiwaraF_mem_tensorTotalWeightSpace`, `tensorKashiwaraE_mem_tensorTotalWeightSpace`:
  `f̃_i` and `ẽ_i` shift the weight `λ + μ - ξ` of `W` by `∓ α_i`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct Pointwise

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-!
## Kashiwara's operators on the tensor product
-/

/-- For every `i`, the operators `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `F_i ⊗ 1 + K_i ⊗ F_i`, `K_i ⊗ K_i`
make `V(λ) ⊗ V(μ)` an integrable module of quantum `sl₂` at the parameter `q_i = q ^ d i`. -/
theorem tensor_isSl2 (i : I) :
    Crystal.IsSl2 (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (tensorE C n m i) (tensorF C n m i) (tensorK C n m i) :=
  (isSl2 C n i).tensor (isSl2 C m i) (opKInv_opK C m i) (opK_opKInv C m i)

/-- Kashiwara's operator `f̃_i` of `V(λ) ⊗ V(μ)`: the shift by `1` along the `i`-strings. -/
noncomputable def tensorKashiwaraF (i : I) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Crystal.lowerTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (tensorE C n m i) (tensorF C n m i) (tensorK C n m i)

/-- Kashiwara's operator `ẽ_i` of `V(λ) ⊗ V(μ)`: the shift by `-1` along the `i`-strings. -/
noncomputable def tensorKashiwaraE (i : I) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Crystal.raiseTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (tensorE C n m i) (tensorF C n m i) (tensorK C n m i)

/-- `Φ` commutes with `f̃_i`. -/
theorem tensorMap_kashiwaraF (i : I) (x : IntegrableModule.RootForm C (n + m)) :
    tensorMap C n m (kashiwaraF C (n + m) i x) = tensorKashiwaraF C n m i (tensorMap C n m x) := by
  rw [IntegrableModule.RootForm.kashiwaraF_eq]
  exact (isSl2 C (n + m) i).map_stringShift (tensor_isSl2 C n m i) (tensorMap C n m)
    (tensorMap_opE C n m i) (tensorMap_opF C n m i) (tensorMap_opK C n m i) 1 x

/-- `Φ` commutes with `ẽ_i`. -/
theorem tensorMap_kashiwaraE (i : I) (x : IntegrableModule.RootForm C (n + m)) :
    tensorMap C n m (kashiwaraE C (n + m) i x) = tensorKashiwaraE C n m i (tensorMap C n m x) := by
  rw [IntegrableModule.RootForm.kashiwaraE_eq]
  exact (isSl2 C (n + m) i).map_stringShift (tensor_isSl2 C n m i) (tensorMap C n m)
    (tensorMap_opE C n m i) (tensorMap_opF C n m i) (tensorMap_opK C n m i) (-1) x

/-!
## The lattice `L(λ) ⊗ L(μ)`
-/

/-- The lattice `L(λ) ⊗ L(μ)` of `V(λ) ⊗ V(μ)`: the `A₀`-span of the vectors `x ⊗ y` with
`x ∈ L(λ)` and `y ∈ L(μ)`. -/
noncomputable def tensorLattice :
    Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Submodule.span Crystal.regularAtZero
    (Set.image2 (fun x y => x ⊗ₜ[RatFunc ℚ] y) (crystalLattice C n) (crystalLattice C m))

variable {C n m}

/-- `x ⊗ y` lies in `L(λ) ⊗ L(μ)` for `x ∈ L(λ)` and `y ∈ L(μ)`. -/
theorem tmul_mem_tensorLattice {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m}
    (hx : x ∈ crystalLattice C n) (hy : y ∈ crystalLattice C m) :
    x ⊗ₜ[RatFunc ℚ] y ∈ tensorLattice C n m :=
  Submodule.subset_span (Set.mem_image2_of_mem hx hy)

/-- `x ⊗ y` lies in `q (L(λ) ⊗ L(μ))` for `x ∈ q L(λ)` and `y ∈ L(μ)`. -/
theorem tmul_mem_smul_tensorLattice_left {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) (hy : y ∈ crystalLattice C m) :
    x ⊗ₜ[RatFunc ℚ] y ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  obtain ⟨x', hx', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [← TensorProduct.smul_tmul']
  exact Submodule.smul_mem_pointwise_smul _ _ _ (tmul_mem_tensorLattice hx' hy)

/-- `x ⊗ y` lies in `q (L(λ) ⊗ L(μ))` for `x ∈ L(λ)` and `y ∈ q L(μ)`. -/
theorem tmul_mem_smul_tensorLattice_right {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m}
    (hx : x ∈ crystalLattice C n) (hy : y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m) :
    x ⊗ₜ[RatFunc ℚ] y ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  obtain ⟨y', hy', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  rw [TensorProduct.tmul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (tmul_mem_tensorLattice hx hy')

variable (C n m)

/-- `L(λ) ⊗ L(μ)` is spanned over `A₀` by the tensors of two monomials
`f̃_{i₁} ⋯ f̃_{iᵣ} v_λ ⊗ f̃_{j₁} ⋯ f̃_{jₛ} v_μ`. -/
theorem tensorLattice_eq_span_monomial :
    tensorLattice C n m = Submodule.span Crystal.regularAtZero
      (Set.range fun p : List I × List I =>
        (p.1.map (kashiwaraF C n)).prod (vector C n) ⊗ₜ[RatFunc ℚ]
          (p.2.map (kashiwaraF C m)).prod (vector C m)) := by
  apply le_antisymm
  · have key : ∀ x ∈ crystalLattice C n, ∀ y ∈ crystalLattice C m,
        x ⊗ₜ[RatFunc ℚ] y ∈ Submodule.span Crystal.regularAtZero
          (Set.range fun p : List I × List I =>
            (p.1.map (kashiwaraF C n)).prod (vector C n) ⊗ₜ[RatFunc ℚ]
              (p.2.map (kashiwaraF C m)).prod (vector C m)) := by
      intro x hx y hy
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨l', rfl⟩ := hy
          exact Submodule.subset_span ⟨(l, l'), rfl⟩
        | zero =>
          rw [TensorProduct.tmul_zero]
          exact zero_mem _
        | add y y' _ _ hy hy' =>
          rw [TensorProduct.tmul_add]
          exact add_mem hy hy'
        | smul a y _ hy =>
          rw [Subalgebra.smul_def, TensorProduct.tmul_smul, ← Subalgebra.smul_def]
          exact Submodule.smul_mem _ a hy
      | zero =>
        rw [TensorProduct.zero_tmul]
        exact zero_mem _
      | add x x' _ _ hx hx' =>
        rw [TensorProduct.add_tmul]
        exact add_mem hx hx'
      | smul a x _ hx =>
        rw [Subalgebra.smul_def, ← TensorProduct.smul_tmul', ← Subalgebra.smul_def]
        exact Submodule.smul_mem _ a hx
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact key x hx y hy
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact tmul_mem_tensorLattice (monomial_mem_crystalLattice C n p.1)
      (monomial_mem_crystalLattice C m p.2)

/-- The map `S : V(λ) ⊗ V(μ) → V(λ)` maps `L(λ) ⊗ L(μ)` into `L(λ)`. -/
theorem tensorProj_mem_crystalLattice
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLattice C n m) : tensorProj C n m z ∈ crystalLattice C n := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    rw [tensorProj_tmul]
    exact (crystalLattice C n).smul_mem ⟨counit C m y, counit_mem_regularAtZero C m hy⟩ hx
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add z z' _ _ hz hz' =>
    rw [map_add]
    exact add_mem hz hz'
  | smul a z _ hz =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hz

/-- The map `S : V(λ) ⊗ V(μ) → V(λ)` maps `q (L(λ) ⊗ L(μ))` into `q L(λ)`. -/
theorem tensorProj_mem_smul_crystalLattice
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) :
    tensorProj C n m z ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨z', hz', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  rw [map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (tensorProj_mem_crystalLattice C n m hz')

/-!
## The parts of `L(λ) ⊗ L(μ)` of given weights
-/

/-- The part of `L(λ) ⊗ L(μ)` of weight `(λ - ξ', μ - ξ'')`: the `A₀`-span of the vectors
`x ⊗ y` with `x ∈ L(λ)` of weight `λ - ξ'` and `y ∈ L(μ)` of weight `μ - ξ''`. -/
noncomputable def tensorLatticeAt (ξ' ξ'' : I →₀ ℕ) :
    Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Submodule.span Crystal.regularAtZero
    {z | ∃ x ∈ crystalLattice C n, x ∈ weightSpace C n ξ' ∧
      ∃ y ∈ crystalLattice C m, y ∈ weightSpace C m ξ'' ∧ z = x ⊗ₜ[RatFunc ℚ] y}

variable {C n m}

/-- `x ⊗ y` lies in the part of `L(λ) ⊗ L(μ)` of weight `(λ - ξ', μ - ξ'')` for `x ∈ L(λ)` of
weight `λ - ξ'` and `y ∈ L(μ)` of weight `μ - ξ''`. -/
theorem tmul_mem_tensorLatticeAt {ξ' ξ'' : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m} (hx : x ∈ crystalLattice C n) (hx' : x ∈ weightSpace C n ξ')
    (hy : y ∈ crystalLattice C m) (hy' : y ∈ weightSpace C m ξ'') :
    x ⊗ₜ[RatFunc ℚ] y ∈ tensorLatticeAt C n m ξ' ξ'' :=
  Submodule.subset_span ⟨x, hx, hx', y, hy, hy', rfl⟩

variable (C n m)

/-- The part of `L(λ) ⊗ L(μ)` of weight `(λ - ξ', μ - ξ'')` is contained in `L(λ) ⊗ L(μ)`. -/
theorem tensorLatticeAt_le_tensorLattice (ξ' ξ'' : I →₀ ℕ) :
    tensorLatticeAt C n m ξ' ξ'' ≤ tensorLattice C n m := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, -, y, hy, -, rfl⟩
  exact tmul_mem_tensorLattice hx hy

/-- The part of `L(λ) ⊗ L(μ)` of weight `(λ - ξ', μ - ξ'')` consists of vectors of that
weight. -/
theorem tensorLatticeAt_le_tensorWeightSpace (ξ' ξ'' : I →₀ ℕ) :
    tensorLatticeAt C n m ξ' ξ'' ≤
      (tensorWeightSpace C n m ξ' ξ'').restrictScalars Crystal.regularAtZero := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, -, hx, y, -, hy, rfl⟩
  exact tmul_mem_tensorWeightSpace hx hy

/-- `L(λ) ⊗ L(μ)` is the sum of its parts of given weights. -/
theorem tensorLattice_eq_iSup :
    tensorLattice C n m = ⨆ ξ', ⨆ ξ'', tensorLatticeAt C n m ξ' ξ'' := by
  apply le_antisymm
  · rw [tensorLattice_eq_span_monomial]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact Submodule.mem_iSup_of_mem (LusztigFree.weight p.1)
      (Submodule.mem_iSup_of_mem (LusztigFree.weight p.2)
        (tmul_mem_tensorLatticeAt (monomial_mem_crystalLattice C n p.1)
          (monomial_mem_weightSpace C n p.1) (monomial_mem_crystalLattice C m p.2)
          (monomial_mem_weightSpace C m p.2)))
  · exact iSup_le fun ξ' => iSup_le fun ξ'' => tensorLatticeAt_le_tensorLattice C n m ξ' ξ''

/-!
## The product form and the weights
-/

/-!
## The tensor product rule on `L(λ) ⊗ L(μ)`
-/

/-- The divided powers `F_i^(a) u` of a vector `u` of `L(λ)` killed by `E_i` lie in `L(λ)`. -/
theorem dividedPowerInt_mem_crystalLattice (i : I) {m₁ : ℕ} {u : IntegrableModule.RootForm C n}
    (hu : u ∈ crystalLattice C n) (hEu : opE C n i u = 0)
    (hKu : opK C n i u =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m₁ : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) (a : ℕ) :
    Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) a u ∈ crystalLattice C n := by
  rcases Nat.lt_or_ge m₁ a with h | h
  · rw [(isSl2 C n i).dividedPowerInt_eq_zero_of_lt hEu hKu h]
    exact zero_mem _
  · have h1 := Crystal.stringShift_one_pow_apply
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opK C n i)) (opF C n i) (isSl2 C n i).bijective
      (Crystal.antitone_stringHead _ _ _) a 0
      (Crystal.mem_stringHead (n := 0 + a) (by omega) hEu hKu)
    rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply, zero_add] at h1
    rw [← h1, ← IntegrableModule.RootForm.kashiwaraF_eq]
    exact kashiwaraF_pow_mem_crystalLattice C n i a hu

/-- The lattice spanned by the vectors `F_i^(a) u ⊗ F_i^(b) w`, for `u ∈ L(λ)` and `w ∈ L(μ)`
killed by `E_i`, is contained in `L(λ) ⊗ L(μ)`. -/
theorem tensorStringLattice_le_tensorLattice (i : I) {m₁ m₂ : ℕ} {u : IntegrableModule.RootForm C n}
    {w : IntegrableModule.RootForm C m} (hu : u ∈ crystalLattice C n) (hEu : opE C n i u = 0)
    (hKu : opK C n i u =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m₁ : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hw : w ∈ crystalLattice C m) (hEw : opE C m i w = 0)
    (hKw : opK C m i w =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m₂ : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • w) :
    Crystal.tensorStringLattice (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) (opF C m i) u w ≤ tensorLattice C n m := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact tmul_mem_tensorLattice (dividedPowerInt_mem_crystalLattice C n i hu hEu hKu p.1)
    (dividedPowerInt_mem_crystalLattice C m i hw hEw hKw p.2)

/-- Two vectors `u` of `V(λ)` and `w` of `V(μ)` killed by `E_i`, of weights `m₁` and `m₂` for
`K_i`, are in the setting of the tensor product rule for quantum `sl₂` at the parameter
`q_i = q ^ d i`. -/
theorem isHeadPair (i : I) {m₁ m₂ : ℕ} {u : IntegrableModule.RootForm C n}
    {w : IntegrableModule.RootForm C m} (hEu : opE C n i u = 0)
    (hKu : opK C n i u =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m₁ : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hEw : opE C m i w = 0)
    (hKw : opK C m i w =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m₂ : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • w) :
    Crystal.IsHeadPair (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) (opE C m i) (opF C m i) (opK C m i) (opKInv C m i)
      m₁ m₂ u w where
  mem := (Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').1
  evalZero_eq := (Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').2
  left := isSl2 C n i
  right := isSl2 C m i
  inv_left := opKInv_opK C m i
  inv_right := opK_opKInv C m i
  raise_left := hEu
  weight_left := hKu
  raise_right := hEw
  weight_right := hKw

/-- **The tensor product rule for `f̃_i`** on `L(λ) ⊗ L(μ)`.  Let `u ∈ L(λ)` and `w ∈ L(μ)` be
killed by `E_i`, of weights `m₁` and `m₂` for `K_i`.  Modulo `q (L(λ) ⊗ L(μ))`, the operator
`f̃_i` sends `F_i^(a) u ⊗ F_i^(b) w` to `F_i^(a+1) u ⊗ F_i^(b) w` if `a + b < m₁` and to
`F_i^(a) u ⊗ F_i^(b+1) w` otherwise. -/
theorem tensorKashiwaraF_tmul_sub_mem (i : I) {m₁ m₂ : ℕ}
    {u : IntegrableModule.RootForm C n} {w : IntegrableModule.RootForm C m} (hu : u ∈ crystalLattice C n)
    (hEu : opE C n i u = 0)
    (hKu : opK C n i u =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m₁ : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hw : w ∈ crystalLattice C m) (hEw : opE C m i w = 0)
    (hKw : opK C m i w =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m₂ : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • w) (a b : ℕ) :
    tensorKashiwaraF C n m i
        (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) a u ⊗ₜ[RatFunc ℚ]
          Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C m i) b w) -
      (if a + b < m₁ then
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) ((a + 1 : ℕ) : ℤ) u ⊗ₜ[RatFunc ℚ]
          Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C m i) b w
      else
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) a u ⊗ₜ[RatFunc ℚ]
          Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C m i) ((b + 1 : ℕ) : ℤ) w) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  obtain ⟨z', hz', hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((isHeadPair C n m i hEu hKu hEw hKw).lowerTilde_tmul_sub_mem a b)
  have h2 : (RatFunc.X : RatFunc ℚ) • z' ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m :=
    Submodule.smul_mem_pointwise_smul _ _ _
      (tensorStringLattice_le_tensorLattice C n m i hu hEu hKu hw hEw hKw hz')
  rw [hz] at h2
  exact h2

/-- **The tensor product rule for `ẽ_i`** on `L(λ) ⊗ L(μ)`.  Let `u ∈ L(λ)` and `w ∈ L(μ)` be
killed by `E_i`, of weights `m₁` and `m₂` for `K_i`.  For `a ≤ m₁` and `b ≤ m₂`, modulo
`q (L(λ) ⊗ L(μ))`, the operator `ẽ_i` sends `F_i^(a) u ⊗ F_i^(b) w` to
`F_i^(a-1) u ⊗ F_i^(b) w` if `a + b ≤ m₁` and to `F_i^(a) u ⊗ F_i^(b-1) w` otherwise; divided
powers with exponent `-1` are zero. -/
theorem tensorKashiwaraE_tmul_sub_mem (i : I) {m₁ m₂ : ℕ}
    {u : IntegrableModule.RootForm C n} {w : IntegrableModule.RootForm C m} (hu : u ∈ crystalLattice C n)
    (hEu : opE C n i u = 0)
    (hKu : opK C n i u =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m₁ : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hw : w ∈ crystalLattice C m) (hEw : opE C m i w = 0)
    (hKw : opK C m i w =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m₂ : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • w) {a b : ℕ}
    (ha : a ≤ m₁) (hb : b ≤ m₂) :
    tensorKashiwaraE C n m i
        (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) a u ⊗ₜ[RatFunc ℚ]
          Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C m i) b w) -
      (if a + b ≤ m₁ then
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) ((a : ℤ) - 1) u ⊗ₜ[RatFunc ℚ]
          Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C m i) b w
      else
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) a u ⊗ₜ[RatFunc ℚ]
          Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C m i) ((b : ℤ) - 1) w) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  obtain ⟨z', hz', hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((isHeadPair C n m i hEu hKu hEw hKw).raiseTilde_tmul_sub_mem ha hb)
  have h2 : (RatFunc.X : RatFunc ℚ) • z' ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m :=
    Submodule.smul_mem_pointwise_smul _ _ _
      (tensorStringLattice_le_tensorLattice C n m i hu hEu hKu hw hEw hKw hz')
  rw [hz] at h2
  exact h2

/-!
## The projections onto the weight spaces
-/

open Classical in
/-- The projection of `V(λ)` onto its space of weight `λ - ξ` along the other weight spaces. -/
noncomputable def weightProjector (ξ : I →₀ ℕ) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  diag C n fun ν => if ν = ξ then 1 else 0

/-- The projection onto the space of weight `λ - ξ` fixes the vectors of weight `λ - ξ`. -/
theorem weightProjector_of_mem {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ξ) : weightProjector C n ξ x = x := by
  rw [weightProjector, diag_of_mem C n _ hx, if_pos rfl, one_smul]

/-- The projection onto the space of weight `λ - ξ` kills the vectors of the other weights. -/
theorem weightProjector_of_mem_of_ne {ξ ν : I →₀ ℕ} (h : ν ≠ ξ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) : weightProjector C n ξ x = 0 := by
  rw [weightProjector, diag_of_mem C n _ hx, if_neg h, zero_smul]

/-- The projection of `V(λ) ⊗ V(μ)` onto its space of weight `(λ - ξ', μ - ξ'')` along the
other weight spaces. -/
noncomputable def tensorWeightProjector (ξ' ξ'' : I →₀ ℕ) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  TensorProduct.map (weightProjector C n ξ') (weightProjector C m ξ'')

/-- The projection onto the space of weight `(λ - ξ', μ - ξ'')` fixes the vectors of that
weight. -/
theorem tensorWeightProjector_of_mem {ξ' ξ'' : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorWeightSpace C n m ξ' ξ'') : tensorWeightProjector C n m ξ' ξ'' z = z := by
  have hle : tensorWeightSpace C n m ξ' ξ'' ≤
      LinearMap.eqLocus (tensorWeightProjector C n m ξ' ξ'') LinearMap.id := by
    refine tensorWeightSpace_le fun x hx y hy => ?_
    rw [LinearMap.mem_eqLocus, tensorWeightProjector, TensorProduct.map_tmul,
      weightProjector_of_mem C n hx, weightProjector_of_mem C m hy, LinearMap.id_apply]
  exact hle hz

/-- The projection onto the space of weight `(λ - ξ', μ - ξ'')` kills the vectors of the other
weights. -/
theorem tensorWeightProjector_of_mem_of_ne {ξ' ξ'' ν' ν'' : I →₀ ℕ} (h : ν' ≠ ξ' ∨ ν'' ≠ ξ'')
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorWeightSpace C n m ν' ν'') : tensorWeightProjector C n m ξ' ξ'' z = 0 := by
  have hle : tensorWeightSpace C n m ν' ν'' ≤
      LinearMap.ker (tensorWeightProjector C n m ξ' ξ'') := by
    refine tensorWeightSpace_le fun x hx y hy => ?_
    rw [LinearMap.mem_ker, tensorWeightProjector, TensorProduct.map_tmul]
    rcases h with h | h
    · rw [weightProjector_of_mem_of_ne C n h hx, TensorProduct.zero_tmul]
    · rw [weightProjector_of_mem_of_ne C m h hy, TensorProduct.tmul_zero]
  exact LinearMap.mem_ker.mp (hle hz)

/-!
## The graded decomposition of `L(λ) ⊗ L(μ)`
-/

/-- The projection onto the space of weight `(λ - ξ', μ - ξ'')` maps `L(λ) ⊗ L(μ)` onto its
part of that weight. -/
theorem tensorWeightProjector_mem_tensorLatticeAt (ξ' ξ'' : I →₀ ℕ)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLattice C n m) :
    tensorWeightProjector C n m ξ' ξ'' z ∈ tensorLatticeAt C n m ξ' ξ'' := by
  rw [tensorLattice_eq_iSup] at hz
  refine Submodule.iSup_induction _ (motive := fun z =>
    tensorWeightProjector C n m ξ' ξ'' z ∈ tensorLatticeAt C n m ξ' ξ'') hz ?_ ?_ ?_
  · intro ν' z hz
    refine Submodule.iSup_induction _ (motive := fun z =>
      tensorWeightProjector C n m ξ' ξ'' z ∈ tensorLatticeAt C n m ξ' ξ'') hz ?_ ?_ ?_
    · intro ν'' z hz
      by_cases h : ν' = ξ' ∧ ν'' = ξ''
      · obtain ⟨rfl, rfl⟩ := h
        rw [tensorWeightProjector_of_mem C n m
          (tensorLatticeAt_le_tensorWeightSpace C n m ν' ν'' hz)]
        exact hz
      · rw [tensorWeightProjector_of_mem_of_ne C n m (by tauto)
          (tensorLatticeAt_le_tensorWeightSpace C n m ν' ν'' hz)]
        exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb
  · rw [map_zero]
    exact zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb

variable {C n m}

variable (C n m)

/-!
## Kashiwara's operators and the weight
-/

/-- `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i` kills the vectors of weight `λ + μ - ξ` when `α_i` does not occur in
`ξ`. -/
theorem tensorE_eq_zero_of_mem_tensorTotalWeightSpace (i : I) {ξ : I →₀ ℕ} (hξ : ξ i = 0)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m ξ) : tensorE C n m i z = 0 := by
  have hle : tensorTotalWeightSpace C n m ξ ≤ LinearMap.ker (tensorE C n m i) := by
    refine tensorTotalWeightSpace_le fun ξ' ξ'' h x hx y hy => ?_
    have h0 : ξ' i + ξ'' i = 0 := by rw [← Finsupp.add_apply, h, hξ]
    rw [LinearMap.mem_ker, tensorE_tmul,
      opE_eq_zero_of_mem_weightSpace C n i hx (Nat.eq_zero_of_add_eq_zero_right h0),
      opE_eq_zero_of_mem_weightSpace C m i hy (Nat.eq_zero_of_add_eq_zero_left h0),
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  exact LinearMap.mem_ker.mp (hle hz)

/-- `K_i ⊗ K_i` multiplies the vectors of weight `λ + μ - ξ` by `q_i ^ ⟨h_i, λ + μ - ξ⟩`, where
`⟨h_i, λ + μ - ξ⟩ = n i + m i - ∑ j, ξ j * a i j`. -/
theorem tensorK_eq_val_zpow_of_mem_tensorTotalWeightSpace (i : I) {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m ξ) :
    tensorK C n m i z =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
        (((n + m) i : ℤ) - ξ.sum fun j k => (k : ℤ) * C.cartan i j) : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) • z := by
  rw [tensorK_of_mem_tensorTotalWeightSpace C n m i hz]
  congr 1
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast,
    ← zpow_mul]
  congr 1
  rw [mul_sub, Finsupp.mul_sum]
  congr 1
  refine Finsupp.sum_congr fun j _ => ?_
  rw [CartanDatum.pairing]
  ring

/-- The vectors of `V(λ) ⊗ V(μ)` of weights `λ + μ - ξ - k α_i`, `k = 0, 1, …`, form a ladder
for the operators `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `F_i ⊗ 1 + K_i ⊗ F_i`, `K_i ⊗ K_i` when `α_i` does not
occur in `ξ`. -/
theorem tensor_isLadder (i : I) {ξ : I →₀ ℕ} (hξ : ξ i = 0) :
    Crystal.IsLadder (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (tensorE C n m i) (tensorF C n m i) (tensorK C n m i)
      (fun k => tensorTotalWeightSpace C n m (ξ + Finsupp.single i k))
      (((n + m) i : ℤ) - ξ.sum fun j k => (k : ℤ) * C.cartan i j) where
  lower k x hx := by
    have h := tensorF_mem_tensorTotalWeightSpace C n m i hx
    rwa [add_assoc, ← Finsupp.single_add] at h
  raise k x hx := by
    refine tensorE_mem_tensorTotalWeightSpace C n m i ?_
    rwa [add_assoc, ← Finsupp.single_add]
  raise_zero x hx := by
    refine tensorE_eq_zero_of_mem_tensorTotalWeightSpace C n m i hξ ?_
    rwa [Finsupp.single_zero, add_zero] at hx
  torus k x hx := by
    rw [tensorK_eq_val_zpow_of_mem_tensorTotalWeightSpace C n m i hx]
    congr 3
    rw [Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
      (fun _ _ _ => by rw [Nat.cast_add, add_mul]),
      Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), C.cartan_diag]
    ring

variable {C n m}

/-- `f̃_i` maps the vectors of `V(λ) ⊗ V(μ)` of weight `λ + μ - ξ` to vectors of weight
`λ + μ - ξ - α_i`. -/
theorem tensorKashiwaraF_mem_tensorTotalWeightSpace (i : I) {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m ξ) :
    tensorKashiwaraF C n m i z ∈ tensorTotalWeightSpace C n m (ξ + Finsupp.single i 1) := by
  have hU := tensor_isLadder C n m i (Finsupp.erase_same (f := ξ) (a := i))
  rw [← Finsupp.erase_add_single i ξ] at hz ⊢
  have h := hU.lowerTilde_mem (tensor_isSl2 C n m i) hz
  rwa [add_assoc, ← Finsupp.single_add]

/-- `ẽ_i` maps the vectors of `V(λ) ⊗ V(μ)` of weight `λ + μ - ξ - α_i` to vectors of weight
`λ + μ - ξ`. -/
theorem tensorKashiwaraE_mem_tensorTotalWeightSpace (i : I) {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m (ξ + Finsupp.single i 1)) :
    tensorKashiwaraE C n m i z ∈ tensorTotalWeightSpace C n m ξ := by
  have hU := tensor_isLadder C n m i (Finsupp.erase_same (f := ξ) (a := i))
  rw [← Finsupp.erase_add_single i ξ] at hz ⊢
  rw [add_assoc, ← Finsupp.single_add] at hz
  exact hU.raiseTilde_mem (tensor_isSl2 C n m i) hz

end IntegrableModule.RootForm

end QuantumGroup
