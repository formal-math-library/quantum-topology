/-
The adjoint of `Φ : V(λ + μ) → V(λ) ⊗ V(μ)` and the crystal lattices: injectivity of `Φ` modulo
`q` one level above the induction hypothesis of the grand loop.
-/
import Canon.Lemmas.Crystal.Loop.AdjointKashiwara
import Canon.Lemmas.Crystal.Loop.Descent

/-!
# The adjoint of `Φ` maps `L(λ) ⊗ L(μ)` into `L(λ + μ)`

Let `V(ν)` have no singular vectors up to `ξ`, so that a morphism `Φ : V(ν) → V(λ) ⊗ V(μ)` has
adjoints `Ψ_η`, `η ≤ ξ` (`QuantumGroup.IntegrableModule.RootForm.tensorAdjoint`).  Under the induction
hypothesis of Kashiwara's grand loop at height `l`, and for `|ξ| ≤ l + 1` with `λ` and `μ` both
positive somewhere on the support of `ξ`, the adjoint `Ψ_ξ` maps the part of `L(λ) ⊗ L(μ)` of
weight `λ + μ - ξ` into `L(ν)`.  Since `Ψ_ξ Φ` is the identity on the vectors of weight `ν - ξ`,
a vector of `L(ν)` of this weight whose image under `Φ` lies in `q (L(λ) ⊗ L(μ))` lies in
`q L(ν)`.

## Main results

* `tensorAdjoint_vector_tmul`: the swap `Ψ₁_η (v_λ ⊗ w) = q ^ (η, λ) Ψ₂_η (w ⊗ v_λ)` for the
  adjoints of morphisms into `V(λ) ⊗ V(μ)` and into `V(μ) ⊗ V(λ)`.
* `LoopInv.tensorAdjoint_mem`: in heights at most `l`, `Ψ_η` maps `L(λ) ⊗ L(μ)` into `L(ν)`.
* `LoopInv.mem_smul_of_apply_mem`: injectivity modulo `q` for a pair of morphisms, by
  Nakayama's lemma for the sum of the images of the two adjoints.
* `LoopInv.mem_smul_of_tensorMap_mem_succ`: the case of `Φ : V(λ + μ) → V(λ) ⊗ V(μ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise TensorProduct

open Crystal (regularAtZero)

variable {I : Type*} {C : CartanDatum I} {n m k : I → ℕ}

/-! ### The projections onto the two factors and the product form -/

variable (C n m) in
/-- The product form with `v_λ ⊗ w` is the polarization of `w` with the image under `S'`. -/
theorem productForm_vector_tmul (w : IntegrableModule.RootForm C m)
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    productForm C n m (vector C n ⊗ₜ[RatFunc ℚ] w) z =
      polarization C m w (tensorProjRight C n m z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y =>
    rw [productForm_tmul, polarization_vector_left, tensorProjRight_tmul, map_smul, smul_eq_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

variable (C n m) in
/-- The product form with `w ⊗ v_λ` is the polarization of `w` with the image under `S`. -/
theorem productForm_tmul_vector (w : IntegrableModule.RootForm C m)
    (z : IntegrableModule.RootForm C m ⊗[RatFunc ℚ] IntegrableModule.RootForm C n) :
    productForm C m n (w ⊗ₜ[RatFunc ℚ] vector C n) z =
      polarization C m w (tensorProj C m n z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul y x =>
    rw [productForm_tmul, polarization_vector_left, tensorProj_tmul, map_smul, smul_eq_mul,
      mul_comm]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

variable
  {Φ₁ : IntegrableModule.RootForm C k →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
  {Φ₂ : IntegrableModule.RootForm C k →ₗ[RatFunc ℚ] IntegrableModule.RootForm C m ⊗[RatFunc ℚ] IntegrableModule.RootForm C n}

/-- A morphism maps the vectors of weight `ν - η` to vectors of weight `λ + μ - η`. -/
theorem IsTensorMorphism.apply_mem_tensorTotalWeightSpace (hΦ : IsTensorMorphism C n m Φ₁)
    {η : I →₀ ℕ} {x : IntegrableModule.RootForm C k} (hx : x ∈ weightSpace C k η) :
    Φ₁ x ∈ tensorTotalWeightSpace C n m η := by
  have hw : ∀ w : List I, Φ₁ (wordVector C k w) ∈
      tensorTotalWeightSpace C n m (LusztigFree.weight w) := by
    intro w
    induction w with
    | nil =>
      rw [wordVector_nil, hΦ.map_vector]
      exact vector_tmul_vector_mem_tensorTotalWeightSpace C n m
    | cons i w ih =>
      rw [wordVector_cons, hΦ.map_opF, LusztigFree.weight_cons, add_comm]
      exact tensorF_mem_tensorTotalWeightSpace C n m i ih
  have hle : weightSpace C k η ≤ (tensorTotalWeightSpace C n m η).comap Φ₁ := by
    refine (weightSpace_le_span_wordVector C k η).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, hw', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← hw']
    exact hw w
  exact hle hx

/-- For a morphism `Φ₂ : V(ν) → V(μ) ⊗ V(λ)`, the composite `S Φ₂` maps the vectors of weight
`ν - η` to vectors of weight `μ - η`. -/
theorem IsTensorMorphism.tensorProj_mem_weightSpace (hΦ : IsTensorMorphism C m n Φ₂)
    {η : I →₀ ℕ} {x : IntegrableModule.RootForm C k} (hx : x ∈ weightSpace C k η) :
    tensorProj C m n (Φ₂ x) ∈ weightSpace C m η := by
  have hw : ∀ w : List I, tensorProj C m n (Φ₂ (wordVector C k w)) = wordVector C m w := by
    intro w
    induction w with
    | nil =>
      rw [wordVector_nil, hΦ.map_vector, tensorProj_tmul, counit_vector, one_smul,
        wordVector_nil]
    | cons i w ih => rw [wordVector_cons, hΦ.map_opF, tensorProj_tensorF, ih, wordVector_cons]
  have hle : weightSpace C k η ≤ (weightSpace C m η).comap (tensorProj C m n ∘ₗ Φ₂) := by
    refine (weightSpace_le_span_wordVector C k η).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, hw', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, hw w, ← hw']
    exact wordVector_mem_weightSpace C m w
  exact hle hx

/-- For two morphisms `Φ₁ : V(ν) → V(λ) ⊗ V(μ)` and `Φ₂ : V(ν) → V(μ) ⊗ V(λ)`, the projections
onto `V(μ)` differ by the action of `K` on `v_λ`: `S' Φ₁ = q ^ (·, λ) S Φ₂`. -/
theorem IsTensorMorphism.tensorProjRight_apply (hΦ₁ : IsTensorMorphism C n m Φ₁)
    (hΦ₂ : IsTensorMorphism C m n Φ₂) (x : IntegrableModule.RootForm C k) :
    tensorProjRight C n m (Φ₁ x) = weightTwist C n m (tensorProj C m n (Φ₂ x)) := by
  induction x using induction_opF C k with
  | h1 =>
    rw [hΦ₁.map_vector, hΦ₂.map_vector, tensorProjRight_tmul, tensorProj_tmul, counit_vector,
      one_smul, weightTwist_vector]
  | hF i x ih =>
    rw [hΦ₁.map_opF, hΦ₂.map_opF, tensorProjRight_tensorF, ih, tensorProj_tensorF,
      weightTwist_opF]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
  | hsmul a x hx => rw [map_smul, map_smul, hx, map_smul, map_smul, map_smul]

/-- The swap: for two morphisms `Φ₁ : V(ν) → V(λ) ⊗ V(μ)` and `Φ₂ : V(ν) → V(μ) ⊗ V(λ)` with
adjoints `Ψ₁`, `Ψ₂`, one has `Ψ₁_η (v_λ ⊗ w) = q ^ (η, λ) Ψ₂_η (w ⊗ v_λ)`, where
`(η, λ) = ∑ j, d_j n_j η_j`. -/
theorem tensorAdjoint_vector_tmul (hΦ₁ : IsTensorMorphism C n m Φ₁)
    (hΦ₂ : IsTensorMorphism C m n Φ₂) {ξ η : I →₀ ℕ} (h : NoSingular C k ξ) (hη : η ≤ ξ)
    (w : IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ₁ η (vector C n ⊗ₜ[RatFunc ℚ] w) =
      ((RatFunc.X : RatFunc ℚ) ^ (η.sum fun j a => C.d j * n j * a)) •
        tensorAdjoint C m n Φ₂ η (w ⊗ₜ[RatFunc ℚ] vector C n) := by
  refine (eq_tensorAdjoint h hη (Submodule.smul_mem _ _ (tensorAdjoint_mem_weightSpace η _))
    fun z hz => ?_).symm
  rw [map_smul, LinearMap.smul_apply, polarization_tensorAdjoint h hη _ hz,
    productForm_tmul_vector, productForm_vector_tmul, hΦ₁.tensorProjRight_apply hΦ₂,
    weightTwist_of_mem C n m (hΦ₂.tensorProj_mem_weightSpace hz), map_smul]

/-! ### The adjoint maps `L(λ) ⊗ L(μ)` into `L(ν)` -/

/-- Under the induction hypothesis at height `l`: if `Φ` maps `L(ν)_η`, `|η| ≤ l`, into the part
of `L(λ) ⊗ L(μ)` with weights of sum `η`, then the adjoint `Ψ_η` maps `L(λ) ⊗ L(μ)` into
`L(ν)`. -/
theorem LoopInv.tensorAdjoint_mem {l : ℕ} (h : LoopInv C l) {ξ η : I →₀ ℕ}
    (hgood : NoSingular C k ξ) (hη : η ≤ ξ) (hηl : η.degree ≤ l)
    (hC : ∀ y ∈ crystalLattice C k, y ∈ weightSpace C k η →
      Φ₁ y ∈ tensorLatticeOn C n m (totalWeights η))
    {t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (ht : t ∈ tensorLattice C n m) :
    tensorAdjoint C n m Φ₁ η t ∈ crystalLattice C k := by
  refine h.mem_of_form_mem hηl (tensorAdjoint_mem_weightSpace η t) fun y hy hyW => ?_
  rw [polarization_tensorAdjoint hgood hη t hyW]
  exact h.productForm_mem (S := totalWeights η)
    (fun p hp => ⟨(degree_le_of_mem_totalWeights hp).1.trans hηl,
      (degree_le_of_mem_totalWeights hp).2.trans hηl⟩) ht (hC y hy hyW)

/-- An `A₀`-module that contains the images under `Ψ_ξ` of the tensors of two monomials with
weights of sum `ξ` contains the image of the part of `L(λ) ⊗ L(μ)` of weight `λ + μ - ξ`. -/
theorem tensorAdjoint_mem_of_forall_mono {ξ : I →₀ ℕ}
    {N : Submodule regularAtZero (IntegrableModule.RootForm C k)}
    (hN : ∀ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ →
      tensorAdjoint C n m Φ₁ ξ (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) ∈ N)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLattice C n m) (hzξ : z ∈ tensorTotalWeightSpace C n m ξ) :
    tensorAdjoint C n m Φ₁ ξ z ∈ N := by
  refine Crystal.map_mem_of_mem_span (tensorAdjoint C n m Φ₁ ξ) ?_
    (mem_span_mono_tmul_mono C n m hz hzξ)
  rintro _ ⟨w₁, w₂, hw, rfl⟩
  exact hN w₁ w₂ hw

/-- The same modulo `q`. -/
theorem tensorAdjoint_mem_X_smul_of_forall_mono {ξ : I →₀ ℕ}
    {N : Submodule regularAtZero (IntegrableModule.RootForm C k)}
    (hN : ∀ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ →
      tensorAdjoint C n m Φ₁ ξ (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) ∈ N)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m)
    (hzξ : z ∈ tensorTotalWeightSpace C n m ξ) :
    tensorAdjoint C n m Φ₁ ξ z ∈ (RatFunc.X : RatFunc ℚ) • N := by
  rw [Crystal.mem_X_smul_iff] at hz ⊢
  rw [← map_smul]
  exact tensorAdjoint_mem_of_forall_mono hN hz (Submodule.smul_mem _ _ hzξ)

/-- The exponent `(ξ, λ) = ∑ j, d_j n_j ξ_j` is positive when `λ` is positive somewhere on the
support of `ξ`. -/
theorem one_le_sum_mul_of_mem_support {ξ : I →₀ ℕ} (hn : ∃ j ∈ ξ.support, 1 ≤ n j) :
    1 ≤ ξ.sum fun j a => C.d j * n j * a := by
  obtain ⟨j, hj, hnj⟩ := hn
  have h1 : C.d j * n j * ξ j ≤ ξ.sum fun j a => C.d j * n j * a :=
    Finset.single_le_sum (f := fun j => C.d j * n j * ξ j) (fun _ _ => Nat.zero_le _) hj
  have h2 : 1 ≤ C.d j * n j * ξ j :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (C.d_pos j).ne' (by omega))
      (Finsupp.mem_support_iff.mp hj))
  exact h2.trans h1

/-- One generator of the Nakayama argument: under the induction hypothesis at height `l`, for a
weight `ξ` of height at most `l + 1` on whose support `λ` is positive somewhere, the image under
`Ψ₁_ξ` of a tensor of two monomials with weights of sum `ξ` lies in `L(ν) + q N`, for every
`A₀`-module `N` that contains these images for `Ψ₁_ξ` and for `Ψ₂_ξ`. -/
theorem LoopInv.tensorAdjoint_mono_tmul_mono_mem {l : ℕ} (h : LoopInv C l)
    (hΦ₁ : IsTensorMorphism C n m Φ₁) (hΦ₂ : IsTensorMorphism C m n Φ₂)
    (hC : ∀ η : I →₀ ℕ, η.degree ≤ l → ∀ y ∈ crystalLattice C k, y ∈ weightSpace C k η →
      Φ₁ y ∈ tensorLatticeOn C n m (totalWeights η))
    {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l + 1) (hgood : NoSingular C k ξ)
    (hn : ∃ j ∈ ξ.support, 1 ≤ n j) {N : Submodule regularAtZero (IntegrableModule.RootForm C k)}
    (hN₁ : ∀ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ →
      tensorAdjoint C n m Φ₁ ξ (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) ∈ N)
    (hN₂ : ∀ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ →
      tensorAdjoint C m n Φ₂ ξ (mono C m w₁ ⊗ₜ[RatFunc ℚ] mono C n w₂) ∈ N)
    {w₁ w₂ : List I} (hw : LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ) :
    tensorAdjoint C n m Φ₁ ξ (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) ∈
      crystalLattice C k ⊔ (RatFunc.X : RatFunc ℚ) • N := by
  rcases Nat.lt_or_ge l ξ.degree with hl | hl
  swap
  · exact Submodule.mem_sup_left (h.tensorAdjoint_mem hgood le_rfl hl (hC ξ hl)
      (tmul_mem_tensorLattice (mono_mem_crystalLattice C n w₁) (mono_mem_crystalLattice C m w₂)))
  have hdeg : w₁.length + w₂.length = l + 1 := by
    have := congrArg Finsupp.degree hw
    rw [map_add, degree_weight, degree_weight] at this
    omega
  by_cases hw₁ : w₁ = []
  · subst hw₁
    rw [mono_nil, tensorAdjoint_vector_tmul hΦ₁ hΦ₂ hgood le_rfl]
    refine Submodule.mem_sup_right ?_
    obtain ⟨e, he⟩ : ∃ e : ℕ, (ξ.sum fun j a => C.d j * n j * a) = e + 1 :=
      ⟨(ξ.sum fun j a => C.d j * n j * a) - 1, by
        have := one_le_sum_mul_of_mem_support (C := C) hn
        omega⟩
    rw [he, pow_succ', mul_smul]
    refine Submodule.smul_mem_pointwise_smul _ _ _ ?_
    rw [LusztigFree.weight_nil, zero_add] at hw
    have h2 := hN₂ w₂ [] (by rw [LusztigFree.weight_nil, add_zero]; exact hw)
    rw [mono_nil] at h2
    exact N.smul_mem (⟨RatFunc.X ^ e, pow_mem Crystal.X_mem_regularAtZero e⟩ : regularAtZero) h2
  · obtain ⟨i, η, t, hη, ht, hsub⟩ :=
      h.exists_tensorKashiwaraF_sub_mem (n := n) (m := m) hdeg hw₁
    rw [hw] at hη
    have hηl : η.degree ≤ l := by
      have := congrArg Finsupp.degree hη
      rw [degree_add_single] at this
      omega
    have htW := mem_tensorTotalWeightSpace_of_mem_tensorLatticeOn ht
    have h1 : tensorAdjoint C n m Φ₁ ξ (tensorKashiwaraF C n m i t) ∈ crystalLattice C k := by
      have e := tensorAdjoint_tensorKashiwaraF hΦ₁ hgood i hη.le t
      rw [hη] at e
      rw [e]
      exact kashiwaraF_mem_crystalLattice C k i (h.tensorAdjoint_mem hgood
        (le_trans le_self_add hη.le) hηl (hC η hηl) (tensorLatticeOn_le _ ht))
    have hrW : mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ - tensorKashiwaraF C n m i t ∈
        tensorTotalWeightSpace C n m ξ := by
      refine sub_mem ?_ ?_
      · exact tensorWeightSpace_le_tensorTotalWeightSpace hw
          (tmul_mem_tensorWeightSpace (mono_mem_weightSpace C n w₁) (mono_mem_weightSpace C m w₂))
      · have := tensorKashiwaraF_mem_tensorTotalWeightSpace i htW
        rwa [hη] at this
    have h2 := tensorAdjoint_mem_X_smul_of_forall_mono hN₁ hsub hrW
    have e : mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ = tensorKashiwaraF C n m i t +
        (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ - tensorKashiwaraF C n m i t) := by abel
    rw [e, map_add]
    exact add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)

/-- There are finitely many pairs of words with weights of a given sum. -/
theorem finite_setOf_weight_add_weight_eq (ξ : I →₀ ℕ) :
    {p : List I × List I | LusztigFree.weight p.1 + LusztigFree.weight p.2 = ξ}.Finite := by
  classical
  have hT : {w : List I | LusztigFree.weight w ≤ ξ}.Finite := by
    have : {w : List I | LusztigFree.weight w ≤ ξ} =
        ⋃ ν ∈ Set.Icc (0 : I →₀ ℕ) ξ, {w : List I | LusztigFree.weight w = ν} := by
      ext w
      simp
    rw [this]
    exact Set.Finite.biUnion (Set.finite_Icc (0 : I →₀ ℕ) ξ) fun ν _ =>
      LusztigFree.finite_setOf_weight_eq ν
  refine (hT.prod hT).subset ?_
  rintro ⟨w₁, w₂⟩ (hw : LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ)
  exact ⟨show LusztigFree.weight w₁ ≤ ξ from hw ▸ le_self_add,
    show LusztigFree.weight w₂ ≤ ξ from hw ▸ le_add_self⟩

/-- **Injectivity of a morphism modulo `q`, one level up.**  Under the induction hypothesis at
height `l`, let `Φ₁ : V(ν) → V(λ) ⊗ V(μ)` and `Φ₂ : V(ν) → V(μ) ⊗ V(λ)` be morphisms that map
the parts of `L(ν)` of height at most `l` into the tensor products of the lattices, and let `ξ`
be a weight of height at most `l + 1` such that `V(ν)` has no singular vectors up to `ξ` and
`λ`, `μ` are both positive somewhere on the support of `ξ`.  Then a vector of `L(ν)` of weight
`ν - ξ` whose image under `Φ₁` lies in `q (L(λ) ⊗ L(μ))` lies in `q L(ν)`. -/
theorem LoopInv.mem_smul_of_apply_mem {l : ℕ} (h : LoopInv C l)
    (hΦ₁ : IsTensorMorphism C n m Φ₁) (hΦ₂ : IsTensorMorphism C m n Φ₂)
    (hC₁ : ∀ η : I →₀ ℕ, η.degree ≤ l → ∀ y ∈ crystalLattice C k, y ∈ weightSpace C k η →
      Φ₁ y ∈ tensorLatticeOn C n m (totalWeights η))
    (hC₂ : ∀ η : I →₀ ℕ, η.degree ≤ l → ∀ y ∈ crystalLattice C k, y ∈ weightSpace C k η →
      Φ₂ y ∈ tensorLatticeOn C m n (totalWeights η))
    {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l + 1) (hgood : NoSingular C k ξ)
    (hn : ∃ j ∈ ξ.support, 1 ≤ n j) (hm : ∃ j ∈ ξ.support, 1 ≤ m j)
    {z : IntegrableModule.RootForm C k} (hzξ : z ∈ weightSpace C k ξ)
    (hΦ : Φ₁ z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) :
    z ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C k := by
  set f₁ : List I × List I → IntegrableModule.RootForm C k := fun p =>
    tensorAdjoint C n m Φ₁ ξ (mono C n p.1 ⊗ₜ[RatFunc ℚ] mono C m p.2) with hf₁
  set f₂ : List I × List I → IntegrableModule.RootForm C k := fun p =>
    tensorAdjoint C m n Φ₂ ξ (mono C m p.1 ⊗ₜ[RatFunc ℚ] mono C n p.2) with hf₂
  set T : Set (List I × List I) :=
    {p | LusztigFree.weight p.1 + LusztigFree.weight p.2 = ξ} with hT
  have hTfin : T.Finite := finite_setOf_weight_add_weight_eq ξ
  set N : Submodule regularAtZero (IntegrableModule.RootForm C k) :=
    Submodule.span regularAtZero (f₁ '' T ∪ f₂ '' T) with hNdef
  have hFG : N.FG := Submodule.fg_span ((hTfin.image f₁).union (hTfin.image f₂))
  have hN₁ : ∀ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ →
      tensorAdjoint C n m Φ₁ ξ (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) ∈ N := fun w₁ w₂ hw =>
    Submodule.subset_span (Or.inl ⟨(w₁, w₂), hw, rfl⟩)
  have hN₂ : ∀ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ = ξ →
      tensorAdjoint C m n Φ₂ ξ (mono C m w₁ ⊗ₜ[RatFunc ℚ] mono C n w₂) ∈ N := fun w₁ w₂ hw =>
    Submodule.subset_span (Or.inr ⟨(w₁, w₂), hw, rfl⟩)
  have hle : N ≤ crystalLattice C k ⊔ (RatFunc.X : RatFunc ℚ) • N := by
    refine Submodule.span_le.mpr ?_
    rintro x (⟨⟨w₁, w₂⟩, hw, rfl⟩ | ⟨⟨w₁, w₂⟩, hw, rfl⟩)
    · exact h.tensorAdjoint_mono_tmul_mono_mem hΦ₁ hΦ₂ hC₁ hξ hgood hn hN₁ hN₂ hw
    · exact h.tensorAdjoint_mono_tmul_mono_mem hΦ₂ hΦ₁ hC₂ hξ hgood hm hN₂ hN₁ hw
  have hNL : N ≤ crystalLattice C k := Crystal.le_of_le_sup_X_smul hFG hle
  have h1 := tensorAdjoint_mem_X_smul_of_forall_mono hN₁ hΦ
    (hΦ₁.apply_mem_tensorTotalWeightSpace hzξ)
  rw [tensorAdjoint_apply_of_mem hΦ₁ hgood le_rfl hzξ] at h1
  exact Crystal.X_smul_mono hNL h1

/-- **Inj at height `l + 1` for good weights.**  Under the induction hypothesis at height `l`:
if `V(λ + μ)` has no singular vectors up to `ξ`, `|ξ| ≤ l + 1`, and `λ`, `μ` are both positive
somewhere on the support of `ξ`, then a vector of `L(λ + μ)` of weight `λ + μ - ξ` whose image
under `Φ` lies in `q (L(λ) ⊗ L(μ))` lies in `q L(λ + μ)`. -/
theorem LoopInv.mem_smul_of_tensorMap_mem_succ {l : ℕ} (h : LoopInv C l) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l + 1) (hgood : NoSingular C (n + m) ξ)
    (hn : ∃ j ∈ ξ.support, 1 ≤ n j) (hm : ∃ j ∈ ξ.support, 1 ≤ m j)
    {z : IntegrableModule.RootForm C (n + m)} (_hz : z ∈ crystalLattice C (n + m))
    (hzξ : z ∈ weightSpace C (n + m) ξ)
    (hΦ : tensorMap C n m z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) :
    z ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + m) := by
  -- the morphism into `V(μ) ⊗ V(λ)`, transported along `m + n = n + m`
  obtain ⟨Φ₂, hΦ₂, hC₂⟩ : ∃ Φ₂ : IntegrableModule.RootForm C (n + m) →ₗ[RatFunc ℚ]
      IntegrableModule.RootForm C m ⊗[RatFunc ℚ] IntegrableModule.RootForm C n, IsTensorMorphism C m n Φ₂ ∧
      ∀ η : I →₀ ℕ, η.degree ≤ l → ∀ y ∈ crystalLattice C (n + m),
        y ∈ weightSpace C (n + m) η → Φ₂ y ∈ tensorLatticeOn C m n (totalWeights η) := by
    have key : ∀ (k : I → ℕ), m + n = k → ∃ Φ₂ : IntegrableModule.RootForm C k →ₗ[RatFunc ℚ]
        IntegrableModule.RootForm C m ⊗[RatFunc ℚ] IntegrableModule.RootForm C n, IsTensorMorphism C m n Φ₂ ∧
        ∀ η : I →₀ ℕ, η.degree ≤ l → ∀ y ∈ crystalLattice C k,
          y ∈ weightSpace C k η → Φ₂ y ∈ tensorLatticeOn C m n (totalWeights η) := by
      rintro k rfl
      exact ⟨tensorMap C m n, isTensorMorphism_tensorMap C m n, fun η hη y hy hyW =>
        h.tensorMap_mem (hη.trans (Nat.le_succ l)) hy hyW⟩
    exact key (n + m) (add_comm m n)
  exact h.mem_smul_of_apply_mem (isTensorMorphism_tensorMap C n m) hΦ₂
    (fun η hη y hy hyW => h.tensorMap_mem (hη.trans (Nat.le_succ l)) hy hyW)
    hC₂ hξ hgood hn hm hzξ hΦ

end IntegrableModule.RootForm

end QuantumGroup
