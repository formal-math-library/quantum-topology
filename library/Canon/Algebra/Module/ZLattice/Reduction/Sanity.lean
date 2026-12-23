import Canon.Algebra.Module.ZLattice.Reduction
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Matrix.PosDef

open scoped RealInnerProductSpace
open InnerProductSpace

noncomputable section

namespace ZLatticeReductionSanity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product on `ℝ²`. -/
lemma inner_two (a b c d : ℝ) : ⟪!₂[a, b], !₂[c, d]⟫ = a * c + b * d := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.star_apply, star_trivial]
  ring

/-- The squared norm on `ℝ²`. -/
lemma norm_sq_two (a b : ℝ) : ‖!₂[a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_two]; ring

/-- `u - c v` in coordinates on `ℝ²`. -/
lemma sub_smul_two (a b c d e : ℝ) :
    !₂[a, b] - c • !₂[d, e] = !₂[a - c * d, b - c * e] := by
  rw [← WithLp.toLp_smul, ← WithLp.toLp_sub]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The only pair `j < i` in `Fin 2`. -/
lemma fin2_lt : ∀ i j : Fin 2, j < i → j = 0 ∧ i = 1 := by decide

/-- `b*₁ = b₁`. -/
lemma gs_zero (f : Fin 2 → E) : gramSchmidt ℝ f 0 = f 0 := gramSchmidt_bot ℝ f

/-- `μ₂₁ = (b₂, b₁)/|b₁|²`. -/
lemma mu_one_zero (f : Fin 2 → E) : gramSchmidtCoeff f 1 0 = ⟪f 1, f 0⟫ / ‖f 0‖ ^ 2 := by
  rw [gramSchmidtCoeff, gs_zero]

/-- `b*₂ = b₂ - μ₂₁ b*₁`. -/
lemma gs_one (f : Fin 2 → E) :
    gramSchmidt ℝ f 1 = f 1 - gramSchmidtCoeff f 1 0 • gramSchmidt ℝ f 0 := by
  have h := gramSchmidt_def'' ℝ f 1
  have hI : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [hI, Finset.sum_singleton] at h
  rw [gramSchmidtCoeff, real_inner_comm]
  exact eq_sub_of_add_eq h.symm

/-- `b*₂ + μ₂₁ b*₁ = b₂`. -/
lemma gs_one_add (f : Fin 2 → E) :
    gramSchmidt ℝ f 1 + gramSchmidtCoeff f 1 0 • gramSchmidt ℝ f 0 = f 1 := by
  rw [gs_one, sub_add_cancel]

/-- A pair with non-zero Gram determinant is linearly independent. -/
lemma linearIndependent_two (f : Fin 2 → E)
    (h : ⟪f 0, f 0⟫ * ⟪f 1, f 1⟫ - ⟪f 0, f 1⟫ * ⟪f 1, f 0⟫ ≠ 0) : LinearIndependent ℝ f :=
  Matrix.linearIndependent_of_det_gram_ne_zero (by rw [Matrix.det_fin_two]; exact h)

/-- Size reduction leaves an orthogonal pair unchanged. -/
lemma sizeReduceStep_of_inner_eq_zero (f : Fin 2 → E) (h : ⟪f 1, f 0⟫ = 0) :
    LLL.sizeReduceStep f 1 0 = f := by
  rw [LLL.sizeReduceStep, mu_one_zero, h, zero_div, abs_zero,
    if_neg (show ¬ (1 : ℝ) / 2 < 0 by norm_num)]

/-- `b₁ = (1, 1)`, `b₂ = (0, 1)` in `ℝ²`. -/
def gsEx : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[0, 1]]

/-- For `b₁ = (1, 1)`, `b₂ = (0, 1)`: `b*₁ = (1, 1)`, `μ₂₁ = 1/2`, `b*₂ = (-1/2, 1/2)`.
Catalogue: nt-con-gram-schmidt-process. -/
theorem gramSchmidt_gsEx :
    gramSchmidt ℝ gsEx 0 = !₂[1, 1] ∧ gramSchmidtCoeff gsEx 1 0 = 1 / 2 ∧
      gramSchmidt ℝ gsEx 1 = !₂[-1 / 2, 1 / 2] := by
  have h0 : gsEx 0 = !₂[1, 1] := rfl
  have h1 : gsEx 1 = !₂[0, 1] := rfl
  have hμ : gramSchmidtCoeff gsEx 1 0 = 1 / 2 := by
    rw [mu_one_zero, h0, h1, inner_two, norm_sq_two]; norm_num
  refine ⟨(gs_zero gsEx).trans h0, hμ, ?_⟩
  rw [gs_one, hμ, gs_zero, h0, h1, sub_smul_two]
  norm_num

/-- The coefficients above the diagonal vanish: `μᵢⱼ = 0` for `i < j`.
Catalogue: nt-con-gram-schmidt-process. -/
theorem gramSchmidtCoeff_eq_zero_of_lt {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (b : ι → E) {i j : ι} (h : i < j) : gramSchmidtCoeff b i j = 0 := by
  rw [gramSchmidtCoeff, real_inner_comm, gramSchmidt_inv_triangular ℝ b h, zero_div]

/-- The source's recursion (1.2): `bᵢ = b*ᵢ + Σ_{j<i} μᵢⱼ b*ⱼ`.
Catalogue: nt-con-gram-schmidt-process. -/
theorem eq_gramSchmidt_add_sum {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (b : ι → E) (i : ι) :
    b i = gramSchmidt ℝ b i + ∑ j ∈ Finset.Iio i, gramSchmidtCoeff b i j • gramSchmidt ℝ b j := by
  have h := gramSchmidt_def'' ℝ b i
  simp only [real_inner_comm (b i)] at h
  exact h

/-- `d(ℤⁿ) = 1`.
Catalogue: nt-def-covolume-of-a-lattice. -/
theorem covolume_span_basisFun (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ZLattice.covolume (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) = 1 := by
  rw [ZLattice.covolume_eq_det _ ((Pi.basisFun ℝ ι).restrictScalars ℤ)]
  suffices h : Matrix.of ((↑) ∘ ((Pi.basisFun ℝ ι).restrictScalars ℤ)) = (1 : Matrix ι ι ℝ) by
    rw [h, Matrix.det_one, abs_one]
  ext i j
  by_cases h : i = j
  · subst h; simp [Module.Basis.restrictScalars_apply]
  · simp [Module.Basis.restrictScalars_apply, Matrix.one_apply_ne h, Ne.symm h]

/-- `b₁ = (1, 0)`, `b₂ = (1/2, 4/5)` in `ℝ²`. -/
def lllEx : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[1 / 2, 4 / 5]]

/-- `(1, 0), (1/2, 4/5)` is LLL-reduced for `δ = 3/4`: `μ₂₁ = 1/2` meets (1.4) with equality and
(1.5) holds (`|b₂|² = 89/100 ≥ 3/4`) although `|b*₂|² = 16/25 < 3/4`.
Catalogue: nt-def-lll-reduced-basis. -/
theorem isLLLReduced_lllEx : IsLLLReduced (3 / 4) lllEx := by
  have h0 : lllEx 0 = !₂[1, 0] := rfl
  have h1 : lllEx 1 = !₂[1 / 2, 4 / 5] := rfl
  have hμ : gramSchmidtCoeff lllEx 1 0 = 1 / 2 := by
    rw [mu_one_zero, h0, h1, inner_two, norm_sq_two]; norm_num
  refine ⟨linearIndependent_two _ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [h0, h1, inner_two]; norm_num
  · obtain ⟨rfl, rfl⟩ := fin2_lt i j hij
    rw [hμ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · obtain ⟨rfl, rfl⟩ := fin2_lt i j hij.lt
    rw [gs_one_add, gs_zero, h0, h1, norm_sq_two, norm_sq_two]; norm_num

/-- Non-instance: `(1, 0), (1, 1)` is not LLL-reduced for any `δ` (`μ₂₁ = 1`).
Catalogue: nt-def-lll-reduced-basis. -/
theorem not_isLLLReduced_of_mu (δ : ℝ) :
    ¬ IsLLLReduced δ (![!₂[1, 0], !₂[1, 1]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨-, hsize, -⟩
  have h := hsize 1 0 (by decide)
  rw [mu_one_zero] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_two, norm_sq_two] at h
  norm_num at h

/-- Non-instance: a family containing `0` is not LLL-reduced, though `(0, v)` satisfies (1.4) and
(1.5) with junk values.
Catalogue: nt-def-lll-reduced-basis. -/
theorem not_isLLLReduced_zero_vec (δ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsLLLReduced δ ![0, v] :=
  fun h ↦ h.1.ne_zero 0 rfl

/-- Degenerate case: `d₀ = 1`.
Catalogue: nt-con-gram-determinant-sequence-d-i-and-the-product-d. -/
theorem gramDet_zero {n : ℕ} (b : Fin n → E) : gramDet b 0 = 1 := by
  have : IsEmpty {j : Fin n // (j : ℕ) < 0} := ⟨fun j ↦ Nat.not_lt_zero _ j.2⟩
  exact Matrix.det_isEmpty

/-- `dᵢ` for `i ≥ n` is the Gram determinant of the whole family. -/
lemma gramDet_of_le {n : ℕ} (b : Fin n → E) {i : ℕ} (hi : n ≤ i) :
    gramDet b i = (Matrix.gram ℝ b).det :=
  Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun j ↦ lt_of_lt_of_le j.2 hi)
    (Matrix.gram ℝ b)

/-- `d₁ = |b₁|²`.
Catalogue: nt-con-gram-determinant-sequence-d-i-and-the-product-d. -/
theorem gramDet_one {n : ℕ} (b : Fin (n + 1) → E) : gramDet b 1 = ‖b 0‖ ^ 2 := by
  let : Unique {j : Fin (n + 1) // (j : ℕ) < 1} :=
    { default := ⟨0, by simp⟩
      uniq := fun j ↦ Subtype.ext (Fin.ext (by simpa using j.2)) }
  rw [gramDet, Matrix.det_unique, Matrix.gram_apply]
  exact real_inner_self_eq_norm_sq _

/-- `dₙ = d(L)²`: for `b₁ = (1, 1)`, `b₂ = (0, 1)` (`|det| = 1`), `d₂ = 1`, whereas
`|b₁|²|b₂|² = 2`.
Catalogue: nt-con-gram-determinant-sequence-d-i-and-the-product-d. -/
theorem gramDet_gsEx_two : gramDet gsEx 2 = 1 := by
  rw [gramDet_of_le gsEx le_rfl, Matrix.det_fin_two]
  simp only [Matrix.gram_apply]
  rw [show gsEx 0 = !₂[1, 1] from rfl, show gsEx 1 = !₂[0, 1] from rfl]
  simp only [inner_two]
  norm_num

/-- `D = d₁` for `n = 2`: for `b₁ = (2, 0)`, `b₂ = (0, 3)`, `D = 4` (not `d₁d₂ = 144`).
Catalogue: nt-con-gram-determinant-sequence-d-i-and-the-product-d. -/
theorem gramDetProd_ex :
    gramDetProd (![!₂[2, 0], !₂[0, 3]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = 4 := by
  rw [gramDetProd, show Finset.Ioo 0 2 = {1} by decide, Finset.prod_singleton, gramDet_one,
    show (![!₂[2, 0], !₂[0, 3]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 = !₂[2, 0] from rfl,
    norm_sq_two]
  norm_num

/-- The ordinary inner product `(x, y) ↦ xy` on `ℤ = ℤ¹`. -/
def mulForm : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℝ :=
  LinearMap.mk₂ ℤ (fun x y ↦ (x : ℝ) * y)
    (fun _ _ _ ↦ by simp only [Int.cast_add]; ring)
    (fun _ _ _ ↦ by simp only [smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Int.cast_add]; ring)
    (fun _ _ _ ↦ by simp only [smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)

/-- `mulForm x y = xy`. -/
lemma mulForm_apply (x y : ℤ) : mulForm x y = x * y := rfl

/-- The form `(x₁ - √2 x₂)(y₁ - √2 y₂)` on `ℤ²`: positive on `ℤ² ∖ 0`, degenerate on `ℝ²`. -/
def sqrtTwoForm : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℝ :=
  LinearMap.mk₂ ℤ (fun x y ↦ ((x 0 : ℝ) - Real.sqrt 2 * x 1) * ((y 0 : ℝ) - Real.sqrt 2 * y 1))
    (fun _ _ _ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)

/-- The ordinary inner product on `ℤ¹` is a Euclidean structure.
Catalogue: nt-con-euclidean-structure-on-a-lattice-induced-by-a-symmetric-bili. -/
theorem isEuclideanStructure_mulForm : mulForm.IsEuclideanStructure := by
  refine ⟨fun x y ↦ by simp only [mulForm_apply]; ring, fun m v hv ↦ ?_⟩
  have hm : m ≤ 1 := by simpa using hv.fintype_card_le_finrank
  rcases m with _ | _ | m
  · exact ⟨Matrix.ext fun i ↦ i.elim0, fun x hx ↦ (hx (Finsupp.ext fun i ↦ i.elim0)).elim⟩
  · have h0 : (v 0 : ℝ) ≠ 0 := by exact_mod_cast hv.ne_zero 0
    have hM : (Matrix.of fun i j ↦ mulForm (v i) (v j)) =
        Matrix.diagonal fun _ ↦ (v 0 : ℝ) ^ 2 := by
      ext i j
      fin_cases i; fin_cases j
      simp [mulForm_apply, sq]
    rw [hM, Matrix.posDef_diagonal_iff]
    exact fun _ ↦ lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
  · omega

/-- Non-instance: the zero form (positive semidefinite) is not a Euclidean structure on `ℤ`.
Catalogue: nt-con-euclidean-structure-on-a-lattice-induced-by-a-symmetric-bili. -/
theorem not_isEuclideanStructure_zero : ¬ (0 : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℝ).IsEuclideanStructure := by
  intro h
  have := (h.2 1 ![1] (linearIndependent_unique_iff.2 (by simp))).diag_pos (i := 0)
  simp at this

/-- Non-instance: `(x₁ - √2 x₂)(y₁ - √2 y₂)` is positive on `ℤ² ∖ 0` but not a Euclidean
structure (its Gram matrix on the standard basis has determinant `0`).
Catalogue: nt-con-euclidean-structure-on-a-lattice-induced-by-a-symmetric-bili. -/
theorem not_isEuclideanStructure_sqrtTwoForm : ¬ sqrtTwoForm.IsEuclideanStructure := by
  intro h
  have hpd := h.2 2 ![![1, 0], ![0, 1]] (LinearIndependent.pair_iff.2 fun s t hst ↦ by
    have h0 := congr_fun hst 0
    have h1 := congr_fun hst 1
    simp at h0 h1
    exact ⟨h0, h1⟩)
  have hM : (Matrix.of fun i j ↦ sqrtTwoForm (![![1, 0], ![0, 1]] i) (![![1, 0], ![0, 1]] j)) =
      !![1, -Real.sqrt 2; -Real.sqrt 2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sqrtTwoForm]
  have hdet := hpd.det_pos
  rw [hM, Matrix.det_fin_two_of] at hdet
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The isometric embedding `x ↦ x e₁` of `(ℤ, mulForm)` into `ℝ¹`. -/
def lineEmbed : ℤ →ₗ[ℤ] EuclideanSpace ℝ (Fin 1) where
  toFun x := (x : ℝ) • !₂[1]
  map_add' x y := by simp only [Int.cast_add, add_smul]
  map_smul' c x := by
    simp only [smul_eq_mul, Int.cast_mul, mul_smul, RingHom.id_apply]
    exact Int.cast_smul_eq_zsmul ℝ c _

/-- `lineEmbed` is isometric for `mulForm`. -/
lemma inner_lineEmbed (x y : ℤ) : ⟪lineEmbed x, lineEmbed y⟫ = mulForm x y := by
  simp only [lineEmbed, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left,
    real_inner_smul_right, mulForm_apply]
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [mul_comm]

/-- The basis `1` of `(ℤ, xy)` is reduced (`δ = 3/4`).
Catalogue: nt-def-reduced-basis-lattice-basis-reduction. -/
theorem isReducedBasis_mulForm :
    mulForm.IsReducedBasis (3 / 4) (Module.Basis.singleton (Fin 1) ℤ) := by
  refine ⟨lineEmbed, inner_lineEmbed, linearIndependent_unique_iff.2 ?_,
    fun i j h ↦ (h.ne (Subsingleton.elim j i)).elim,
    fun i j h ↦ (h.lt.ne (Subsingleton.elim j i)).elim⟩
  intro h0
  have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h0
  simp [lineEmbed] at this

/-- Non-instance: for the zero form no basis of `ℤ` is reduced, for any `δ`.
Catalogue: nt-def-reduced-basis-lattice-basis-reduction. -/
theorem not_isReducedBasis_zero (δ : ℝ) :
    ¬ (0 : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℝ).IsReducedBasis δ (Module.Basis.singleton (Fin 1) ℤ) := by
  rintro ⟨φ, hφ, hL, -⟩
  apply hL.ne_zero 0
  have h := hφ 1 1
  rw [LinearMap.zero_apply, LinearMap.zero_apply] at h
  simpa [Module.Basis.singleton_apply] using inner_self_eq_zero.1 h

/-- `T₂(1) = [K : ℚ]`: every embedding counts, complex ones individually.
Catalogue: nt-con-t2-norm-canonical-embedding-euclidean-structure. -/
theorem t2Form_one_one (K : Type*) [Field K] [NumberField K] :
    NumberField.t2Form K 1 1 = Module.finrank ℚ K := by
  simp [NumberField.t2Form, NumberField.Embeddings.card]

/-- `(x, x) = Σ_σ |σx|²`, the source's defining formula.
Catalogue: nt-con-t2-norm-canonical-embedding-euclidean-structure. -/
theorem t2Form_self (K : Type*) [Field K] [NumberField K] (x : K) :
    NumberField.t2Form K x x = ∑ σ : K →+* ℂ, ‖σ x‖ ^ 2 := by
  simp only [NumberField.t2Form, LinearMap.mk₂_apply, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- On `ℚ` the form is the product `xy`.
Catalogue: nt-con-t2-norm-canonical-embedding-euclidean-structure. -/
theorem t2Form_rat (x y : ℚ) : NumberField.t2Form ℚ x y = x * y := by
  simp [NumberField.t2Form, NumberField.Embeddings.card, Complex.mul_re]

/-- The loop body of `LLL.reduce`. -/
def body {n : ℕ} (δ : ℝ) : (Fin n → E) × ℕ →. (Fin n → E) ⊕ ((Fin n → E) × ℕ) :=
  fun s ↦ Part.some (if n ≤ s.2 then Sum.inl s.1 else Sum.inr (LLL.step δ s))

/-- `LLL.reduce` is the fixed point of `body` from `(b, 1)`. -/
lemma reduce_eq {n : ℕ} (δ : ℝ) (b : Fin n → E) : LLL.reduce δ b = (body δ).fix (b, 1) := rfl

/-- A final state returns its basis. -/
lemma mem_fix_halt {n : ℕ} (δ : ℝ) {s : (Fin n → E) × ℕ} (h : n ≤ s.2) :
    s.1 ∈ (body δ).fix s :=
  PFun.fix_stop (by simp [body, h])

/-- A non-final state continues with `LLL.step`. -/
lemma mem_fix_step {n : ℕ} (δ : ℝ) {s : (Fin n → E) × ℕ} {c : Fin n → E} (h : ¬ n ≤ s.2)
    (hc : c ∈ (body δ).fix (LLL.step δ s)) : c ∈ (body δ).fix s :=
  PFun.mem_fix_iff.2 (Or.inr ⟨_, by simp [body, h], hc⟩)

/-- `LLL.step` at `k = 1` (the source's `k = 2`) for `n = 2`. -/
lemma step_two_one (δ : ℝ) (b : Fin 2 → E) :
    LLL.step δ (b, 1) =
      if ‖gramSchmidt ℝ (LLL.sizeReduceStep b 1 0) 1 + gramSchmidtCoeff (LLL.sizeReduceStep b 1 0)
          1 0 • gramSchmidt ℝ (LLL.sizeReduceStep b 1 0) 0‖ ^ (2 : ℕ) <
          δ * ‖gramSchmidt ℝ (LLL.sizeReduceStep b 1 0) 0‖ ^ (2 : ℕ)
      then (LLL.sizeReduceStep b 1 0 ∘ Equiv.swap 0 1, 0)
      else (LLL.sizeReduceStep (LLL.sizeReduceStep b 1 0) 1 0, 2) := rfl

/-- `LLL.step` at `k = 0` (the source's `k = 1`). -/
lemma step_two_zero (δ : ℝ) (b : Fin 2 → E) : LLL.step δ (b, 0) = (b, 1) := rfl

/-- Degenerate case: a family of `n ≤ 1` vectors is returned unchanged.
Catalogue: nt-con-lll-algorithm. -/
theorem reduce_fin_one (δ : ℝ) (b : Fin 1 → E) : b ∈ LLL.reduce δ b := by
  rw [reduce_eq]; exact mem_fix_halt δ (s := (b, 1)) le_rfl

/-- `b₁ = (1, 0)`, `b₂ = (1, 1)` in `ℝ²`. -/
def sizeEx : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[1, 1]]

/-- `(1, 0), (0, 1)` in `ℝ²`. -/
def sizeOut : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1]]

/-- Size reduction: on `(1, 0), (1, 1)` (`μ₂₁ = 1`) the algorithm returns `(1, 0), (0, 1)`.
Catalogue: nt-con-lll-algorithm. -/
theorem reduce_sizeEx : ![!₂[1, 0], !₂[0, 1]] ∈ LLL.reduce (3 / 4) sizeEx := by
  have h0 : sizeEx 0 = !₂[1, 0] := rfl
  have h1 : sizeEx 1 = !₂[1, 1] := rfl
  have hμ : gramSchmidtCoeff sizeEx 1 0 = 1 := by
    rw [mu_one_zero, h0, h1, inner_two, norm_sq_two]; norm_num
  have hv : sizeEx 1 - ((round (1 : ℝ) : ℤ) : ℝ) • sizeEx 0 = !₂[0, 1] := by
    rw [round_one, Int.cast_one, h0, h1, sub_smul_two]; norm_num
  have hs : LLL.sizeReduceStep sizeEx 1 0 = sizeOut := by
    rw [LLL.sizeReduceStep, if_pos (show (1 : ℝ) / 2 < |gramSchmidtCoeff sizeEx 1 0| by
      rw [hμ]; norm_num), hμ, hv]
    funext i; fin_cases i <;> rfl
  have hc0 : sizeOut 0 = !₂[1, 0] := rfl
  have hc1 : sizeOut 1 = !₂[0, 1] := rfl
  have hs' : LLL.sizeReduceStep sizeOut 1 0 = sizeOut :=
    sizeReduceStep_of_inner_eq_zero _ (by rw [hc0, hc1, inner_two]; norm_num)
  have step1 : LLL.step (3 / 4) (sizeEx, 1) = (sizeOut, 2) := by
    rw [step_two_one, hs, if_neg, hs']
    rw [gs_one_add, gs_zero, hc0, hc1, norm_sq_two, norm_sq_two]; norm_num
  rw [reduce_eq]
  refine mem_fix_step _ (by norm_num) ?_
  rw [step1]
  exact mem_fix_halt _ le_rfl

/-- `b₁ = (2, 0)`, `b₂ = (0, 1)` in `ℝ²`. -/
def swapEx : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[2, 0], !₂[0, 1]]

/-- `(0, 1), (2, 0)` in `ℝ²`. -/
def swapOut : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 1], !₂[2, 0]]

/-- Exchange: on `(2, 0), (0, 1)` the Lovász condition fails (`1 < 3/4 · 4`) and the algorithm
returns `(0, 1), (2, 0)`.
Catalogue: nt-con-lll-algorithm. -/
theorem reduce_swapEx : ![!₂[0, 1], !₂[2, 0]] ∈ LLL.reduce (3 / 4) swapEx := by
  have h0 : swapEx 0 = !₂[2, 0] := rfl
  have h1 : swapEx 1 = !₂[0, 1] := rfl
  have hs : LLL.sizeReduceStep swapEx 1 0 = swapEx :=
    sizeReduceStep_of_inner_eq_zero _ (by rw [h0, h1, inner_two]; norm_num)
  have hc : swapEx ∘ Equiv.swap 0 1 = swapOut := by
    funext i; fin_cases i <;> rfl
  have hc0 : swapOut 0 = !₂[0, 1] := rfl
  have hc1 : swapOut 1 = !₂[2, 0] := rfl
  have hs' : LLL.sizeReduceStep swapOut 1 0 = swapOut :=
    sizeReduceStep_of_inner_eq_zero _ (by rw [hc0, hc1, inner_two]; norm_num)
  have step1 : LLL.step (3 / 4) (swapEx, 1) = (swapOut, 0) := by
    rw [step_two_one, hs, if_pos, hc]
    rw [gs_one_add, gs_zero, h0, h1, norm_sq_two, norm_sq_two]; norm_num
  have step3 : LLL.step (3 / 4) (swapOut, 1) = (swapOut, 2) := by
    rw [step_two_one, hs', if_neg, hs']
    rw [gs_one_add, gs_zero, hc0, hc1, norm_sq_two, norm_sq_two]; norm_num
  rw [reduce_eq]
  refine mem_fix_step _ (by norm_num) ?_
  rw [step1]
  refine mem_fix_step _ (by norm_num) ?_
  rw [step_two_zero]
  refine mem_fix_step _ (by norm_num) ?_
  rw [step3]
  exact mem_fix_halt _ le_rfl

end ZLatticeReductionSanity
