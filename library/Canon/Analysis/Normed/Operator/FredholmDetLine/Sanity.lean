import Canon.Analysis.Normed.Operator.FredholmDetLine
import Canon.AlgebraicTopology.TQFT.Spin.DeterminantLine
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis

open scoped TensorProduct ENNReal LinearMap.FiniteRangeSetoid
open Module

namespace ContinuousLinearMap.FredholmDetLineSanity

/-- Over a field, the determinant line `det V = ⋀^{dim V} V` of every vector space is a line:
the top power of a finite-dimensional space, and `⋀^0 V = K` when `V` is infinite-dimensional
(then `finrank K V = 0`). -/
theorem finrank_detLine (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    finrank K (detLine K V) = 1 := by
  by_cases h : Module.Finite K V
  · exact (exteriorPower.finrank_eq K (M := V) _).trans (by simp)
  · have h0 : finrank K V = 0 := Module.finrank_of_infinite_dimensional h
    change finrank K ↥(⋀[K]^(finrank K V) V) = 1
    rw [h0]
    exact (exteriorPower.zeroEquiv K V).finrank_eq.trans (finrank_self K)

/-- Over a field, `det V` is finite-dimensional for every `V`. -/
instance instFiniteDetLine (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Module.Finite K (detLine K V) :=
  Module.finite_of_finrank_pos (by rw [finrank_detLine]; exact Nat.one_pos)

/-- `det A ⊗ (det B)^*` is a line over a field, for all `A` and `B`. -/
theorem finrank_detLine_tensor_dual (K A B : Type*) [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] :
    finrank K (detLine K A ⊗[K] Dual K (detLine K B)) = 1 := by
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, finrank_detLine, finrank_detLine]

/-- On the `n`-th exterior power, the map induced by `c • id` is `c ^ n • id`. -/
theorem exteriorPower_map_smul_id {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (n : ℕ) (c : R) :
    exteriorPower.map n (c • LinearMap.id : M →ₗ[R] M) = c ^ n • LinearMap.id := by
  ext m
  simp [AlternatingMap.map_smul_univ]

/-- On `det A ⊗ N`, the map induced by `c • id` on `A` is `c ^ dim A • id`. -/
theorem map_smul_id_detLine_tensor (K A N : Type*) [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup N] [Module K N] (c : K) (y : detLine K A ⊗[K] N) :
    TensorProduct.map (exteriorPower.map (finrank K A) (c • LinearMap.id : A →ₗ[K] A))
      (LinearMap.id : N →ₗ[K] N) y = c ^ finrank K A • y := by
  simp only [exteriorPower_map_smul_id, TensorProduct.map_smul_left, TensorProduct.map_id]
  rfl

/-- The operator `T₀ : 𝕜³ → 𝕜²`, `x ↦ (x 0, 0) = x 0 • e₀`. -/
noncomputable def testOperator (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 3) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜))

/-- The Hilbert space `ℓ² = lp (fun _ : ℕ ↦ 𝕜) 2`. -/
abbrev EllTwo (𝕜 : Type*) [RCLike 𝕜] : Type _ := lp (fun _ : ℕ => 𝕜) 2

/-- The right shift of a sequence, `(0, x 0, x 1, …)`. -/
def shiftFun {𝕜 : Type*} [RCLike 𝕜] (x : ℕ → 𝕜) : ℕ → 𝕜
  | 0 => 0
  | n + 1 => x n

theorem memℓp_shiftFun {𝕜 : Type*} [RCLike 𝕜] (x : EllTwo 𝕜) :
    Memℓp (shiftFun (x : ℕ → 𝕜)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  exact (summable_nat_add_iff 1).mp ((lp.memℓp x).summable hp)

theorem memℓp_unshift {𝕜 : Type*} [RCLike 𝕜] (x : EllTwo 𝕜) :
    Memℓp (fun n => (x : ℕ → 𝕜) (n + 1)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  exact (summable_nat_add_iff 1).mpr ((lp.memℓp x).summable hp)

/-- The unilateral shift `S e_n = e_(n+1)` on `ℓ²`, as a linear map. -/
noncomputable def shiftₗ (𝕜 : Type*) [RCLike 𝕜] : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜 where
  toFun x := ⟨shiftFun x, memℓp_shiftFun x⟩
  map_add' x y := lp.ext <| funext fun n => by
    change shiftFun (⇑(x + y)) n = shiftFun ⇑x n + shiftFun ⇑y n
    cases n <;> simp [shiftFun]
  map_smul' c x := lp.ext <| funext fun n => by
    change shiftFun (⇑(c • x)) n = c • shiftFun ⇑x n
    cases n <;> simp [shiftFun, lp.coeFn_smul]

/-- The left shift `x ↦ (x 1, x 2, …)` on `ℓ²`, as a linear map. -/
noncomputable def unshiftₗ (𝕜 : Type*) [RCLike 𝕜] : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜 where
  toFun x := ⟨fun n => (x : ℕ → 𝕜) (n + 1), memℓp_unshift x⟩
  map_add' x y := lp.ext <| funext fun n => by
    change (⇑(x + y)) (n + 1) = ⇑x (n + 1) + ⇑y (n + 1)
    simp
  map_smul' c x := lp.ext <| funext fun n => by
    change (⇑(c • x)) (n + 1) = c • ⇑x (n + 1)
    simp [lp.coeFn_smul]

theorem norm_shiftₗ_le {𝕜 : Type*} [RCLike 𝕜] (x : EllTwo 𝕜) : ‖shiftₗ 𝕜 x‖ ≤ ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp, lp.norm_rpow_eq_tsum hp,
    lp.norm_rpow_eq_tsum hp, ((lp.memℓp (shiftₗ 𝕜 x)).summable hp).tsum_eq_zero_add]
  have h0 : ‖(shiftₗ 𝕜 x : ℕ → 𝕜) 0‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
    change ‖(0 : 𝕜)‖ ^ (2 : ℝ≥0∞).toReal = 0
    rw [norm_zero, Real.zero_rpow hp.ne']
  rw [h0, zero_add]
  exact le_rfl

theorem norm_unshiftₗ_le {𝕜 : Type*} [RCLike 𝕜] (x : EllTwo 𝕜) : ‖unshiftₗ 𝕜 x‖ ≤ ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp, lp.norm_rpow_eq_tsum hp,
    lp.norm_rpow_eq_tsum hp, ((lp.memℓp x).summable hp).tsum_eq_zero_add]
  exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

/-- The unilateral shift `S e_n = e_(n+1)` on `ℓ²`, the test object of row R3. -/
noncomputable def shift (𝕜 : Type*) [RCLike 𝕜] : EllTwo 𝕜 →L[𝕜] EllTwo 𝕜 :=
  (shiftₗ 𝕜).mkContinuous 1 fun x => by rw [one_mul]; exact norm_shiftₗ_le x

/-- The left shift on `ℓ²`, a quasi-inverse of `shift`. -/
noncomputable def unshift (𝕜 : Type*) [RCLike 𝕜] : EllTwo 𝕜 →L[𝕜] EllTwo 𝕜 :=
  (unshiftₗ 𝕜).mkContinuous 1 fun x => by rw [one_mul]; exact norm_unshiftₗ_le x

/-- Evaluation at the coordinate `n` on `ℓ²`. -/
def evalAt (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : EllTwo 𝕜 →ₗ[𝕜] 𝕜 where
  toFun x := x n
  map_add' x y := by simp
  map_smul' c x := by simp [lp.coeFn_smul]

theorem evalAt_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (x : EllTwo 𝕜) : evalAt 𝕜 n x = x n :=
  rfl

theorem unshift_shift {𝕜 : Type*} [RCLike 𝕜] (x : EllTwo 𝕜) : unshift 𝕜 (shift 𝕜 x) = x :=
  lp.ext (funext fun _ => rfl)

theorem shift_unshift_of_mem_ker {𝕜 : Type*} [RCLike 𝕜] (x : EllTwo 𝕜)
    (hx : x ∈ LinearMap.ker (evalAt 𝕜 0)) : shift 𝕜 (unshift 𝕜 x) = x := by
  have hx0 : (x : ℕ → 𝕜) 0 = 0 := LinearMap.mem_ker.mp hx
  refine lp.ext (funext fun n => ?_)
  cases n
  · exact hx0.symm
  · rfl

theorem range_shift {𝕜 : Type*} [RCLike 𝕜] :
    LinearMap.range (shift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜) = LinearMap.ker (evalAt 𝕜 0) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr rfl
  · intro hx
    exact ⟨unshift 𝕜 x, shift_unshift_of_mem_ker x hx⟩

theorem coFG_ker_evalAt_zero {𝕜 : Type*} [RCLike 𝕜] : (LinearMap.ker (evalAt 𝕜 0)).CoFG :=
  LinearMap.ker_coFG_iff_hasFiniteRange.mpr (IsNoetherian.noetherian _)

/-- `ℓ²` is infinite-dimensional: the unit vectors `e_n` are linearly independent. -/
theorem linearIndependent_single {𝕜 : Type*} [RCLike 𝕜] :
    LinearIndependent 𝕜 (fun n : ℕ => (lp.single 2 n (1 : 𝕜) : EllTwo 𝕜)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrArg (evalAt 𝕜 i) hg
  rw [map_sum, map_zero] at this
  simpa [evalAt_apply, Pi.single_apply, hi] using this

theorem not_finite_ellTwo {𝕜 : Type*} [RCLike 𝕜] : ¬ Module.Finite 𝕜 (EllTwo 𝕜) := fun _ =>
  Module.Finite.not_linearIndependent_of_infinite (R := 𝕜) _ linearIndependent_single

/-- `det T` unfolds to `det (ker T) ⊗ (det (H₂ ⧸ range T))^*`.
Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
theorem fredholmDetLine_eq {𝕜 : Type*} [RCLike 𝕜] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] (T : H₁ →L[𝕜] H₂) :
    fredholmDetLine T = (detLine 𝕜 (LinearMap.ker (T : H₁ →ₗ[𝕜] H₂)) ⊗[𝕜]
      Dual 𝕜 (detLine 𝕜 (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂)))) :=
  rfl

/-- Every `det T` is a line over `𝕜`, Fredholm or not.
Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
theorem finrank_fredholmDetLine {𝕜 : Type*} [RCLike 𝕜] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] (T : H₁ →L[𝕜] H₂) :
    finrank 𝕜 (fredholmDetLine T) = 1 :=
  finrank_detLine_tensor_dual 𝕜 _ _

/-- Agreement (not counted): the kernel of `T₀` is a plane, so the kernel's factor of `det T₀` is
taken in degree 2, neither 0 nor 1 nor `finrank 𝕜³ = 3`. -/
theorem finrank_ker_testOperator {𝕜 : Type*} [RCLike 𝕜] :
    finrank 𝕜 (LinearMap.ker
      (testOperator 𝕜 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2))) = 2 := by
  have hproj : (EuclideanSpace.proj (0 : Fin 3) : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 3))) ≠ 0 := by
    intro h
    have := congrArg (fun f : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 3)) =>
      f (EuclideanSpace.single (0 : Fin 3) (1 : 𝕜))) h
    simp at this
  have hrange : finrank 𝕜 (LinearMap.range
      (testOperator 𝕜 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2))) = 1 := by
    rw [testOperator, ContinuousLinearMap.range_smulRight_apply hproj,
      finrank_span_singleton (by simp)]
  have := LinearMap.finrank_range_add_finrank_ker
    (testOperator 𝕜 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2))
  rw [hrange, finrank_euclideanSpace_fin] at this
  omega

/-- Catches the degree `1` on the kernel (`⋀¹` of a plane, rank 2) and
the degree `finrank H₁ = 3` (`⋀³` of a plane is `0`).
Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
theorem finrank_fredholmDetLine_testOperator {𝕜 : Type*} [RCLike 𝕜] :
    finrank 𝕜 (fredholmDetLine (testOperator 𝕜)) = 1 :=
  finrank_fredholmDetLine _

/-- Test (value ≠ fallback): `2 • id` on `ker T₀` acts on `det T₀` by `2 ^ dim ker T₀ = 4`. The
fallback line `⋀^0 (ker T₀) = 𝕜` gives `1`, the degree-1 line gives `2`; the dimension alone cannot
tell the fallback from the top power, this value does.
Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
theorem map_two_smul_ker_testOperator {𝕜 : Type*} [RCLike 𝕜]
    (x : fredholmDetLine (testOperator 𝕜)) :
    TensorProduct.map
      (exteriorPower.map (finrank 𝕜 (LinearMap.ker
          (testOperator 𝕜 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2))))
        ((2 : 𝕜) • LinearMap.id))
      (LinearMap.id : Dual 𝕜 (detLine 𝕜 (EuclideanSpace 𝕜 (Fin 2) ⧸ LinearMap.range
          (testOperator 𝕜 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2)))) →ₗ[𝕜] _)
      x = (4 : 𝕜) • x := by
  have h4 : (2 : 𝕜) ^ finrank 𝕜 (LinearMap.ker
      (testOperator 𝕜 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2))) = 4 := by
    rw [finrank_ker_testOperator]; norm_num
  have h := map_smul_id_detLine_tensor 𝕜
    (LinearMap.ker (testOperator 𝕜 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2)))
    (Dual 𝕜 (detLine 𝕜 (EuclideanSpace 𝕜 (Fin 2) ⧸ LinearMap.range
      (testOperator 𝕜 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2))))) 2 x
  rw [h4] at h
  exact h

/-- Agreement (not counted): the shift is Fredholm, with continuous quasi-inverse the left shift.
-/
theorem isFredholm_shift {𝕜 : Type*} [RCLike 𝕜] : IsFredholm (shift 𝕜) := by
  refine IsFredholm.of_isQuasiInverse (v := unshift 𝕜) (And.intro ?_ ?_)
  · change (unshift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜) ∘ₗ (shift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜) ≈
      LinearMap.id
    rw [show (unshift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜) ∘ₗ (shift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜) =
      LinearMap.id from LinearMap.ext unshift_shift]
  · change (shift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜) ∘ₗ (unshift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜) ≈
      LinearMap.id
    exact LinearMap.FiniteRangeSetoid.equiv_of_eqOn_coFG coFG_ker_evalAt_zero
      fun x hx => shift_unshift_of_mem_ker x hx

/-- Agreement (not counted): the shift is injective, `ker S = 0`. -/
theorem ker_shift {𝕜 : Type*} [RCLike 𝕜] :
    LinearMap.ker (shift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜) = ⊥ :=
  LinearMap.ker_eq_bot_of_injective fun a b h => by
    simpa [unshift_shift] using congrArg (unshift 𝕜) h

/-- Agreement (not counted): the cokernel of the shift is the line spanned by `e_0`. -/
theorem finrank_quotient_range_shift {𝕜 : Type*} [RCLike 𝕜] :
    finrank 𝕜 (EllTwo 𝕜 ⧸ LinearMap.range (shift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜)) = 1 := by
  have hsurj : Function.Surjective (evalAt 𝕜 0) := fun c =>
    ⟨lp.single 2 0 c, lp.single_apply_self (E := fun _ : ℕ => 𝕜) 2 0 c⟩
  rw [(Submodule.quotEquivOfEq _ _ range_shift).finrank_eq,
    ((evalAt 𝕜 0).quotKerEquivOfSurjective hsurj).finrank_eq, finrank_self]

/-- Agreement (not counted): the index of the shift, `dim ker S - dim coker S`, is `-1`. -/
theorem index_shift {𝕜 : Type*} [RCLike 𝕜] :
    (finrank 𝕜 (LinearMap.ker (shift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜)) : ℤ) -
      finrank 𝕜 (EllTwo 𝕜 ⧸ LinearMap.range (shift 𝕜 : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜)) = -1 := by
  rw [ker_shift, finrank_quotient_range_shift, finrank_bot]
  norm_num

/-- The determinant line of the shift is a line, `det {0} ⊗ (det 𝕜 e_0)^*`: the
printed `det {0} = 𝕜` at work. Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
theorem finrank_fredholmDetLine_shift {𝕜 : Type*} [RCLike 𝕜] :
    finrank 𝕜 (fredholmDetLine (shift 𝕜)) = 1 :=
  finrank_fredholmDetLine _

/-- Agreement (not counted): the zero operator on `ℓ²` is not Fredholm (its kernel is `ℓ²`). -/
theorem not_isFredholm_zero {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsFredholm (0 : EllTwo 𝕜 →L[𝕜] EllTwo 𝕜) := by
  intro h
  have hk : FiniteDimensional 𝕜
      (LinearMap.ker ((0 : EllTwo 𝕜 →L[𝕜] EllTwo 𝕜) : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜)) :=
    h.finite_ker
  have htop : LinearMap.ker ((0 : EllTwo 𝕜 →L[𝕜] EllTwo 𝕜) : EllTwo 𝕜 →ₗ[𝕜] EllTwo 𝕜) = ⊤ := by
    ext; simp
  rw [htop] at hk
  exact not_finite_ellTwo (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := EllTwo 𝕜)))

/-- Off the Fredholm operators the line is the junk of the docstring, still a
line: the zero operator on `ℓ²` has infinite-dimensional kernel and cokernel, each contributing
`⋀^0 = 𝕜`. Catches the line guarded by `IsFredholm` (the zero space off Fredholm operators).
Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
theorem finrank_fredholmDetLine_zero {𝕜 : Type*} [RCLike 𝕜] :
    finrank 𝕜 (fredholmDetLine (0 : EllTwo 𝕜 →L[𝕜] EllTwo 𝕜)) = 1 :=
  finrank_fredholmDetLine _

/-- `det T` is the dual of Quillen's line `LinearMap.detLine T =
(det ker T)^* ⊗ det coker T`, through the double dual of `det ker T` and
`(A^* ⊗ B)^* ≃ A^** ⊗ B^*` for lines. Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
noncomputable def fredholmDetLineEquivDual {𝕜 : Type*} [RCLike 𝕜] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] (T : H₁ →L[𝕜] H₂) :
    fredholmDetLine T ≃ₗ[𝕜] Dual 𝕜 (LinearMap.detLine (T : H₁ →ₗ[𝕜] H₂)) :=
  (TensorProduct.congr (Module.evalEquiv 𝕜 (detLine 𝕜 (LinearMap.ker (T : H₁ →ₗ[𝕜] H₂))))
      (LinearEquiv.refl 𝕜 (Dual 𝕜 (detLine 𝕜 (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂)))))).trans
    (TensorProduct.dualDistribEquiv 𝕜 (Dual 𝕜 (detLine 𝕜 (LinearMap.ker (T : H₁ →ₗ[𝕜] H₂))))
      (detLine 𝕜 (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂))))

/-- The comparison with Quillen's line is the canonical pairing,
`(ξ ⊗ ω) (φ ⊗ b) = φ ξ * ω b`. Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
theorem fredholmDetLineEquivDual_tmul {𝕜 : Type*} [RCLike 𝕜] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] (T : H₁ →L[𝕜] H₂)
    (ξ : detLine 𝕜 (LinearMap.ker (T : H₁ →ₗ[𝕜] H₂)))
    (ω : Dual 𝕜 (detLine 𝕜 (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂))))
    (φ : Dual 𝕜 (detLine 𝕜 (LinearMap.ker (T : H₁ →ₗ[𝕜] H₂))))
    (b : detLine 𝕜 (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂))) :
    fredholmDetLineEquivDual T (ξ ⊗ₜ[𝕜] ω) (φ ⊗ₜ[𝕜] b) = φ ξ * ω b := by
  simp only [fredholmDetLineEquivDual, TensorProduct.dualDistribEquiv]
  rfl

/-- For the zero operator on `ℂ`, over `𝕜 = ℂ`, where complex
conjugation is not the identity, the scalars act on `det T` as on the tensor product
`det (ker T) ⊗ (det (coker T))^*`, `c • (ξ ⊗ ω) = (c • ξ) ⊗ ω`, with no conjugation. Both
factors of `det 0 = det ℂ ⊗ (det ℂ)^*` are lines, so `ξ ⊗ ω` can be nonzero. The conjugate
action `c • x := conj c • x` (the dual read conjugate-linearly) fails here at `c = I`.
Second conjunct (value ≠ fallback): `ker 0 = ℂ` is a line, so `I • id` on it acts
on `det 0 = ⋀¹ ℂ ⊗ (det ℂ)^*` by `I ^ 1 = I`. The fallback `⋀^0 (ker 0) = ℂ` gives `1`, and the
conjugate action reads the right side as `-I • x`.
Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
theorem smul_tmul_fredholmDetLine_zero_complex (c : ℂ)
    (ξ : detLine ℂ (LinearMap.ker ((0 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ)))
    (ω : Dual ℂ (detLine ℂ (ℂ ⧸ LinearMap.range ((0 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ)))) :
    (c • (show fredholmDetLine (0 : ℂ →L[ℂ] ℂ) from ξ ⊗ₜ[ℂ] ω) :
      fredholmDetLine (0 : ℂ →L[ℂ] ℂ)) =
      (show fredholmDetLine (0 : ℂ →L[ℂ] ℂ) from (c • ξ) ⊗ₜ[ℂ] ω) ∧
    ∀ x : fredholmDetLine (0 : ℂ →L[ℂ] ℂ),
      (show fredholmDetLine (0 : ℂ →L[ℂ] ℂ) from TensorProduct.map
        (exteriorPower.map (finrank ℂ (LinearMap.ker ((0 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ)))
          (Complex.I • LinearMap.id))
        (LinearMap.id : Dual ℂ (detLine ℂ (ℂ ⧸ LinearMap.range
          ((0 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ))) →ₗ[ℂ] _) x) = Complex.I • x := by
  refine ⟨rfl, fun x => ?_⟩
  have hI : Complex.I ^ finrank ℂ (LinearMap.ker ((0 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ)) = Complex.I := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero, finrank_top, finrank_self,
      pow_one]
  have h := map_smul_id_detLine_tensor ℂ (LinearMap.ker ((0 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ))
    (Dual ℂ (detLine ℂ (ℂ ⧸ LinearMap.range ((0 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ)))) Complex.I x
  rw [hI] at h
  exact h

/-- Agreement (decision 1c, not counted): for closed range the cokernel `H₂ ⧸ range T` is the
orthogonal complement `(range T)ᗮ`. -/
noncomputable def quotientRangeEquivOrthogonal {𝕜 : Type*} [RCLike 𝕜] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] (T : H₁ →L[𝕜] H₂)
    (hT : IsClosed (LinearMap.range (T : H₁ →ₗ[𝕜] H₂) : Set H₂)) :
    (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂)) ≃ₗ[𝕜] (LinearMap.range (T : H₁ →ₗ[𝕜] H₂))ᗮ :=
  haveI : CompleteSpace (LinearMap.range (T : H₁ →ₗ[𝕜] H₂)) := hT.completeSpace_coe
  Submodule.quotientEquivOfIsCompl _ _ (Submodule.isCompl_orthogonal _)

/-- Agreement (decision 1c, not counted): for every Fredholm `T`, the cokernel `H₂ ⧸ range T` is
`(range T)ᗮ`. -/
noncomputable def quotientRangeEquivOrthogonalOfIsFredholm {𝕜 : Type*} [RCLike 𝕜]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] (T : H₁ →L[𝕜] H₂)
    (h : IsFredholm T) :
    (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂)) ≃ₗ[𝕜] (LinearMap.range (T : H₁ →ₗ[𝕜] H₂))ᗮ :=
  quotientRangeEquivOrthogonal T h.isClosed_range

end ContinuousLinearMap.FredholmDetLineSanity

