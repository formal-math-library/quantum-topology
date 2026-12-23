import Canon.Analysis.VonNeumannAlgebra.Subfactor.CentralVector
import Mathlib.Algebra.Ring.Center
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
Tests for the central vectors of a bimodule.
-/

namespace Submodule.CentralVectorsSanity

/-- In a ring, as a bimodule over itself by left and right multiplication, an element is central
exactly when it commutes with every element. -/
theorem mem_centralVectors_ring_iff {R : Type*} [Ring R] (b : R) :
    b ∈ Submodule.centralVectors R ℤ R ↔ ∀ r : R, r * b = b * r :=
  Iff.rfl

/-- The central vectors of a ring over itself are its centre. -/
theorem coe_centralVectors_ring {R : Type*} [Ring R] :
    (Submodule.centralVectors R ℤ R : Set R) = Set.center R := by
  ext b
  rw [SetLike.mem_coe, mem_centralVectors_ring_iff, Semigroup.mem_center_iff]

/-- In a commutative ring every element is central. -/
theorem centralVectors_commRing {R : Type*} [CommRing R] :
    Submodule.centralVectors R R R = ⊤ :=
  eq_top_iff.2 fun b _ r => mul_comm r b

/-- The identity matrix is a central vector of the matrix ring over itself. -/
theorem one_mem_centralVectors_matrix :
    (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈
      Submodule.centralVectors (Matrix (Fin 2) (Fin 2) ℚ) ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun r => (mul_one r).trans (one_mul r).symm

/-- The matrix unit `E₁₂` is not a central vector of the matrix ring over itself: it does not
commute with `E₁₁`. -/
theorem single_notMem_centralVectors_matrix :
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) ∉
      Submodule.centralVectors (Matrix (Fin 2) (Fin 2) ℚ) ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have h1 := congrFun (congrFun (h (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))) 0) 1
  simp [Matrix.single, Matrix.mul_apply] at h1

/-- The central vectors of the `2 × 2` matrices over themselves are the scalar matrices. -/
theorem centralVectors_matrix_eq_span_one :
    Submodule.centralVectors (Matrix (Fin 2) (Fin 2) ℚ) ℚ (Matrix (Fin 2) (Fin 2) ℚ) =
      Submodule.span ℚ {1} := by
  ext b
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := Matrix.mem_range_scalar_of_commute_single (M := b)
      fun i j _ => (h (Matrix.single i j 1))
    exact ⟨c, by rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]⟩
  · rintro ⟨c, rfl⟩ r
    show r * c • (1 : Matrix (Fin 2) (Fin 2) ℚ) = c • (1 : Matrix (Fin 2) (Fin 2) ℚ) * r
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- The central vectors are closed under sums and under the scalars that commute with both
actions. -/
theorem add_smul_mem_centralVectors {R S B : Type*} [Semiring S] [AddCommMonoid B] [Module S B]
    [DistribSMul R B] [DistribSMul Rᵐᵒᵖ B] [SMulCommClass R S B] [SMulCommClass Rᵐᵒᵖ S B]
    {a b : B} (ha : a ∈ Submodule.centralVectors R S B) (hb : b ∈ Submodule.centralVectors R S B)
    (s : S) (r : R) : r • (a + s • b) = MulOpposite.op r • (a + s • b) :=
  (Submodule.centralVectors R S B).add_mem ha ((Submodule.centralVectors R S B).smul_mem s hb) r

/-- The `N`-central vectors of the relative tensor power of `M` over `N` are the central vectors
of that `N`–`N` bimodule. -/
theorem centralVectorSpace_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (h : N ≤ M) (k : ℕ) [NeZero k] :
    VonNeumannAlgebra.centralVectorSpace h k =
      Submodule.centralVectors N.toStarSubalgebra ℂ (VonNeumannAlgebra.RelTensorPow h k) :=
  rfl

end Submodule.CentralVectorsSanity

namespace VonNeumannAlgebra.RelTensorPowSanity

open Function RelTensorPow

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The balancing relation of the relative tensor power: an element of `N` moves from the right of
one factor to the left of the next one. -/
theorem tmul_update_mul (h : N ≤ M) {k : ℕ} (x : Fin k → M.toStarSubalgebra) (i j : Fin k)
    (hij : (j : ℕ) = i + 1) (n : N.toStarSubalgebra) :
    (tmul h (update x i (x i * inclusion h n)) : RelTensorPow h k) =
      tmul h (update x j (inclusion h n * x j)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨x, i, j, n, hij, rfl⟩)

/-- Over `M` itself the relative tensor square is balanced over all of `M`: `a ⊗ b = 1 ⊗ a b`. -/
theorem tmul_self_eq (hM : M ≤ M) (a b : M.toStarSubalgebra) :
    (tmul hM ![a, b] : RelTensorPow hM 2) = tmul hM ![1, a * b] := by
  have h := tmul_update_mul hM ![1, b] 0 1 rfl a
  have e : inclusion hM a = a := rfl
  rw [e] at h
  convert h using 2
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp

/-- There is no balancing relation on a single factor. -/
theorem balancingSubmodule_one (h : N ≤ M) : balancingSubmodule h 1 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro t ⟨x, i, j, n, hij, -⟩
  omega

/-- The relative tensor power with one factor is `M`: `x ↦ x` on pure tensors. -/
theorem exists_linearEquiv_one (h : N ≤ M) :
    ∃ e : RelTensorPow h 1 ≃ₗ[ℂ] M.toStarSubalgebra, ∀ x, e (tmul h x) = x 0 :=
  ⟨(Submodule.quotEquivOfEqBot _ (balancingSubmodule_one h)).trans
      (PiTensorProduct.subsingletonEquiv 0), fun x => by
    simp [tmul, PiTensorProduct.subsingletonEquiv_apply_tprod]⟩

/-- Multiplication `x ⊗ y ↦ x y` is well defined on the relative tensor square. -/
theorem exists_mulMap_two (h : N ≤ M) :
    ∃ μ : RelTensorPow h 2 →ₗ[ℂ] M.toStarSubalgebra, ∀ x, μ (tmul h x) = x 0 * x 1 := by
  refine ⟨Submodule.liftQ _ (PiTensorProduct.lift
    (MultilinearMap.mkPiAlgebraFin ℂ 2 M.toStarSubalgebra)) (Submodule.span_le.2 ?_), fun x => ?_⟩
  · rintro t ⟨x, i, j, n, hij, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, PiTensorProduct.lift.tprod,
      PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply,
      MultilinearMap.mkPiAlgebraFin_apply, sub_eq_zero]
    fin_cases i <;> fin_cases j <;> simp at hij
    simp [List.ofFn_succ, mul_assoc]
  · change PiTensorProduct.lift _ (PiTensorProduct.tprod ℂ x) = _
    rw [PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply]
    simp [List.ofFn_succ]

/-- Multiplication `x ⊗ y ⊗ z ↦ x y z` is well defined on the relative tensor cube: only
neighbouring factors are balanced. -/
theorem exists_mulMap_three (h : N ≤ M) :
    ∃ μ : RelTensorPow h 3 →ₗ[ℂ] M.toStarSubalgebra, ∀ x, μ (tmul h x) = x 0 * x 1 * x 2 := by
  refine ⟨Submodule.liftQ _ (PiTensorProduct.lift
    (MultilinearMap.mkPiAlgebraFin ℂ 3 M.toStarSubalgebra)) (Submodule.span_le.2 ?_), fun x => ?_⟩
  · rintro t ⟨x, i, j, n, hij, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, PiTensorProduct.lift.tprod,
      PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply,
      MultilinearMap.mkPiAlgebraFin_apply, sub_eq_zero]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [List.ofFn_succ, mul_assoc]
  · change PiTensorProduct.lift _ (PiTensorProduct.tprod ℂ x) = _
    rw [PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply]
    simp [List.ofFn_succ, mul_assoc]

/-- The relative tensor square does not collapse: `1 ⊗ 1 ≠ 0` on a non-zero Hilbert space. -/
theorem tmul_one_ne_zero [Nontrivial H] (h : N ≤ M) :
    (tmul h (fun _ : Fin 2 => (1 : M.toStarSubalgebra)) : RelTensorPow h 2) ≠ 0 := by
  obtain ⟨μ, hμ⟩ := exists_mulMap_two h
  intro h0
  have h1 := hμ (fun _ => 1)
  rw [h0, map_zero, mul_one] at h1
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h2 := congrArg (fun a : M.toStarSubalgebra => (a : H →L[ℂ] H) v) h1
  simp at h2
  exact hv h2.symm

/-- The left action of `M` on the relative tensor power multiplies the first factor. -/
theorem smul_tmul (h : N ≤ M) {k : ℕ} [NeZero k] (m : M.toStarSubalgebra)
    (x : Fin k → M.toStarSubalgebra) :
    (m • tmul h x : RelTensorPow h k) = tmul h (update x 0 (m * x 0)) :=
  leftMul_apply_tmul h m x

/-- The right action of `M` on the relative tensor power multiplies the last factor. -/
theorem op_smul_tmul (h : N ≤ M) {k : ℕ} [NeZero k] (m : M.toStarSubalgebra)
    (x : Fin k → M.toStarSubalgebra) :
    (MulOpposite.op m • tmul h x : RelTensorPow h k) =
      tmul h (update x ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩
        (x ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩ * m)) :=
  rightMul_apply_tmul h m x

/-- An element `p` of `M` commuting with `N` may be put between the two factors:
`x ⊗ y ↦ x p y` is well defined on the relative tensor square over `N`. -/
theorem exists_sandwichMap_two (h : N ≤ M) (p : M.toStarSubalgebra)
    (hp : ∀ n : N.toStarSubalgebra, p * inclusion h n = inclusion h n * p) :
    ∃ μ : RelTensorPow h 2 →ₗ[ℂ] M.toStarSubalgebra, ∀ x, μ (tmul h x) = x 0 * p * x 1 := by
  refine ⟨Submodule.liftQ _ (PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin ℂ 2 M.toStarSubalgebra).compLinearMap
      ![LinearMap.mulRight ℂ p, LinearMap.id])) (Submodule.span_le.2 ?_), fun x => ?_⟩
  · rintro t ⟨x, i, j, n, hij, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, PiTensorProduct.lift.tprod,
      PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
      MultilinearMap.mkPiAlgebraFin_apply, sub_eq_zero]
    fin_cases i <;> fin_cases j <;> simp at hij
    simp [List.ofFn_succ, ← hp n, mul_assoc]
  · change PiTensorProduct.lift _ (PiTensorProduct.tprod ℂ x) = _
    rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply]
    simp [List.ofFn_succ]

/-- The Hilbert space `ℂ²`. -/
abbrev E2 := EuclideanSpace ℂ (Fin 2)

/-- All bounded operators on `ℂ²`, as a von Neumann algebra. -/
noncomputable def allOps : VonNeumannAlgebra E2 where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    have h : ∀ x, x ∈ (⊤ : StarSubalgebra ℂ (E2 →L[ℂ] E2)).carrier := fun x =>
      StarSubalgebra.mem_top
    refine Set.eq_of_subset_of_subset (fun x _ => h x) (fun x _ => ?_)
    exact Set.mem_centralizer_iff.mpr fun m hm => (Set.mem_centralizer_iff.mp hm x (h x)).symm

/-- The centre of the operators on `ℂ²`: the operators commuting with every operator. -/
noncomputable def centre : VonNeumannAlgebra E2 := allOps.commutant

theorem centre_le : centre ≤ allOps := fun _ _ => StarSubalgebra.mem_top

/-- The matrix unit `E₁₁`. -/
noncomputable def opA : allOps.toStarSubalgebra :=
  ⟨(EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℂ] ℂ).smulRight (EuclideanSpace.single 0 1),
    StarSubalgebra.mem_top⟩

/-- The matrix unit `E₁₂`. -/
noncomputable def opB : allOps.toStarSubalgebra :=
  ⟨(EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℂ] ℂ).smulRight (EuclideanSpace.single 0 1),
    StarSubalgebra.mem_top⟩

/-- Over the centre of the operators on `ℂ²` the relative tensor square is not balanced over all
operators: `E₁₂ ⊗ 1 ≠ 1 ⊗ E₁₂`, although the two agree over `M` itself (`tmul_self_eq`). -/
theorem tmul_centre_ne :
    (tmul centre_le ![opB, 1] : RelTensorPow centre_le 2) ≠ tmul centre_le ![1, opB] := by
  obtain ⟨μ, hμ⟩ := exists_sandwichMap_two centre_le opA fun n => by
    have hn : (n : E2 →L[ℂ] E2) ∈ allOps.commutant := n.2
    rw [mem_commutant_iff] at hn
    exact Subtype.ext (hn _ opA.2)
  intro h0
  have h1 := congrArg μ h0
  rw [hμ, hμ] at h1
  have h4 := congrArg (fun t : allOps.toStarSubalgebra =>
    ((t : E2 →L[ℂ] E2) (EuclideanSpace.single 1 1)) 0) h1
  simp [opA, opB] at h4

/-- The scalar operators lie in the centre. -/
theorem algebraMap_mem_centre (c : ℂ) : algebraMap ℂ (E2 →L[ℂ] E2) c ∈ centre := by
  change _ ∈ allOps.commutant
  rw [mem_commutant_iff]
  exact fun g _ => (Algebra.commutes c g).symm

/-- The matrix unit `E₁₂` does not lie in the centre, which is thus smaller than the algebra of
all operators. -/
theorem opB_notMem_centre : (opB : E2 →L[ℂ] E2) ∉ centre := by
  intro hn
  change _ ∈ allOps.commutant at hn
  rw [mem_commutant_iff] at hn
  have h1 := hn _ opA.2
  have h4 := congrArg (fun t : E2 →L[ℂ] E2 => (t (EuclideanSpace.single 1 1)) 0) h1
  simp [opA, opB] at h4

end VonNeumannAlgebra.RelTensorPowSanity

namespace VonNeumannAlgebra.BimoduleSanity

open Function RelTensorPow RelTensorPowSanity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- With one factor the relative tensor power is `M` as a bimodule over itself: under `x ↦ x`
the left action is multiplication on the left and the right action multiplication on the right. -/
theorem exists_linearEquiv_one_leftMul_rightMul (h : N ≤ M) :
    ∃ e : RelTensorPow h 1 ≃ₗ[ℂ] M.toStarSubalgebra, (∀ x, e (tmul h x) = x 0) ∧
      (∀ m t, e (leftMul h m t) = m * e t) ∧ ∀ m t, e (rightMul h m t) = e t * m := by
  obtain ⟨e, he⟩ := exists_linearEquiv_one h
  refine ⟨e, he, fun m t => ?_, fun m t => ?_⟩
  · have key : (e : RelTensorPow h 1 →ₗ[ℂ] M.toStarSubalgebra).comp (leftMul h m) =
        (LinearMap.mulLeft ℂ m).comp (e : RelTensorPow h 1 →ₗ[ℂ] M.toStarSubalgebra) :=
      hom_ext_tmul h fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, leftMul_apply_tmul, he,
          update_self, LinearMap.mulLeft_apply]
    exact LinearMap.congr_fun key t
  · have key : (e : RelTensorPow h 1 →ₗ[ℂ] M.toStarSubalgebra).comp (rightMul h m) =
        (LinearMap.mulRight ℂ m).comp (e : RelTensorPow h 1 →ₗ[ℂ] M.toStarSubalgebra) :=
      hom_ext_tmul h fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rightMul_apply_tmul, he,
          LinearMap.mulRight_apply]
        rfl
    exact LinearMap.congr_fun key t

/-- The multiplication map `x ⊗ y ↦ x y` of the relative tensor square is a map of
`M`–`M` bimodules for the two actions. -/
theorem exists_mulMap_two_leftMul_rightMul (h : N ≤ M) :
    ∃ μ : RelTensorPow h 2 →ₗ[ℂ] M.toStarSubalgebra, (∀ x, μ (tmul h x) = x 0 * x 1) ∧
      (∀ m t, μ (leftMul h m t) = m * μ t) ∧ ∀ m t, μ (rightMul h m t) = μ t * m := by
  obtain ⟨μ, hμ⟩ := exists_mulMap_two h
  refine ⟨μ, hμ, fun m t => ?_, fun m t => ?_⟩
  · have key : μ.comp (leftMul h m) = (LinearMap.mulLeft ℂ m).comp μ :=
      hom_ext_tmul h fun x => by
        simp only [LinearMap.comp_apply, leftMul_apply_tmul, hμ, update_self,
          LinearMap.mulLeft_apply, mul_assoc]
        rfl
    exact LinearMap.congr_fun key t
  · have key : μ.comp (rightMul h m) = (LinearMap.mulRight ℂ m).comp μ :=
      hom_ext_tmul h fun x => by
        simp only [LinearMap.comp_apply, rightMul_apply_tmul, hμ, LinearMap.mulRight_apply,
          mul_assoc]
        rfl
    exact LinearMap.congr_fun key t

/-- The left action is multiplicative. -/
theorem leftMul_mul_apply (h : N ≤ M) {k : ℕ} [NeZero k] (m m' : M.toStarSubalgebra)
    (t : RelTensorPow h k) : leftMul h (m * m') t = leftMul h m (leftMul h m' t) :=
  LinearMap.congr_fun (leftMul_mul h m m') t

/-- The right action reverses products. -/
theorem rightMul_mul_apply (h : N ≤ M) {k : ℕ} [NeZero k] (a b : M.toStarSubalgebra)
    (t : RelTensorPow h k) : rightMul h (a * b) t = rightMul h b (rightMul h a t) :=
  LinearMap.congr_fun (rightMul_mul h a b) t

/-- The left and the right action commute. -/
theorem leftMul_rightMul_comm (h : N ≤ M) {k : ℕ} [NeZero k] (m m' : M.toStarSubalgebra)
    (t : RelTensorPow h k) : leftMul h m (rightMul h m' t) = rightMul h m' (leftMul h m t) :=
  LinearMap.congr_fun (leftMul_comm_rightMul h m m') t

/-- A pure tensor is linear in each factor. -/
theorem tmul_update_smul (h : N ≤ M) {k : ℕ} (x : Fin k → M.toStarSubalgebra) (i : Fin k)
    (c : ℂ) (v : M.toStarSubalgebra) :
    (tmul h (update x i (c • v)) : RelTensorPow h k) = c • tmul h (update x i v) :=
  congrArg Submodule.Quotient.mk ((PiTensorProduct.tprod ℂ).map_update_smul x i c v)

/-- The left action is complex linear in the acting element. -/
theorem leftMul_smul (h : N ≤ M) {k : ℕ} [NeZero k] (c : ℂ) (m : M.toStarSubalgebra)
    (t : RelTensorPow h k) : leftMul h (c • m) t = c • leftMul h m t := by
  have key : leftMul h (k := k) (c • m) = c • leftMul h m :=
    hom_ext_tmul h fun x => by
      rw [LinearMap.smul_apply, leftMul_apply_tmul, leftMul_apply_tmul, smul_mul_assoc,
        tmul_update_smul]
  exact LinearMap.congr_fun key t

/-- The right action is complex linear in the acting element. -/
theorem rightMul_smul (h : N ≤ M) {k : ℕ} [NeZero k] (c : ℂ) (m : M.toStarSubalgebra)
    (t : RelTensorPow h k) : rightMul h (c • m) t = c • rightMul h m t := by
  have key : rightMul h (k := k) (c • m) = c • rightMul h m :=
    hom_ext_tmul h fun x => by
      rw [LinearMap.smul_apply, rightMul_apply_tmul, rightMul_apply_tmul, mul_smul_comm,
        tmul_update_smul]
  exact LinearMap.congr_fun key t

/-- In `1 ⊗ ⋯ ⊗ 1` an element of `N` may sit in any factor. -/
theorem tmul_update_one (h : N ≤ M) {k : ℕ} [NeZero k] (n : N.toStarSubalgebra) (i : Fin k) :
    (tmul h (update (fun _ : Fin k => (1 : M.toStarSubalgebra)) i (inclusion h n)) :
      RelTensorPow h k) = tmul h (update (fun _ => 1) 0 (inclusion h n)) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega)]
    have key := tmul_update_mul h (fun _ : Fin k => (1 : M.toStarSubalgebra))
      ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl n
    rw [one_mul, mul_one] at key
    exact key.symm

/-- The vector `1 ⊗ ⋯ ⊗ 1` is central for `N`, whatever the number of factors. -/
theorem tmul_one_mem_centralVectorSpace (h : N ≤ M) (k : ℕ) [NeZero k] :
    (tmul h fun _ : Fin k => (1 : M.toStarSubalgebra)) ∈
      centralVectorSpace (N := N) (M := M) h k := by
  intro n
  change leftMul h (inclusion h n) (tmul h fun _ => 1) =
    rightMul h (inclusion h n) (tmul h fun _ => 1)
  rw [leftMul_apply_tmul, rightMul_apply_tmul, mul_one, one_mul, tmul_update_one h n ⟨k - 1, _⟩]

/-- With one factor the central vectors are the elements of `M` commuting with `N`: the
relative commutant of `N` in `M`. -/
theorem exists_linearEquiv_one_mem_centralVectorSpace_iff (h : N ≤ M) :
    ∃ e : RelTensorPow h 1 ≃ₗ[ℂ] M.toStarSubalgebra, (∀ x, e (tmul h x) = x 0) ∧
      ∀ t, t ∈ centralVectorSpace (N := N) (M := M) h 1 ↔
        ∀ n : N.toStarSubalgebra, inclusion h n * e t = e t * inclusion h n := by
  obtain ⟨e, he, hl, hr⟩ := exists_linearEquiv_one_leftMul_rightMul h
  refine ⟨e, he, fun t => ⟨fun ht n => ?_, fun ht n => ?_⟩⟩
  · rw [← hl, ← hr]
    exact congrArg e (ht n)
  · change leftMul h (inclusion h n) t = rightMul h (inclusion h n) t
    apply e.injective
    rw [hl, hr, ht n]

/-- For the matrix units of the operators on `ℂ²`: `E₁₁ E₁₂ = E₁₂`. -/
theorem opA_mul_opB : opA * opB = opB := by
  apply Subtype.ext
  ext v i
  simp [opA, opB]

/-- For the matrix units of the operators on `ℂ²`: `E₁₂ E₁₁ = 0`. -/
theorem opB_mul_opA : opB * opA = 0 := by
  apply Subtype.ext
  ext v i
  simp [opA, opB]

/-- A computed left action over the centre of the operators on `ℂ²`:
`E₁₁ · (E₁₂ ⊗ 1) = E₁₂ ⊗ 1`. -/
theorem leftMul_opA_tmul :
    leftMul centre_le opA (tmul centre_le ![opB, 1]) = tmul centre_le ![opB, 1] := by
  rw [leftMul_apply_tmul]
  congr 1
  ext i
  fin_cases i <;> simp [opA_mul_opB]

/-- A computed right action over the centre of the operators on `ℂ²`:
`(1 ⊗ E₁₂) · E₁₁ = 0`, while the left action of `E₁₁` fixes `E₁₂ ⊗ 1`. -/
theorem rightMul_opA_tmul :
    rightMul centre_le opA (tmul centre_le ![1, opB]) = 0 := by
  rw [rightMul_apply_tmul]
  have e : update ![1, opB] (⟨2 - 1, Nat.sub_one_lt (NeZero.ne 2)⟩ : Fin 2)
      ((![1, opB] : Fin 2 → allOps.toStarSubalgebra) ⟨2 - 1, Nat.sub_one_lt (NeZero.ne 2)⟩ *
        opA) = update ![1, opB] 1 0 := by
    ext i
    fin_cases i <;> simp [opB_mul_opA]
  rw [e]
  exact congrArg Submodule.Quotient.mk ((PiTensorProduct.tprod ℂ).map_update_zero ![1, opB] 1)

/-- Over the centre of the operators on `ℂ²` the two actions of `E₁₂` on `1 ⊗ 1` differ:
this vector is central for the centre (`tmul_one_mem_centralVectorSpace`), not for all
operators. -/
theorem leftMul_opB_ne_rightMul_opB :
    leftMul centre_le opB (tmul centre_le ![1, 1]) ≠
      rightMul centre_le opB (tmul centre_le ![1, 1]) := by
  rw [leftMul_apply_tmul, rightMul_apply_tmul]
  intro h0
  refine tmul_centre_ne ?_
  convert h0 using 2
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp

/-- Over the algebra of all operators on `ℂ²` itself, with one factor, the matrix unit `E₁₂` is
not a central vector: it does not commute with `E₁₁`. -/
theorem tmul_opB_notMem_centralVectorSpace :
    (tmul (le_refl allOps) ![opB] : RelTensorPow (le_refl allOps) 1) ∉
      centralVectorSpace (le_refl allOps) 1 := by
  obtain ⟨e, he, hc⟩ := exists_linearEquiv_one_mem_centralVectorSpace_iff (le_refl allOps)
  intro hmem
  have h1 := (hc _).1 hmem opA
  rw [he] at h1
  have e1 : inclusion (le_refl allOps) opA = opA := rfl
  rw [e1] at h1
  change opA * opB = opB * opA at h1
  rw [opA_mul_opB, opB_mul_opA] at h1
  have h4 := congrArg (fun t : allOps.toStarSubalgebra =>
    ((t : E2 →L[ℂ] E2) (EuclideanSpace.single 1 1)) 0) h1
  simp [opB] at h4

/-- Over the centre of the operators on `ℂ²`, with one factor, the same matrix unit `E₁₂` is a
central vector: the central vectors depend on the subalgebra `N`. -/
theorem tmul_opB_mem_centralVectorSpace_centre :
    (tmul centre_le ![opB] : RelTensorPow centre_le 1) ∈ centralVectorSpace centre_le 1 := by
  obtain ⟨e, he, hc⟩ := exists_linearEquiv_one_mem_centralVectorSpace_iff centre_le
  refine (hc _).2 fun n => ?_
  rw [he]
  have hn : (n : E2 →L[ℂ] E2) ∈ allOps.commutant := n.2
  rw [mem_commutant_iff] at hn
  exact Subtype.ext (hn _ opB.2).symm

end VonNeumannAlgebra.BimoduleSanity

namespace VonNeumannAlgebra.RelativeCommutantSanity

open Function RelTensorPow RelTensorPowSanity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The source's example `V₁`: the `N`-central vectors of the one-fold relative tensor power,
which is `M` as an `N`–`N` bimodule, are the elements of `M` commuting with `N`, the relative
commutant `N' ∩ M`. -/
theorem tmul_mem_centralVectors_one_iff (h : N ≤ M) (x : Fin 1 → M.toStarSubalgebra) :
    tmul h x ∈ Submodule.centralVectors N.toStarSubalgebra ℂ (RelTensorPow h 1) ↔
      ∀ n : N.toStarSubalgebra, inclusion h n * x 0 = x 0 * inclusion h n := by
  obtain ⟨e, he⟩ := exists_linearEquiv_one h
  have hl (n : N.toStarSubalgebra) : (n • tmul h x : RelTensorPow h 1) =
      tmul h (update x 0 (inclusion h n * x 0)) := leftMul_apply_tmul h (inclusion h n) x
  have hr (n : N.toStarSubalgebra) : (MulOpposite.op n • tmul h x : RelTensorPow h 1) =
      tmul h (update x 0 (x 0 * inclusion h n)) := rightMul_apply_tmul h (inclusion h n) x
  refine forall_congr' fun n => ?_
  rw [hl, hr, ← e.injective.eq_iff, he, he, update_self, update_self]

/-- The operators on `ℂ²` commuting with the matrix unit `E₁₁` and with its adjoint: the diagonal
matrices, a von Neumann algebra. -/
noncomputable def diag : VonNeumannAlgebra E2 where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ {(opA : E2 →L[ℂ] E2)}
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

theorem diag_le : diag ≤ allOps := fun _ _ => StarSubalgebra.mem_top

theorem star_opA : star (opA : E2 →L[ℂ] E2) = opA := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp [opA, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, mul_comm]

theorem mem_diag_iff (x : E2 →L[ℂ] E2) : x ∈ diag ↔ (opA : E2 →L[ℂ] E2) * x = x * opA := by
  change x ∈ Set.centralizer ({(opA : E2 →L[ℂ] E2)} ∪ star {(opA : E2 →L[ℂ] E2)}) ↔ _
  rw [Set.star_singleton, star_opA, Set.union_self, Set.mem_centralizer_iff]
  simp

/-- Over the diagonal matrices `D`, neither the centre nor everything, the diagonal matrix unit
`E₁₁` is a `D`-central vector of the bimodule of all operators on `ℂ²`. -/
theorem tmul_opA_mem_centralVectors_diag :
    tmul diag_le ![opA] ∈
      Submodule.centralVectors diag.toStarSubalgebra ℂ (RelTensorPow diag_le 1) := by
  refine (tmul_mem_centralVectors_one_iff diag_le ![opA]).2 fun n => ?_
  exact Subtype.ext ((mem_diag_iff _).1 n.2).symm

/-- Over the diagonal matrices the matrix unit `E₁₂` is not a central vector: it does not commute
with the diagonal matrix `E₁₁`. -/
theorem tmul_opB_notMem_centralVectors_diag :
    tmul diag_le ![opB] ∉
      Submodule.centralVectors diag.toStarSubalgebra ℂ (RelTensorPow diag_le 1) := by
  intro hc
  have h1 := (tmul_mem_centralVectors_one_iff diag_le ![opB]).1 hc
    ⟨opA, (mem_diag_iff _).2 rfl⟩
  have h4 := congrArg (fun t : allOps.toStarSubalgebra =>
    ((t : E2 →L[ℂ] E2) (EuclideanSpace.single 1 1)) 0) h1
  simp [opA, opB, inclusion] at h4

end VonNeumannAlgebra.RelativeCommutantSanity
