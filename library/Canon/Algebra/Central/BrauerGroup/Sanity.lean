import Canon.Algebra.Central.BrauerGroup
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section

universe u

open Module
open scoped TensorProduct Quaternion

namespace BrauerGroupSanity

/-- `M_1(A) ≅ A` for any index type with one element, with the ambient `Fintype` and
`DecidableEq` instances (Mathlib's `Matrix.uniqueAlgEquiv` fixes its own). -/
def uniqueEquiv (R A m : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Fintype m]
    [DecidableEq m] [Unique m] : Matrix m m A ≃ₐ[R] A where
  toFun M := M default default
  invFun a := Matrix.diagonal fun _ => a
  left_inv M := by
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    simp
  right_inv a := by simp
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' r := by simp [Matrix.algebraMap_matrix_apply]

/-- `M_2(ℚ)` is a simple `ℚ`-algebra that is not a division algebra.
Catalogue: nt-def-simple-algebra. -/
theorem isSimpleRing_matrix_not_isDivisionRing :
    IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) ∧ ¬ IsDivisionRing (Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have hne : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 := fun h0 => by
    simpa using congrFun (congrFun h0 0) 0
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (h.isUnit_of_ne_zero hne)
  simp [Matrix.det_fin_two] at hu

/-- An `ℝ`-algebra isomorphism `ℍ ≅ M_n(D)` with `D` nontrivial forces `n ≤ 1`, since
`M_n(D)` has zero divisors for `n ≥ 2` and `ℍ` is a division ring. -/
theorem quaternion_matrix_le_one {D : Type*} [Ring D] [Nontrivial D] [Algebra ℝ D] {n : ℕ}
    (e : ℍ[ℝ] ≃ₐ[ℝ] Matrix (Fin n) (Fin n) D) : n ≤ 1 := by
  by_contra hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hz : e.symm (Matrix.single i0 i0 1) * e.symm (Matrix.single i1 i1 1) = 0 := by
    rw [← map_mul, Matrix.single_mul_single_of_ne (h := h01), map_zero]
  rcases mul_eq_zero.1 hz with h | h
  · simpa using congrFun (congrFun ((map_eq_zero_iff _ e.symm.injective).1 h) i0) i0
  · simpa using congrFun (congrFun ((map_eq_zero_iff _ e.symm.injective).1 h) i1) i1

/-- `M_{n+1}(k)` is split, via the identity isomorphism.
Catalogue: nt-def-splitting-field. -/
theorem isSplit_matrix (k : Type*) [Field k] (n : ℕ) :
    Algebra.IsSplit k (Matrix (Fin (n + 1)) (Fin (n + 1)) k) :=
  ⟨n + 1, n.succ_ne_zero, ⟨AlgEquiv.refl⟩⟩

/-- Degenerate case: the zero algebra `M_0(ℚ)` is not split (split requires `n ≥ 1`).
Catalogue: nt-def-splitting-field. -/
theorem not_isSplit_zero : ¬ Algebra.IsSplit ℚ (Matrix (Fin 0) (Fin 0) ℚ) := by
  rintro ⟨n, hn, ⟨e⟩⟩
  have h := e.toLinearEquiv.finrank_eq
  simp [Module.finrank_matrix] at h
  omega

/-- Non-instance: Hamilton's quaternions `ℍ` (dimension `4 = 2²`) are not split over `ℝ`.
Catalogue: nt-def-splitting-field. -/
theorem not_isSplit_quaternion : ¬ Algebra.IsSplit ℝ ℍ[ℝ] := by
  rintro ⟨n, hn, ⟨e⟩⟩
  have h1 := quaternion_matrix_le_one e
  have h := e.toLinearEquiv.finrank_eq
  rw [Quaternion.finrank_eq_four, Module.finrank_matrix, Module.finrank_self] at h
  simp only [Fintype.card_fin, Nat.mul_one] at h
  have : n = 1 := by omega
  subst this
  omega

/-- Characterisation, easiest instance: `ℂ` splits `ℝ` (`ℂ ⊗_ℝ ℝ ≅ M_1(ℂ)` as `ℂ`-algebras,
although not as `ℝ`-algebras).
Catalogue: nt-def-splitting-field. -/
theorem isSplitBy_real_complex : Algebra.IsSplitBy ℝ ℝ ℂ :=
  ⟨1, one_ne_zero, ⟨(Algebra.TensorProduct.rid (R := ℝ) (S := ℂ) (A := ℂ)).trans
    (uniqueEquiv ℂ ℂ (Fin 1)).symm⟩⟩

/-- `A ∼ M_{n+1}(A)` for every central simple `K`-algebra `A`.
Catalogue: nt-def-brauer-equivalence. -/
theorem isBrauerEquivalent_matrix (K : Type u) [Field K] (A : CSA.{u, u} K) (n : ℕ) :
    IsBrauerEquivalent A ⟨AlgCat.of K (Matrix (Fin (n + 1)) (Fin (n + 1)) A)⟩ :=
  ⟨n + 1, 1, n.succ_ne_zero, one_ne_zero, ⟨(uniqueEquiv K _ (Fin 1)).symm⟩⟩

section Brauer

variable (K : Type u) [Field K]

/-- The Brauer class of a central simple algebra. -/
abbrev cls {K : Type u} [Field K] (A : CSA.{u, u} K) : BrauerGroup.{u, u} K := Quotient.mk _ A

/-- Characterisation (well-definedness of the product): `[A] · [B] = [C]` for every central
simple `C ≅ A ⊗_K B`, whatever representatives the definition chose.
Catalogue: nt-def-brauer-group. -/
theorem mul_mk (A B C : CSA.{u, u} K) (e : C ≃ₐ[K] A ⊗[K] B) : cls A * cls B = cls C := by
  have h : ∃ (C' A' B' : CSA.{u, u} K), Quotient.mk _ A' = cls A ∧ Quotient.mk _ B' = cls B ∧
      Nonempty (C' ≃ₐ[K] A' ⊗[K] B') := ⟨C, A, B, rfl, rfl, ⟨e⟩⟩
  refine (dif_pos h).trans ?_
  obtain ⟨A', B', hA, hB, ⟨e'⟩⟩ := h.choose_spec
  obtain ⟨n, m, hn, hm, ⟨f⟩⟩ := Quotient.exact hA
  obtain ⟨p, q, hp, hq, ⟨g⟩⟩ := Quotient.exact hB
  exact Quotient.sound ⟨n * p, m * q, mul_ne_zero hn hp, mul_ne_zero hm hq,
    ⟨(Matrix.reindexAlgEquiv K _ finProdFinEquiv.symm).trans <| e'.mapMatrix.trans <|
      (Matrix.kroneckerTMulAlgEquiv (Fin n) (Fin p) K K A' B').symm.trans <|
      (Algebra.TensorProduct.congr f g).trans <|
      (Matrix.kroneckerTMulAlgEquiv (Fin m) (Fin q) K K A B).trans <|
      e.symm.mapMatrix.trans (Matrix.reindexAlgEquiv K _ finProdFinEquiv)⟩⟩

/-- Characterisation: the class of `K` is a left unit, `1 · x = x`.
Catalogue: nt-def-brauer-group. -/
theorem brauer_one_mul (x : BrauerGroup.{u, u} K) : 1 * x = x := by
  induction x using Quotient.inductionOn with
  | h A => exact mul_mk K ⟨AlgCat.of K K⟩ A A (Algebra.TensorProduct.lid K A).symm

/-- Characterisation: the class of `K` is a right unit, `x · 1 = x`.
Catalogue: nt-def-brauer-group. -/
theorem brauer_mul_one (x : BrauerGroup.{u, u} K) : x * 1 = x := by
  induction x using Quotient.inductionOn with
  | h A => exact mul_mk K A ⟨AlgCat.of K K⟩ A (Algebra.TensorProduct.rid K K A).symm

/-- Characterisation: the inverse is an involution, `(x⁻¹)⁻¹ = x` (`(Aᵒᵖ)ᵒᵖ ≅ A`).
Catalogue: nt-def-brauer-group. -/
theorem brauer_inv_inv (x : BrauerGroup.{u, u} K) : x⁻¹⁻¹ = x := by
  induction x using Quotient.inductionOn with
  | h A => exact Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero,
      ⟨(AlgEquiv.opOp K A).symm.mapMatrix⟩⟩

/-- The class of `M_{n+1}(K)` is the unit of `Br K`.
Catalogue: nt-def-brauer-group. -/
theorem cls_matrix_eq_one (n : ℕ) :
    cls (⟨AlgCat.of K (Matrix (Fin (n + 1)) (Fin (n + 1)) K)⟩ : CSA.{u, u} K) = 1 :=
  Quotient.sound ⟨1, n + 1, one_ne_zero, n.succ_ne_zero, ⟨uniqueEquiv K _ (Fin 1)⟩⟩

/-- Degenerate case: the unit of `Br K` has period `1`.
Catalogue: nt-def-period-of-a-central-simple-algebra. -/
theorem period_one : BrauerGroup.period (1 : BrauerGroup.{u, u} K) = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.2 (brauer_one_mul K 1)

/-- The period of `M_{n+1}(K)` is `1`.
Catalogue: nt-def-period-of-a-central-simple-algebra. -/
theorem period_matrix (n : ℕ) :
    BrauerGroup.period (cls (⟨AlgCat.of K (Matrix (Fin (n + 1)) (Fin (n + 1)) K)⟩ :
      CSA.{u, u} K)) = 1 := by
  rw [cls_matrix_eq_one, period_one]

end Brauer

/-- The index of `M_{n+1}(k)` is `1`.
Catalogue: nt-def-index-of-a-central-simple-algebra. -/
theorem index_matrix (k : Type u) [Field k] (n : ℕ) :
    Algebra.index k (Matrix (Fin (n + 1)) (Fin (n + 1)) k) = 1 := by
  have mem : ∃ (m : ℕ) (D : Type u) (_ : DivisionRing D) (_ : Algebra k D)
      (_ : FiniteDimensional k D) (_ : Algebra.IsCentral k D), m ≠ 0 ∧
        Nonempty (Matrix (Fin (n + 1)) (Fin (n + 1)) k ≃ₐ[k] Matrix (Fin m) (Fin m) D) ∧
        finrank k D = 1 ^ 2 :=
    ⟨n + 1, k, inferInstance, inferInstance, inferInstance, inferInstance, n.succ_ne_zero,
      ⟨AlgEquiv.refl⟩, by simp⟩
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨1, mem⟩ ?_)
  rintro d ⟨m, D, _, _, _, _, -, -, hd⟩
  have hpos : 0 < finrank k D := Module.finrank_pos
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp at hd
    omega
  · exact h

/-- Computation: Hamilton's quaternions have index `2` over `ℝ` (`ℍ ≅ M_1(ℍ)`, `[ℍ:ℝ] = 2²`).
Catalogue: nt-def-index-of-a-central-simple-algebra. -/
theorem index_quaternion : Algebra.index ℝ ℍ[ℝ] = 2 := by
  have hc : Algebra.IsCentral ℝ ℍ[ℝ] := ⟨fun z hz => by
    rw [Subalgebra.mem_center_iff] at hz
    have e1 := (Quaternion.imJ_mul ⟨0, 1, 0, 0⟩ z).symm.trans
      ((congrArg QuaternionAlgebra.imJ (hz ⟨0, 1, 0, 0⟩)).trans (Quaternion.imJ_mul z _))
    have e2 := (Quaternion.imK_mul ⟨0, 1, 0, 0⟩ z).symm.trans
      ((congrArg QuaternionAlgebra.imK (hz ⟨0, 1, 0, 0⟩)).trans (Quaternion.imK_mul z _))
    have e3 := (Quaternion.imK_mul ⟨0, 0, 1, 0⟩ z).symm.trans
      ((congrArg QuaternionAlgebra.imK (hz ⟨0, 0, 1, 0⟩)).trans (Quaternion.imK_mul z _))
    simp at e1 e2 e3
    refine Algebra.mem_bot.2 ⟨z.re, ?_⟩
    apply Quaternion.ext <;> simp [Quaternion.algebraMap_def] <;> linarith⟩
  have mem : ∃ (m : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra ℝ D)
      (_ : FiniteDimensional ℝ D) (_ : Algebra.IsCentral ℝ D), m ≠ 0 ∧
        Nonempty (ℍ[ℝ] ≃ₐ[ℝ] Matrix (Fin m) (Fin m) D) ∧ finrank ℝ D = 2 ^ 2 :=
    ⟨1, ℍ[ℝ], inferInstance, inferInstance, inferInstance, hc, one_ne_zero,
      ⟨(uniqueEquiv ℝ ℍ[ℝ] (Fin 1)).symm⟩, by rw [Quaternion.finrank_eq_four]; norm_num⟩
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨2, mem⟩ ?_)
  rintro d ⟨m, D, _, _, _, _, hm, ⟨e⟩, hd⟩
  have h1 := quaternion_matrix_le_one e
  have : m = 1 := by omega
  subst this
  have h := e.toLinearEquiv.finrank_eq
  rw [Quaternion.finrank_eq_four, Module.finrank_matrix] at h
  simp only [Fintype.card_fin, Nat.one_mul] at h
  rw [← h] at hd
  exact (Nat.pow_left_injective two_ne_zero (hd.symm.trans (by norm_num) : d ^ 2 = 2 ^ 2)).ge

/-- `L ⊗_K M_n(C) ≅ M_n(L ⊗_K C)` as `L`-algebras. -/
def tensorMatrixEquiv (K L : Type*) [Field K] [Field L] [Algebra K L] (C : Type*) [Ring C]
    [Algebra K C] (n : ℕ) :
    L ⊗[K] Matrix (Fin n) (Fin n) C ≃ₐ[L] Matrix (Fin n) (Fin n) (L ⊗[K] C) :=
  (Algebra.TensorProduct.congr (uniqueEquiv L L Unit).symm AlgEquiv.refl).trans
    ((Matrix.kroneckerTMulAlgEquiv Unit (Fin n) K L L C).trans
      (Matrix.reindexAlgEquiv L _ (Equiv.punitProd (Fin n))))

/-- Characterisation: for `A` split by `k̄` with `k̄ ⊗_k A ≅ M_n(k̄)`, the reduced trace of a
scalar `c` is `n c` (not the full trace `n² c`, nor `c`).
Catalogue: nt-con-reduced-trace. -/
theorem reducedTrace_algebraMap (k A : Type*) [Field k] [Ring A] [Algebra k A] (n : ℕ)
    (u : AlgebraicClosure k ⊗[k] A ≃ₐ[AlgebraicClosure k]
      Matrix (Fin n) (Fin n) (AlgebraicClosure k)) (c : k) :
    Algebra.reducedTrace k A (algebraMap k A c) = n * c := by
  have key : ∀ (m : ℕ) (v : AlgebraicClosure k ⊗[k] A ≃ₐ[AlgebraicClosure k]
      Matrix (Fin m) (Fin m) (AlgebraicClosure k)),
      (v (1 ⊗ₜ algebraMap k A c)).trace = algebraMap k (AlgebraicClosure k) (n * c) := by
    intro m v
    have hm : m = n := by
      have h1 := v.toLinearEquiv.finrank_eq
      have h2 := u.toLinearEquiv.finrank_eq
      rw [Module.finrank_matrix, Module.finrank_self] at h1 h2
      simp only [Fintype.card_fin, Nat.mul_one] at h1 h2
      exact Nat.mul_self_inj.1 (h1.symm.trans h2)
    subst hm
    have h3 : (1 : AlgebraicClosure k) ⊗ₜ[k] algebraMap k A c =
        algebraMap (AlgebraicClosure k) _ (algebraMap k (AlgebraicClosure k) c) := by
      rw [← Algebra.TensorProduct.includeRight_apply, AlgHom.commutes,
        IsScalarTower.algebraMap_apply k (AlgebraicClosure k)]
    rw [h3, AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal, Matrix.trace_diagonal]
    simp
  have h : ∃ (c' : k) (m : ℕ) (v : AlgebraicClosure k ⊗[k] A ≃ₐ[AlgebraicClosure k]
      Matrix (Fin m) (Fin m) (AlgebraicClosure k)),
      algebraMap k (AlgebraicClosure k) c' = (v (1 ⊗ₜ algebraMap k A c)).trace :=
    ⟨n * c, n, u, (key n u).symm⟩
  unfold Algebra.reducedTrace
  rw [dif_pos h]
  obtain ⟨m, v, hv⟩ := h.choose_spec
  exact (algebraMap k (AlgebraicClosure k)).injective (hv.trans (key m v))

/-- Computation: the reduced trace of `1` in `M_2(ℚ)` is `2`.
Catalogue: nt-con-reduced-trace. -/
theorem reducedTrace_one_matrix_two :
    Algebra.reducedTrace ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1 = 2 := by
  have := reducedTrace_algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2
    ((tensorMatrixEquiv ℚ (AlgebraicClosure ℚ) ℚ 2).trans
      (Algebra.TensorProduct.rid (R := ℚ) (S := AlgebraicClosure ℚ)
        (A := AlgebraicClosure ℚ)).mapMatrix) 1
  simpa using this

open Matrix.Module in
/-- Computation: the trace map of the standard module `ℚⁿ` of `M_n(ℚ)` is the matrix trace
(the regular representation would give `n · tr`).
Catalogue: nt-def-trace-map-of-a-module-over-a-semisimple-algebra. -/
theorem traceMap_matrix (n : ℕ) (b : Matrix (Fin n) (Fin n) ℚ) :
    Module.traceMap ℚ (Matrix (Fin n) (Fin n) ℚ) (Fin n → ℚ) b = b.trace := by
  have : (Algebra.lsmul ℚ ℚ (Fin n → ℚ) b : Module.End ℚ (Fin n → ℚ)) = b.toLin' :=
    LinearMap.ext fun v => funext fun i => by
      simp [Matrix.Module.smul_apply, Matrix.mulVec, dotProduct]
  simp [Module.traceMap, this]

/-- Characterisation: the trace map sends `1` to `dim_k M`.
Catalogue: nt-def-trace-map-of-a-module-over-a-semisimple-algebra. -/
theorem traceMap_one (k B M : Type*) [Field k] [Ring B] [Algebra k B] [AddCommGroup M]
    [Module k M] [Module B M] [IsScalarTower k B M] [FiniteDimensional k M] :
    Module.traceMap k B M 1 = finrank k M := by
  simp [Module.traceMap]

/-- Non-instance: the field `𝔽₁₆ = GaloisField 2 4` is not central over `𝔽₂`, so it has index
`0`, although `𝔽₁₆ ≅ M_1(𝔽₁₆)` with `[𝔽₁₆ : 𝔽₂] = 2²` (without the centrality of `D` the value
would be `2`). A central `D` with `M_n(D)` commutative forces `[𝔽₁₆ : 𝔽₂] = 1`.
Catalogue: nt-def-index-of-a-central-simple-algebra. -/
theorem index_galoisField_two_four : Algebra.index (ZMod 2) (GaloisField 2 4) = 0 := by
  rw [Algebra.index, Nat.sInf_eq_zero]
  refine Or.inr (Set.eq_empty_iff_forall_notMem.2 fun d ⟨n, D, _, _, _, _, _, ⟨e⟩, _⟩ => ?_)
  have hc : Algebra.IsCentral (ZMod 2) (GaloisField 2 4) :=
    Algebra.IsCentral.of_algEquiv (ZMod 2) _ _ e.symm
  have hbot : (⊥ : Subalgebra (ZMod 2) (GaloisField 2 4)) = ⊤ := by
    rw [← Algebra.IsCentral.center_eq_bot, Subalgebra.center_eq_top]
  have h1 := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 hbot
  rw [GaloisField.finrank 2 (by norm_num)] at h1
  omega

/-- Characterisation: a nonzero index certifies a central simple algebra, `index k A ≠ 0 →
A` central over `k` and simple (the converse for `A` finite-dimensional, Wedderburn's theorem,
is not claimed here).
Catalogue: nt-def-index-of-a-central-simple-algebra. -/
theorem isCentral_of_index_ne_zero (k : Type*) (A : Type u) [Field k] [Ring A] [Algebra k A]
    (h : Algebra.index k A ≠ 0) : Algebra.IsCentral k A ∧ IsSimpleRing A := by
  rw [Algebra.index, Ne, Nat.sInf_eq_zero, not_or] at h
  obtain ⟨d, n, D, _, _, _, _, hn, ⟨e⟩, -⟩ := Set.nonempty_iff_ne_empty.2 h.2
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have := (inferInstance : IsSimpleRing (Matrix (Fin n) (Fin n) D)).simple
  exact ⟨Algebra.IsCentral.of_algEquiv k _ _ e.symm,
    ⟨e.toRingEquiv.mapTwoSidedIdeal.isSimpleOrder⟩⟩

end BrauerGroupSanity
