/-
Central simple algebras over separably closed fields.
-/
import Canon.Lemmas.RingTheory.Azumaya
import Canon.Lemmas.Unicity.PrimeSimple
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Central.TensorProduct
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-!
# Central simple algebras split over the separable closure

Every finite-dimensional central simple algebra over a separably closed field is a matrix algebra.
A central division algebra over such a field has only purely inseparable elements. So its reduced
trace vanishes if the characteristic divides the degree, which is absurd, and is injective if not,
and then the algebra is commutative.

* `ComplementaryLemmas.CentralSimple.isSimpleRing_baseChange` and
  `ComplementaryLemmas.CentralSimple.isCentral_baseChange`: extension of the field.
* `ComplementaryLemmas.CentralSimple.exists_algEquiv_matrix_of_isSepClosed`: the theorem.
-/

open Module TensorProduct Polynomial Matrix

namespace ComplementaryLemmas.CentralSimple

/-- The base change of a central simple algebra to a field extension is simple. -/
theorem isSimpleRing_baseChange (K L A : Type*) [Field K] [Field L] [Algebra K L] [Ring A]
    [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A] :
    IsSimpleRing (L ⊗[K] A) := by
  let b := Module.Free.chooseBasis K A
  let bL := Algebra.TensorProduct.basis L b
  have : Nontrivial A := inferInstance
  have : Nontrivial (L ⊗[K] A) := bL.repr.toEquiv.nontrivial
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J => ?_
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  refine Or.inr ?_
  obtain ⟨y, hyJ, hy0⟩ : ∃ y ∈ J, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hJ (le_antisymm (fun y hy => by rw [hcon y hy]; exact TwoSidedIdeal.zero_mem _) bot_le)
  obtain ⟨j, hj⟩ : ∃ j, bL.repr y j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hy0 (bL.repr.map_eq_zero_iff.1 (Finsupp.ext hcon))
  -- a coordinate of the element times a basis element lies in the ideal
  obtain ⟨t, ht⟩ := Unicity.mulLeftRight_surjective K A ((b.coord j).smulRight (1 : A))
  have h1 := IsAzumaya.baseChange_mulLeftRight_mem L J t hyJ
  have h2 : (AlgHom.mulLeftRight K A t).baseChange L y = algebraMap L _ (bL.repr y j) := by
    rw [ht]
    have : ((b.coord j).smulRight (1 : A)).baseChange L =
        (bL.coord j).smulRight (1 : L ⊗[K] A) := by
      refine bL.ext fun i => ?_
      rw [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
        Algebra.TensorProduct.basis_apply, LinearMap.baseChange_tmul, LinearMap.smulRight_apply,
        Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs
      · rw [one_smul, one_smul, Algebra.TensorProduct.one_def]
      · rw [zero_smul, zero_smul, TensorProduct.tmul_zero]
    rw [this, LinearMap.smulRight_apply, Basis.coord_apply, Algebra.algebraMap_eq_smul_one]
  rw [h2] at h1
  refine top_le_iff.1 fun z _ => ?_
  have h3 := J.mul_mem_left (z * algebraMap L _ (bL.repr y j)⁻¹) _ h1
  rwa [mul_assoc, ← map_mul, inv_mul_cancel₀ hj, map_one, mul_one] at h3

/-- The base change of a central algebra to a field extension is central. -/
theorem isCentral_baseChange (K L A : Type*) [Field K] [Field L] [Algebra K L] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] : Algebra.IsCentral L (L ⊗[K] A) := by
  refine ⟨fun z hz => ?_⟩
  have h1 : z ∈ Subalgebra.centralizer K
      (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).range :=
    fun x _ => (Subalgebra.mem_center_iff.1 hz x)
  rw [Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct] at h1
  obtain ⟨y, rfl⟩ := h1
  clear hz
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | tmul l a =>
    obtain ⟨c, hc⟩ := Algebra.IsCentral.mem_center_iff K |>.1 a.2
    refine Algebra.mem_bot.2 ⟨c • l, ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Subalgebra.coe_val, hc, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add u v hu hv => rw [map_add]; exact Subalgebra.add_mem _ hu hv

/-- The trace of the `p`-th power of a matrix in characteristic `p`. -/
theorem trace_pow_char_pow {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (p k : ℕ)
    [Fact p.Prime] [CharP R p] (M : Matrix n n R) : (M ^ p ^ k).trace = M.trace ^ p ^ k := by
  cases isEmpty_or_nonempty n
  · simp [Matrix.trace, (Fact.out : p.Prime).ne_zero]
  have hC : (M ^ p ^ k).charpoly = M.charpoly.map (iterateFrobenius R p k) := by
    have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
    refine expand_injective hp ?_
    rw [← map_expand, map_iterateFrobenius_expand]
    unfold Matrix.charpoly
    rw [AlgHom.map_det, ← Matrix.coe_detMonoidHom,
      ← (Matrix.detMonoidHom : Matrix n n R[X] →* R[X]).map_pow]
    apply congr_arg Matrix.det
    refine matPolyEquiv.injective ?_
    rw [map_pow, matPolyEquiv_charmatrix, sub_pow_char_pow_of_commute, ← C_pow]
    · exact (id (matPolyEquiv_eq_X_pow_sub_C (p ^ k) M) :)
    · exact (C M).commute_X
  rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, hC, coeff_map,
    ← map_neg, iterateFrobenius_def]

/-- A finite-dimensional central division algebra over a separably closed field is the field: if all
its elements are purely inseparable, either its reduced trace vanishes, or it is injective and the
algebra is commutative. -/
theorem algebraMap_surjective_of_isSepClosed {K D : Type*} [Field K] [IsSepClosed K]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D] :
    Function.Surjective (algebraMap K D) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp' | rfl
  swap
  · have : CharZero K := CharP.charP_to_charZero K
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have : Fact p.Prime := ⟨hp'⟩
  have : ExpChar K p := ExpChar.prime hp'
  have : CharP (AlgebraicClosure K) p := charP_of_injective_algebraMap' K p
  -- over the algebraic closure the algebra is a matrix algebra
  have := isSimpleRing_baseChange K (AlgebraicClosure K) D
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed (AlgebraicClosure K)
    (AlgebraicClosure K ⊗[K] D)
  let τ : D →ₗ[K] AlgebraicClosure K :=
    (Matrix.traceLinearMap (Fin n) K (AlgebraicClosure K)) ∘ₗ (e.toLinearMap.restrictScalars K) ∘ₗ
      (Algebra.TensorProduct.includeRight : D →ₐ[K] AlgebraicClosure K ⊗[K] D).toLinearMap
  have hτ : ∀ x, τ x = (e (1 ⊗ₜ x)).trace := fun x => rfl
  have hpow : ∀ x, ∃ (k : ℕ) (c : K), x ^ p ^ k = algebraMap K D c ∧
      τ x ^ p ^ k = n * algebraMap K (AlgebraicClosure K) c := fun x => by
    obtain ⟨k, c, hc⟩ := IsPurelyInseparable.pow_mem K p x
    refine ⟨k, c, hc.symm, ?_⟩
    have h1 : (1 : AlgebraicClosure K) ⊗ₜ[K] algebraMap K D c =
        algebraMap (AlgebraicClosure K) _ (algebraMap K (AlgebraicClosure K) c) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [hτ, ← trace_pow_char_pow, ← map_pow, Algebra.TensorProduct.tmul_pow, one_pow, ← hc]
    refine (congrArg (fun z => (e z).trace) h1).trans ?_
    simp only [AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal, Matrix.trace_diagonal,
      Pi.algebraMap_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Algebra.algebraMap_self_apply]
  by_cases hn0 : (n : AlgebraicClosure K) = 0
  · exfalso
    have h0 : ∀ x, τ x = 0 := fun x => by
      obtain ⟨k, c, -, h⟩ := hpow x
      rw [hn0, zero_mul] at h
      exact pow_eq_zero_iff (pow_pos hp'.pos k).ne' |>.1 h
    have h1 : ∀ z, (e z).trace = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, Matrix.trace_zero]
      | tmul l x =>
        have : l ⊗ₜ[K] x = l • ((1 : AlgebraicClosure K) ⊗ₜ[K] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this, map_smul, Matrix.trace_smul, ← hτ, h0, smul_zero]
      | add u v hu hv => rw [map_add, Matrix.trace_add, hu, hv, add_zero]
    have h2 := h1 (e.symm (Matrix.single 0 0 1))
    rw [AlgEquiv.apply_symm_apply, Matrix.trace_single_eq_same] at h2
    exact one_ne_zero h2
  · have hinj : ∀ x, τ x = 0 → x = 0 := fun x hx => by
      obtain ⟨k, c, hc, h⟩ := hpow x
      rw [hx, zero_pow (pow_pos hp'.pos k).ne', eq_comm, mul_eq_zero, or_iff_right hn0,
        FaithfulSMul.algebraMap_eq_zero_iff] at h
      rw [h, map_zero] at hc
      exact pow_eq_zero_iff (pow_pos hp'.pos k).ne' |>.1 hc
    have hcomm : ∀ x y : D, x * y = y * x := fun x y => by
      refine sub_eq_zero.1 (hinj _ ?_)
      rw [map_sub, hτ, hτ, sub_eq_zero]
      have : ∀ a b : D, (1 : AlgebraicClosure K) ⊗ₜ[K] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) :=
        fun a b => by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [this, this, map_mul, map_mul, Matrix.trace_mul_comm]
    intro x
    obtain ⟨c, hc⟩ := Algebra.IsCentral.mem_center_iff K |>.1
      (Subalgebra.mem_center_iff.2 fun y => hcomm y x)
    exact ⟨c, hc.symm⟩

/-- **A central simple algebra over a separably closed field is a matrix algebra.** -/
theorem exists_algEquiv_matrix_of_isSepClosed (K A : Type*) [Field K] [IsSepClosed K] [Ring A]
    [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A] :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  have := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  have : Algebra.IsCentral K D := by
    have := Algebra.IsCentral.of_algEquiv K _ _ e
    refine ⟨fun d hd => ?_⟩
    have h1 : Matrix.scalar (Fin n) d ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) :=
      Subalgebra.mem_center_iff.2 fun M =>
        (Matrix.scalar_commute d (fun r => (Subalgebra.mem_center_iff.1 hd r).symm) M).symm
    obtain ⟨c, hc⟩ := Algebra.IsCentral.mem_center_iff K |>.1 h1
    refine Algebra.mem_bot.2 ⟨c, ?_⟩
    have h2 := congrFun (congrFun hc 0) 0
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.algebraMap_matrix_apply, if_pos rfl]
      at h2
    exact h2.symm
  exact ⟨n, hn, ⟨e.trans (.mapMatrix (.symm (.ofBijective (Algebra.ofId K D)
    ⟨(algebraMap K D).injective, algebraMap_surjective_of_isSepClosed⟩)))⟩⟩

end ComplementaryLemmas.CentralSimple
