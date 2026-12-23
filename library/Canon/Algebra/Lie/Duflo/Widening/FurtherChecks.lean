import Canon.Algebra.Lie.Duflo
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.PiTopology


open Module

namespace DufloFurtherChecks

section Subst

variable {K ι κ : Type*} [Field K]

theorem isHomogeneous_pow_one {φ : MvPolynomial ι K} (h : φ.IsHomogeneous 1) (n : ℕ) :
    (φ ^ n).IsHomogeneous n := by
  induction n with
  | zero => rw [pow_zero]; exact MvPolynomial.isHomogeneous_one _ _
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem isHomogeneous_sum_smul_X {s : Finset ι} (c : ι → K) :
    (∑ i ∈ s, c i • MvPolynomial.X i : MvPolynomial ι K).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h := (MvPolynomial.isHomogeneous_C ι (c i)).mul (MvPolynomial.isHomogeneous_X K i)
  rwa [zero_add, ← MvPolynomial.smul_eq_C_mul] at h

theorem hasSubst_of_isHomogeneous_one [Finite κ] {a : κ → MvPolynomial ι K}
    (ha1 : ∀ k, (a k).IsHomogeneous 1) :
    MvPowerSeries.HasSubst (fun k => (a k : MvPowerSeries ι K)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun k => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
    exact (ha1 k).coeff_eq_zero (by rw [map_zero]; exact zero_ne_one)

theorem aeval_coe (a : κ → MvPolynomial ι K) (Q : MvPolynomial κ K) :
    MvPolynomial.aeval (fun k => (a k : MvPowerSeries ι K)) Q =
      ((MvPolynomial.aeval a Q : MvPolynomial ι K) : MvPowerSeries ι K) := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.coe_mul]

theorem coeff_subst_congr [Finite κ] {a : κ → MvPolynomial ι K}
    (ha1 : ∀ k, (a k).IsHomogeneous 1) {F G : MvPowerSeries κ K} {α : ι →₀ ℕ}
    (h : ∀ e : κ →₀ ℕ, e.degree = α.degree →
      MvPowerSeries.coeff e F = MvPowerSeries.coeff e G) :
    MvPowerSeries.coeff α (MvPowerSeries.subst (fun k => (a k : MvPowerSeries ι K)) F) =
      MvPowerSeries.coeff α (MvPowerSeries.subst (fun k => (a k : MvPowerSeries ι K)) G) := by
  have ha := hasSubst_of_isHomogeneous_one ha1
  rw [← sub_eq_zero, ← map_sub, ← MvPowerSeries.subst_sub ha, MvPowerSeries.coeff_subst ha]
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  by_cases he : e.degree = α.degree
  · rw [map_sub, h e he, sub_self, zero_smul]
  · have hprod : (e.prod fun k n => (a k : MvPowerSeries ι K) ^ n) =
        ((e.prod fun k n => a k ^ n : MvPolynomial ι K) : MvPowerSeries ι K) := by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_finsuppProd]
      simp only [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    have hhom : (e.prod fun k n => a k ^ n).IsHomogeneous e.degree := by
      rw [Finsupp.degree_apply]
      exact MvPolynomial.IsHomogeneous.prod _ _ _ fun k _ => isHomogeneous_pow_one (ha1 k) (e k)
    rw [hprod, MvPolynomial.coeff_coe, hhom.coeff_eq_zero (Ne.symm he), smul_zero]

theorem coeff_subst_graded [Finite κ] {a : κ → MvPolynomial ι K}
    (ha1 : ∀ k, (a k).IsHomogeneous 1) (p : ℕ → MvPolynomial κ K) (F : MvPowerSeries κ K)
    (hF : ∀ β, MvPowerSeries.coeff β F = MvPolynomial.coeff β (p β.degree)) (α : ι →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.subst (fun k => (a k : MvPowerSeries ι K)) F) =
      MvPolynomial.coeff α (MvPolynomial.aeval a (p α.degree)) := by
  rw [coeff_subst_congr ha1 (G := (p α.degree : MvPowerSeries κ K)) fun e he => by
      rw [hF, MvPolynomial.coeff_coe, he],
    MvPowerSeries.subst_coe, aeval_coe, MvPolynomial.coeff_coe]

theorem map_C_mul_graded_mul_map_C [Fintype ι] [Fintype κ] {n : Type*} [Fintype n]
    (M : Matrix κ n K) (M' : Matrix n κ K) (p : ℕ → Matrix n n (MvPolynomial ι K)) :
    M.map (MvPowerSeries.C (σ := ι)) *
        (Matrix.of fun j m β => MvPolynomial.coeff β (p β.degree j m) :
          Matrix n n (MvPowerSeries ι K)) * M'.map (MvPowerSeries.C (σ := ι)) =
      Matrix.of fun k l β => MvPolynomial.coeff β
        ((M.map (MvPolynomial.C (σ := ι)) * p β.degree * M'.map MvPolynomial.C :
          Matrix κ κ (MvPolynomial ι K)) k l) := by
  have hmulC : ∀ (q : MvPolynomial ι K) (c : K) (β : ι →₀ ℕ),
      MvPolynomial.coeff β (q * MvPolynomial.C c) = MvPolynomial.coeff β q * c := by
    intro q c β
    rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  ext k l β
  show _ = MvPolynomial.coeff β ((M.map (MvPolynomial.C (σ := ι)) * p β.degree *
    M'.map MvPolynomial.C : Matrix κ κ (MvPolynomial ι K)) k l)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, MvPowerSeries.coeff_mul_C,
    MvPowerSeries.coeff_C_mul, Finset.sum_mul, MvPolynomial.coeff_sum, hmulC,
    MvPolynomial.coeff_C_mul]
  rfl

theorem det_mul_mul_of_mul_eq_one {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : n ≃ m) (P : Matrix m n R) (P' : Matrix n m R)
    (h : P' * P = 1) (N : Matrix n n R) : (P * N * P').det = N.det := by
  have h1 : P * N * P' = P.submatrix id e.symm * N.submatrix e.symm e.symm *
      P'.submatrix e.symm id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have h2 : P'.submatrix e.symm id * P.submatrix id e.symm = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h, Matrix.submatrix_one_equiv]
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, mul_comm,
    ← mul_assoc, ← Matrix.det_mul, h2, Matrix.det_one, one_mul]

end Subst

section JSeries

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]

theorem adMatrix_eval (b : Basis ι K L) (x : L) :
    (Matrix.of fun k l => ∑ i, MvPolynomial.X i *
        MvPolynomial.C (LieAlgebra.structureConstants b i l k)).map
      (MvPolynomial.eval (b.repr x)) =
      LinearMap.toMatrix b b (LieAlgebra.ad K L x) := by
  ext k l
  rw [Matrix.map_apply, Matrix.of_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, map_mul, sum_lie, smul_lie,
    Finsupp.coe_finsetSum, Finset.sum_apply, LieAlgebra.structureConstants, map_smul,
    Finsupp.smul_apply, smul_eq_mul]

theorem adMatrix_pow_isHomogeneous (b : Basis ι K L) (m : ℕ) (k l : ι) :
    MvPolynomial.IsHomogeneous (((Matrix.of fun k l => ∑ i, MvPolynomial.X i *
        MvPolynomial.C (LieAlgebra.structureConstants b i l k) :
          Matrix ι ι (MvPolynomial ι K)) ^ m) k l) m := by
  induction m generalizing k l with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (ih k j).mul ?_
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    exact (MvPolynomial.isHomogeneous_X K i).mul (MvPolynomial.isHomogeneous_C ι _)

open MvPowerSeries.WithPiTopology in
theorem jSeries_hasSum_entry [CharZero K] [TopologicalSpace K] (b : Basis ι K L) (k l : ι) :
    HasSum (fun m : ℕ => (if Even m then ((2 : K) ^ m * (m + 1).factorial)⁻¹ else 0) •
      ((((Matrix.of fun k l => ∑ i, MvPolynomial.X i *
        MvPolynomial.C (LieAlgebra.structureConstants b i l k) :
          Matrix ι ι (MvPolynomial ι K)) ^ m) k l : MvPolynomial ι K) : MvPowerSeries ι K))
      ((Matrix.of fun k l α =>
        (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
          MvPolynomial.coeff α (((Matrix.of fun k l => ∑ i, MvPolynomial.X i *
            MvPolynomial.C (LieAlgebra.structureConstants b i l k) :
              Matrix ι ι (MvPolynomial ι K)) ^ α.degree) k l) :
                Matrix ι ι (MvPowerSeries ι K)) k l) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro α
  convert hasSum_single α.degree ?_ using 1
  · rw [MvPowerSeries.coeff_smul, MvPolynomial.coeff_coe]
    rfl
  · intro m hm
    rw [MvPowerSeries.coeff_smul, MvPolynomial.coeff_coe]
    exact mul_eq_zero_of_right _
      ((adMatrix_pow_isHomogeneous b m k l).coeff_eq_zero (Ne.symm hm))

open MvPowerSeries.WithPiTopology in
theorem jSeries_eq_det_tsum [CharZero K] [TopologicalSpace K] [T2Space K] (b : Basis ι K L) :
    LieAlgebra.jSeries b = (Matrix.of fun k l => ∑' m : ℕ,
      (if Even m then ((2 : K) ^ m * (m + 1).factorial)⁻¹ else 0) •
        ((((Matrix.of fun k l => ∑ i, MvPolynomial.X i *
          MvPolynomial.C (LieAlgebra.structureConstants b i l k) :
            Matrix ι ι (MvPolynomial ι K)) ^ m) k l : MvPolynomial ι K) :
              MvPowerSeries ι K)).det := by
  rw [LieAlgebra.jSeries]
  refine congrArg Matrix.det (Matrix.ext fun k l => ?_)
  rw [Matrix.of_apply, (jSeries_hasSum_entry b k l).tsum_eq]

theorem jSeries_eq_subst_basis [CharZero K] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis ι K L) (b' : Basis κ K L) :
    LieAlgebra.jSeries b = MvPowerSeries.subst (fun k => ((∑ i, b'.repr (b i) k •
      MvPolynomial.X i : MvPolynomial ι K) : MvPowerSeries ι K)) (LieAlgebra.jSeries b') := by
  set σ : κ → MvPolynomial ι K := fun k => ∑ i, b'.repr (b i) k • MvPolynomial.X i with hσ
  have hσ1 : ∀ k, (σ k).IsHomogeneous 1 := fun k => isHomogeneous_sum_smul_X _
  have ha := hasSubst_of_isHomogeneous_one hσ1
  set f : ℕ → K := fun m => if Even m then ((2 : K) ^ m * (m + 1).factorial)⁻¹ else 0 with hf
  set A : Matrix ι ι (MvPolynomial ι K) := Matrix.of fun k l => ∑ i, MvPolynomial.X i *
    MvPolynomial.C (LieAlgebra.structureConstants b i l k) with hA
  set A' : Matrix κ κ (MvPolynomial κ K) := Matrix.of fun k l => ∑ i, MvPolynomial.X i *
    MvPolynomial.C (LieAlgebra.structureConstants b' i l k) with hA'
  have hj : LieAlgebra.jSeries b = (Matrix.of fun k l β => MvPolynomial.coeff β
      ((f β.degree • A ^ β.degree) k l) : Matrix ι ι (MvPowerSeries ι K)).det := by
    rw [LieAlgebra.jSeries]
    congr 1
  have hj' : LieAlgebra.jSeries b' = (Matrix.of fun k l β => MvPolynomial.coeff β
      ((f β.degree • A' ^ β.degree) k l) : Matrix κ κ (MvPowerSeries κ K)).det := by
    rw [LieAlgebra.jSeries]
    congr 1
  have hconj : A'.map (MvPolynomial.aeval σ) =
      (b'.toMatrix b).map MvPolynomial.C * A * (b.toMatrix b').map MvPolynomial.C := by
    ext k l
    have h1 : ∀ i, b'.repr ⁅b i, b' l⁆ k =
        ∑ k', b'.repr (b i) k' * b'.repr ⁅b' k', b' l⁆ k := by
      intro i
      conv_lhs => rw [← b'.sum_repr (b i)]
      simp only [sum_lie, smul_lie, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul]
    have h2 : ∀ i, b'.repr ⁅b i, b' l⁆ k =
        ∑ m, ∑ j, b'.repr (b j) k * b.repr ⁅b i, b m⁆ j * b.repr (b' l) m := by
      intro i
      conv_lhs => rw [← b.sum_repr (b' l)]
      simp only [lie_sum, lie_smul, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      conv_lhs => rw [← b.sum_repr ⁅b i, b m⁆]
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hL : (A'.map (MvPolynomial.aeval σ)) k l =
        ∑ i, MvPolynomial.X i * MvPolynomial.C (b'.repr ⁅b i, b' l⁆ k) := by
      simp only [h1, hA', hσ, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        LieAlgebra.structureConstants, MvPolynomial.smul_eq_C_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k' _ => ?_
      ring
    have hR : ((b'.toMatrix b).map MvPolynomial.C * A * (b.toMatrix b').map MvPolynomial.C :
        Matrix κ κ (MvPolynomial ι K)) k l =
        ∑ i, MvPolynomial.X i * MvPolynomial.C (b'.repr ⁅b i, b' l⁆ k) := by
      simp only [h2, hA, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
        Basis.toMatrix_apply, LieAlgebra.structureConstants, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hL, hR]
  have hQ : (b.toMatrix b').map (MvPolynomial.C (σ := ι)) *
      (b'.toMatrix b).map (MvPolynomial.C (σ := ι)) = 1 := by
    rw [← Matrix.map_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one _ (map_zero _)
      (map_one _)]
  have hpow : ∀ m : ℕ, (A'.map (MvPolynomial.aeval σ)) ^ m =
      (b'.toMatrix b).map MvPolynomial.C * A ^ m * (b.toMatrix b').map MvPolynomial.C := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, ← Matrix.map_mul,
        Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one _ (map_zero _) (map_one _)]
    | succ m ih =>
      rw [pow_succ, ih, hconj, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((b.toMatrix b').map _), hQ, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_assoc]
  have hQ' : (b.toMatrix b').map (MvPowerSeries.C (σ := ι)) *
      (b'.toMatrix b).map (MvPowerSeries.C (σ := ι)) = 1 := by
    rw [← Matrix.map_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one _ (map_zero _)
      (map_one _)]
  have hmp : ∀ m : ℕ, (A' ^ m).map (MvPolynomial.aeval σ) =
      (A'.map (MvPolynomial.aeval σ)) ^ m := fun m =>
    map_pow ((MvPolynomial.aeval σ).mapMatrix (m := κ)) A' m
  have hmap : (Matrix.of fun k l β => MvPolynomial.coeff β
      ((f β.degree • A' ^ β.degree) k l) : Matrix κ κ (MvPowerSeries κ K)).map
        (MvPowerSeries.subst (fun k => (σ k : MvPowerSeries ι K))) =
      Matrix.of fun k l β => MvPolynomial.coeff β
        (((b'.toMatrix b).map (MvPolynomial.C (σ := ι)) * (f β.degree • A ^ β.degree) *
          (b.toMatrix b').map MvPolynomial.C : Matrix κ κ (MvPolynomial ι K)) k l) := by
    ext k l β
    rw [Matrix.map_apply, coeff_subst_graded hσ1
      (fun m => ((f m • A' ^ m : Matrix κ κ (MvPolynomial κ K)) k l)) _ ?hF β]
    case hF => exact fun γ => rfl
    show _ = MvPolynomial.coeff β
      (((b'.toMatrix b).map (MvPolynomial.C (σ := ι)) * (f β.degree • A ^ β.degree) *
        (b.toMatrix b').map MvPolynomial.C : Matrix κ κ (MvPolynomial ι K)) k l)
    rw [Matrix.smul_apply, map_smul, ← Matrix.map_apply (f := MvPolynomial.aeval σ),
      hmp, hpow, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
  have hG := map_C_mul_graded_mul_map_C (b'.toMatrix b) (b.toMatrix b')
    (fun m => (f m • A ^ m : Matrix ι ι (MvPolynomial ι K)))
  rw [hj, hj', ← MvPowerSeries.coe_substAlgHom ha, AlgHom.map_det]
  change _ = (Matrix.map _ _).det
  rw [MvPowerSeries.coe_substAlgHom, hmap, ← hG,
    det_mul_mul_of_mul_eq_one (b.indexEquiv b') _ _ hQ']

end JSeries

end DufloFurtherChecks
