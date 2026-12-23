/-
Kuperberg's rule and the small quantum group: the tilt and its inverse.
-/
import Canon.Kuperberg.FramedObject.Witnesses.CodeValues
import Canon.Lemmas.Kuperberg.TiltInverse
import Canon.Models.QuantumSl2.SmallPBW

/-!
# The tilt of the small quantum group

The small quantum group `u_q(sl₂)`, where `q²` is a primitive root of unity of odd order `ℓ`, has no
character besides its counit. So its dual phase element is the counit, and its tilt is the inverse
of the square of the antipode `S`. The square of `S` is the conjugation by `K`. It has the
eigenvectors `F^a K^b E^c`, and for `ℓ ≠ 1` the trace of `S ^ 4` is zero.

## Main results

* `Supplements.FramedObject.dualPhase_smallU`: the dual phase element.
* `Supplements.FramedObject.trace_antipode_pow_four_smallU`: the trace of `S ^ 4`.
* `Supplements.FramedObject.isCodeValue_tilt_iff`: two crossings, one with the tilt or with its
  inverse, for every Hopf algebra whose dual phase element is the counit.
-/

open Kuperberg Hopf UqSl2
open Integrals.IsDiagramValue (IsCodeValue)

universe u

namespace Supplements.FramedObject

variable {k : Type u} [Field k]

/-- The trace of a linear map for which a basis consists of eigenvectors. -/
theorem trace_eq_sum_of_basis {J V : Type*} [Fintype J] [AddCommMonoid V] [Module k V]
    (b : Module.Basis J k V) {f : V →ₗ[k] V} {c : J → k} (h : ∀ i, f (b i) = c i • b i) :
    LinearMap.trace k V f = ∑ i, c i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Let the dual phase element of a Hopf algebra be the counit, so that the tilt `T` is the inverse
of the square of the antipode `S`. Two circles with the right cointegral and the right integral
which meet twice in the same order, first with the identity and then with `S T` or `S T⁻¹`, have the
scalars `Tr(S T S)`, which is the dimension, and `Tr(S T⁻¹ S) = Tr(S⁴)`. -/
theorem isCodeValue_tilt_iff {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (P₀ : IntegralPair k A) (hα : dualPhase P₀ = Coalgebra.counit) (z : k) :
    (IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [0, 1])) ![-1, 0] ![0, 1] z ↔ z = Module.finrank k A) ∧
      (IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [0, 1])) ![-1, 0] ![0, -1] z ↔
          z = LinearMap.trace k A (HopfAlgebra.antipode k ^ 4)) := by
  have h (j : ℤ) : IsCodeValue P₀.toIntegrals.typed k
      (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1])) (fun _ => (1 / 2, [0, 1])) ![-1, 0] ![0, j]
        z ↔ z = LinearMap.trace k A (crossingMap P₀ (0 + 1) j ∘ₗ HopfAlgebra.antipode k) := by
    rw [isCodeValue_toIntegrals_two_crossings_iff (Module.finBasis k A) P₀ 0 0 (-(1 / 2) : ℝ)
      (1 / 2 : ℝ) (by norm_num) (by norm_num), framedContraction_pair_eq_trace _ _ (by simp) rfl]
    rfl
  have h2 : crossingMap P₀ (0 + 1) 1 ∘ₗ HopfAlgebra.antipode k = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp [crossingMap, tilt, hα, coadjoint_counit]
  have h3 : crossingMap P₀ (0 + 1) (-1) ∘ₗ HopfAlgebra.antipode k = HopfAlgebra.antipode k ^ 4 := by
    refine LinearMap.ext fun x => ?_
    simp [crossingMap, tiltPow_neg_one, tiltInv, hα, coadjoint_counit, pow_succ]
  rw [h, h, h2, h3, LinearMap.trace_id]
  exact ⟨Iff.rfl, Iff.rfl⟩

variable {q : kˣ} {ℓ : ℕ} [IsSmallRoot q ℓ]

/-- For odd `ℓ` the counit is the only character of the small quantum group. -/
theorem algHom_smallU_eq_counit (hℓ : Odd ℓ) (χ : SmallU q ℓ →ₐ[k] k) :
    χ = Bialgebra.counitAlgHom k (SmallU q ℓ) := by
  have h0 : ℓ ≠ 0 := (IsSmallRoot.pos q).ne'
  have hE : χ (toSmall q ℓ (gen .E)) = 0 := by
    refine (pow_eq_zero_iff h0).1 ?_
    rw [← map_pow, ← map_pow, Small.toSmall_E_pow, map_zero]
  have hF : χ (toSmall q ℓ (gen .F)) = 0 := by
    refine (pow_eq_zero_iff h0).1 ?_
    rw [← map_pow, ← map_pow, Small.toSmall_F_pow, map_zero]
  have hK : χ (toSmall q ℓ (gen .K)) = χ (toSmall q ℓ (gen .Kinv)) := by
    have h := congrArg (fun x => χ (toSmall q ℓ x)) (E_F_comm (q := q))
    simp only [map_smul, map_sub, map_mul, hE, hF, mul_zero, sub_self, smul_zero] at h
    exact sub_eq_zero.1 h.symm
  have hK2 : χ (toSmall q ℓ (gen .K)) ^ 2 = 1 := by
    rw [sq]
    nth_rw 2 [hK]
    rw [← map_mul, ← map_mul, K_mul_Kinv, map_one, map_one]
  have hK1 : χ (toSmall q ℓ (gen .K)) = 1 := by
    have h : χ (toSmall q ℓ (gen .K)) ^ ℓ = 1 := by
      rw [← map_pow, ← map_pow, Small.toSmall_K_pow, map_one]
    obtain ⟨m, rfl⟩ := hℓ
    rwa [pow_succ, pow_mul, hK2, one_pow, one_mul] at h
  refine Small.smallAlgHom_ext fun g => ?_
  rw [Bialgebra.counitAlgHom_apply, Small.counit_toSmall_gen]
  cases g
  · exact hE
  · exact hF
  · exact hK1
  · exact hK.symm.trans hK1

/-- The dual phase element of the small quantum group is the counit. -/
theorem dualPhase_smallU (hℓ : Odd ℓ) (P₀ : IntegralPair k (SmallU q ℓ)) :
    dualPhase P₀ = Coalgebra.counit :=
  congrArg AlgHom.toLinearMap (algHom_smallU_eq_counit hℓ (dualPhaseAlgHom P₀))

/-- The square of the antipode of the small quantum group on the monomial `F^a K^b E^c`. -/
theorem antipode_antipode_smallPbwBasis (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (smallPbwBasis q ℓ σ)) =
      (qm q ^ (σ.1 : ℕ) * qp q ^ (σ.2.2 : ℕ)) • smallPbwBasis q ℓ σ := by
  have h : (gen .F ^ (σ.1 : ℕ) * gen .K ^ (σ.2.1.val + 1) * gen .E ^ (σ.2.2 : ℕ) : U q) =
      qp q ^ (σ.2.2 : ℕ) •
        (gen .F ^ (σ.1 : ℕ) * gen .K ^ σ.2.1.val * gen .E ^ (σ.2.2 : ℕ) * gen .K) := by
    rw [mono_mul_K, smul_smul, ← mul_pow, mul_comm, qm2_mul_q2, one_pow, one_smul]
  rw [smallPbwBasis_apply, Small.antipode_toSmall, Small.antipode_toSmall, antipode_antipode,
    K_mul_mono, h, smul_smul, smul_mul_assoc, mul_assoc _ (gen .K) (gen .Kinv), K_mul_Kinv,
    mul_one, map_smul]

/-- The fourth power of the antipode of the small quantum group has the trace zero. -/
theorem trace_antipode_pow_four_smallU (hℓ : Odd ℓ) (h1 : ℓ ≠ 1) :
    LinearMap.trace k (SmallU q ℓ) (HopfAlgebra.antipode k ^ 4) = 0 := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  rw [trace_eq_sum_of_basis (smallPbwBasis q ℓ)
    (c := fun σ => (qm q ^ (σ.1 : ℕ) * qp q ^ (σ.2.2 : ℕ)) ^ 2) fun σ => ?_]
  · have h2 : IsPrimitiveRoot (qp q ^ 2) ℓ := by
      refine IsPrimitiveRoot.pow_of_coprime ?_ 2 (Nat.coprime_two_left.2 hℓ)
      have := IsSmallRoot.isPrimitiveRoot (q := q) (ℓ := ℓ)
      rwa [← Units.val_pow_eq_pow_val] at this
    have h3 : ∑ c : Fin ℓ, (qp q ^ (c : ℕ)) ^ 2 = 0 := by
      rw [← h2.geom_sum_eq_zero (by have := IsSmallRoot.pos q (ℓ := ℓ); omega),
        ← Fin.sum_univ_eq_sum_range (fun i => (qp q ^ 2) ^ i)]
      exact Finset.sum_congr rfl fun c _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, h3, mul_zero]
  · rw [pow_succ', pow_succ', pow_succ', pow_one]
    simp only [Module.End.mul_apply]
    rw [antipode_antipode_smallPbwBasis, map_smul, map_smul, antipode_antipode_smallPbwBasis,
      smul_smul, sq]

end Supplements.FramedObject
