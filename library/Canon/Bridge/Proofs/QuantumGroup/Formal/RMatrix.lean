/-
The R-matrix of `U_√h` in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Monomials
import Canon.Bridge.Proofs.QuantumGroup.Formal.Equiv
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedCartan
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RootWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RibbonSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads

/-!
# The R-matrix `D Θ⁻¹` of `U_√h` in the two parts of the library

The Cartan part, the quasi-R-matrix and the R-matrix of this library are those of the other one,
read in the completed tensor square.

## Main statements

* `Bridge.UhFormal.gramMatrix_inv`: the inverse Gram matrix is `(d_i c_ij d_j)`.
* `Bridge.UhFormal.square_diagonalPart`: the Cartan part.
* `Bridge.UhFormal.square_quasiRMatrixOp`: the quasi-R-matrix.
* `Bridge.UhFormal.square_rMatrixOp`: the R-matrix.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I}

/-- The inverse of the Gram matrix of the coroots has the entries `d_i c_ij d_j`. -/
theorem gramMatrix_inv (hC : C.IsFiniteType) :
    (gramMatrix C.toOther.a (scaling k C))⁻¹ = Matrix.of fun i j => algebraMap ℚ k
      (C.d i * QuantumGroup.UhB.rMatrix.invPairing C i j * C.d j) := by
  refine Matrix.inv_eq_left_inv (Matrix.ext fun j l => ?_)
  have hd : ∀ i, (C.d i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hs : ∀ i, ((scaling k C i)⁻¹ : kˣ).val = algebraMap ℚ k (C.d i : ℚ)⁻¹ := fun i => by
    rw [Units.val_inv_eq_inv_val, scaling_val, map_inv₀, map_natCast]
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, gramMatrix, hs, QuantumGroup.CartanDatum.toOther_a]
  have e := QuantumGroup.UhB.rMatrix.sum_invPairing_mul_cartan hC.isUnit_det_pairing j l
  calc ∑ i, algebraMap ℚ k (C.d j * QuantumGroup.UhB.rMatrix.invPairing C j i * C.d i) *
        ((C.cartan l i : k) * algebraMap ℚ k (C.d i : ℚ)⁻¹)
      = algebraMap ℚ k ((C.d j : ℚ) * ((∑ i, (C.d i : ℚ) *
          QuantumGroup.UhB.rMatrix.invPairing C i j * (C.cartan i l : ℚ)) / C.d l)) := by
        rw [Finset.sum_div, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : (C.d i : ℚ) * C.cartan i l = C.d l * C.cartan l i := by
          exact_mod_cast C.symm i l
        rw [← map_intCast (algebraMap ℚ k), ← map_mul, ← map_mul,
          QuantumGroup.UhB.rMatrix.invPairing_symm C i j]
        congr 1
        field_simp [hd]
        linear_combination -QuantumGroup.UhB.rMatrix.invPairing C j i * hsym
    _ = _ := by
        rw [e]
        split_ifs with hjl
        · subst hjl
          rw [one_div, mul_inv_cancel₀ (hd _), map_one]
        · rw [zero_div, mul_zero, map_zero]

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- The variable times the parameter is half its square. -/
theorem X_mul_parameter :
    (X * UhSqrt.parameter k : k⟦X⟧) = X ^ 2 * PowerSeries.C (algebraMap ℚ k (1 / 2)) := by
  rw [parameter_eq, QuantumGroup.UhB.sqrtHom_C, RingHom.id_apply]
  ring

omit [Fintype I] [DecidableEq I] [CharZero k] [Algebra ℚ k] in
/-- Scalar series in `h` are scalar series in `√h`. -/
theorem squareParameter_scalar {A : Type*} [Ring A] [Algebra k A] (r : k⟦X⟧) :
    Canon.HAdic.squareParameter (k := k) (scalarSeries (A := A) r) =
      scalarSeries (Canon.HAdic.squareParameter (k := k) r) := by
  ext m
  simp only [Canon.HAdic.coeff_squareParameter, scalarSeries, PowerSeries.coeff_map]
  split_ifs <;> simp

/-- The Cartan part `D`. -/
theorem square_diagonalPart (hC : C.IsFiniteType) :
    square k C (QuantumGroup.UhB.diagonalPart k C (UhSqrt.parameter k) hC :
        (Hadic.completedTensor k (U k C) (U k C))ˣ) =
      rootMk C.toOther.a (scaling k C) 2 (Canon.HAdic.squareParameter (k := k)
        (cartanFactor (gramMatrix C.toOther.a (scaling k C))⁻¹)) := by
  set Y := QuantumGroup.UhB.rMatrix.cartanExponent k C (UhSqrt.parameter k)
  set y : ⨂[k] _ : Fin 2, Free I k := algebraMap ℚ k (1 / 2) •
    ∑ i, ∑ j, (gramMatrix C.toOther.a (scaling k C))⁻¹ i j • cartanPair i j
  have hy : (X * UhSqrt.parameter k : k⟦X⟧) • square k C Y =
      (X : k⟦X⟧) ^ 2 • rootMk C.toOther.a (scaling k C) 2 (PowerSeries.C y) := by
    rw [rootMk_C_cartanExponent, X_mul_parameter, mul_smul]
    congr 1
    simp only [Y, QuantumGroup.UhB.rMatrix.cartanExponent, map_sum, map_smul, square_tmul,
      legHom_H, rootPlace_rootLeg, Finset.smul_sum, smul_smul, gramMatrix_inv hC, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_mul, ← algebraMap_smul k⟦X⟧ (_ * _ : k)]
    rfl
  change square k C (Hadic.exp k ((X * UhSqrt.parameter k : k⟦X⟧) • Y)) = _
  refine (Hadic.map_exp k (square k C).toAlgHom
    ⟨UhSqrt.parameter k • Y, mul_smul _ _ _⟩).trans ?_
  change Hadic.exp k (square k C _) = _
  rw [map_smul, hy]
  refine Hadic.tsum_eq_of_hasSum k ?_
  change Canon.HasAdicSum (X : k⟦X⟧) _ _
  convert hasAdicSum_rootMk_expSeries (a := C.toOther.a) (d := scaling k C) y using 1
  · funext m
    rw [smul_pow, smul_smul, ← pow_mul, mul_comm]
  · rfl

/-- A term of the quasi-R-matrix. -/
theorem square_quasiRTerm (hC : C.IsFiniteType) (w : List I) (n : Fin w.length → ℕ) :
    square k C (QuantumGroup.UhB.quasiRMatrixOp.term k C (UhSqrt.parameter k) w n) =
      rootMk C.toOther.a (scaling k C) 2 (Canon.HAdic.squareParameter (k := k)
        (quasiRTerm C.toOther.a (scaling k C) w n)) := by
  have hF : ∀ r : Fin w.length,
      ((-1) ^ n r * (((QuantumGroup.UhB.q k (UhSqrt.parameter k) ^ C.d (w.get r)) ^
          (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
        QuantumGroup.dividedPowerB (QuantumGroup.UhB.q k (UhSqrt.parameter k) ^ C.d (w.get r))
          (QuantumGroup.UhB.negRootVector k C (UhSqrt.parameter k) w r) (n r) =
      ofFormal C (((-1) ^ n r * ((q (scaling k C) (w.get r) ^ (-((n r).choose 2 : ℤ)) :
          k⟦X⟧ˣ) : k⟦X⟧) * invFactorial (scaling k C) (w.get r) (n r)) •
        rootVectorF C.toOther.a (scaling k C) w r ^ n r) := fun r => by
    rw [negRootVector_eq hC, dividedPowerB_ofFormal, ← Algebra.smul_def, ofFormal_smul,
      ofFormal_smul, smul_smul, map_mul, map_mul]
    simp only [map_pow, map_neg, map_one, squareParameter_q_zpow]
  have hE : ∀ r : Fin w.length,
      ((((QuantumGroup.UhB.q k (UhSqrt.parameter k) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((QuantumGroup.UhB.q k (UhSqrt.parameter k) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^
            n r) • QuantumGroup.UhB.posRootVector k C (UhSqrt.parameter k) w r ^ n r =
      ofFormal C ((((q (scaling k C) (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q (scaling k C) (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r •
        rootVectorE C.toOther.a (scaling k C) w r ^ n r) := fun r => by
    have h1 := squareParameter_q_zpow (C := C) (k := k) (w.get r) 1
    have h2 := squareParameter_q_zpow (C := C) (k := k) (w.get r) (-1)
    rw [zpow_one, zpow_one] at h1
    rw [zpow_neg_one, zpow_neg_one] at h2
    rw [posRootVector_eq hC, ofFormal_smul, map_pow, map_pow, map_sub, h1, h2]
  have hs : ∀ (f : Fin w.length → k⟦X⟧)
      (v : Fin w.length → Canon.FormalQuantumGroup C.toOther.a (scaling k C)),
      (List.ofFn fun r => ofFormal C (f r • v r)).reverse.prod =
        Canon.HAdic.squareParameter (k := k) (∏ r, f r) •
          ofFormal C (List.ofFn v).reverse.prod := fun f v => by
    rw [← ofFormal_smul, ← prod_reverse_ofFn_smul, map_list_prod, List.map_reverse, List.map_ofFn]
    rfl
  have hsc : ∀ r : k⟦X⟧, rootMk C.toOther.a (scaling k C) 2
      (Canon.HAdic.squareParameter (k := k) (scalarSeries r)) =
        algebraMap k⟦X⟧ (Power k C 2) (Canon.HAdic.squareParameter (k := k) r) := fun r => by
    rw [squareParameter_scalar, algebraMap_rootPower]
  have hv : ∀ v : Fin w.length → PowerSeries (Free I k),
      (List.ofFn fun r => Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) (v r) ^ n r
        ).reverse.prod = Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
          (List.ofFn fun r => v r ^ n r).reverse.prod := fun v => by
    rw [map_list_prod, List.map_reverse, List.map_ofFn]
    simp only [Function.comp_def, map_pow]
  rw [quasiRTerm, map_mul, map_mul, map_mul, map_mul, ← rootLeg_mk, ← rootLeg_mk, hsc,
    ← Algebra.smul_def, ← hv, ← hv, QuantumGroup.UhB.quasiRMatrixOp.term]
  simp only [hF, hE, hs, square_tmul, map_smul, legHom_ofFormal, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← map_mul, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun r _ => ?_
  ring

/-- The quasi-R-matrix `Θ`. -/
theorem square_quasiRMatrixOp (hC : C.IsFiniteType) (w : List I) :
    square k C (QuantumGroup.UhB.quasiRMatrixOp k C (UhSqrt.parameter k) w) =
      rootMk C.toOther.a (scaling k C) 2 (Canon.HAdic.squareParameter (k := k)
        (quasiRMatrix C.toOther.a (scaling k C) w)) := by
  classical
  have hzero : ∀ (n : Fin w.length → ℕ) (m : ℕ), m < ∑ r, n r →
      coeff m (quasiRTerm C.toOther.a (scaling k C) w n) = 0 := fun n m hm => by
    obtain ⟨c, hc⟩ := exists_quasiRTerm_eq (D := C.toOther) (d := scaling k C) n
    rw [hc, coeff_scalarSeries_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [coeff_X_pow_mul', if_neg (by omega), zero_smul]
  have hsum : Hadic.HasSum k
      (fun n => square k C (QuantumGroup.UhB.quasiRMatrixOp.term k C (UhSqrt.parameter k) w n))
      (rootMk C.toOther.a (scaling k C) 2 (Canon.HAdic.squareParameter (k := k)
        (quasiRMatrix C.toOther.a (scaling k C) w))) := by
    simp only [square_quasiRTerm hC]
    exact hasAdicSum_quasiRMatrix hzero
  rw [← (square k C).apply_symm_apply (rootMk _ _ _ _)]
  refine congrArg (square k C) (Hadic.tsum_eq_of_hasSum k ?_)
  simpa using hsum.map k (square k C).symm.toLinearMap

/-- The R-matrix `R = D Θ⁻¹`. -/
theorem square_rMatrixOp (hC : C.IsFiniteType) {w : List I}
    (h : IsStandardData C.toOther (scaling k C) w) :
    square k C (QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w) = rootRMatrix h := by
  have hu := constantCoeff_quasiRMatrix C.toOther.a (scaling k C) w
  have hinv : Ring.inverse (QuantumGroup.UhB.quasiRMatrixOp k C (UhSqrt.parameter k) w) =
      (square k C).symm (rootMk C.toOther.a (scaling k C) 2 (Canon.HAdic.squareParameter (k := k)
        (PowerSeries.invOfUnit (quasiRMatrix C.toOther.a (scaling k C) w) 1))) := by
    refine Hopf.ringInverse_eq_of_mul_eq_one ?_ ?_ <;> refine (square k C).injective ?_ <;>
      rw [map_mul, map_one, AlgEquiv.apply_symm_apply, square_quasiRMatrixOp hC, ← map_mul,
        ← map_mul]
    · rw [PowerSeries.mul_invOfUnit _ _ (by simpa using hu), map_one, map_one]
    · rw [PowerSeries.invOfUnit_mul _ _ (by simpa using hu), map_one, map_one]
  rw [QuantumGroup.UhB.rMatrixOp, hinv, map_mul, square_diagonalPart hC,
    AlgEquiv.apply_symm_apply, coe_rootRMatrix, rMatrixSeries, map_mul, map_mul]

end Bridge.UhFormal
