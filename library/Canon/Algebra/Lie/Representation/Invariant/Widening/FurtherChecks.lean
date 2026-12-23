import Canon.Algebra.Lie.Representation.Invariant.Widening.Agreement
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace LieAlgebra.JHalfBasisChange

variable {K L ι ι' : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

omit [CharZero K] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- Substituting linear forms `ℓ i` into a power series `g` whose part of each degree `n` is the
part of degree `n` of the polynomial `p n`: the coefficient of `e` in the result is the
coefficient of `e` in `p |e|` with the `ℓ i` put in. -/
theorem coeff_subst_of_homogeneous (ℓ : ι → MvPolynomial ι' K)
    (hℓ : ∀ i, (ℓ i).IsHomogeneous 1) (g : MvPowerSeries ι K) (p : ℕ → MvPolynomial ι K)
    (hg : ∀ d, MvPowerSeries.coeff d g = MvPolynomial.coeff d (p d.degree)) (e : ι' →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (fun i => (ℓ i : MvPowerSeries ι' K)) g) =
      MvPolynomial.coeff e (MvPolynomial.aeval ℓ (p e.degree)) := by
  have ha : MvPowerSeries.HasSubst (fun i => (ℓ i : MvPowerSeries ι' K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
      exact (hℓ i).coeff_eq_zero (by simp)
  have hcoe : ∀ q : MvPolynomial ι K,
      MvPolynomial.aeval (fun i => (ℓ i : MvPowerSeries ι' K)) q =
        ((MvPolynomial.aeval ℓ q : MvPolynomial ι' K) : MvPowerSeries ι' K) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [← MvPowerSeries.c_eq_algebraMap]
    | add p q hp hq => simp [hp, hq, MvPolynomial.coe_add]
    | mul_X p i hp => simp [hp, MvPolynomial.coe_mul]
  have hmon : ∀ d : ι →₀ ℕ, (d.prod fun s n => (ℓ s : MvPowerSeries ι' K) ^ n) =
      ((d.prod fun s n => ℓ s ^ n : MvPolynomial ι' K) : MvPowerSeries ι' K) := by
    intro d
    simp only [Finsupp.prod, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod, map_pow]
  have hhom : ∀ d : ι →₀ ℕ,
      (d.prod fun s n => ℓ s ^ n : MvPolynomial ι' K).IsHomogeneous d.degree := by
    intro d
    have h := MvPolynomial.IsHomogeneous.prod d.support (fun s => ℓ s ^ d s) (fun s => 1 * d s)
      (fun s _ => (hℓ s).pow (d s))
    simp only [one_mul] at h
    rw [Finsupp.degree_apply]
    exact h
  rw [← MvPolynomial.coeff_coe, ← hcoe, ← MvPowerSeries.subst_coe, MvPowerSeries.coeff_subst ha,
    MvPowerSeries.coeff_subst ha]
  congr 1
  ext d
  by_cases hd : d.degree = e.degree
  · rw [hg, hd, MvPolynomial.coeff_coe]
  · rw [hmon, MvPolynomial.coeff_coe, (hhom d).coeff_eq_zero (Ne.symm hd)]
    simp

omit [CharZero K] in
/-- A matrix `P` with a right inverse `Q` between index types in bijection, and two matrices `A`,
`A'` with `A(ℓ) P = P A'`, where `A(ℓ)` is `A` with the linear forms `ℓ i` put in for the
variables. Then the series `det (∑_n c_n A^n)` goes to `det (∑_n c_n A'^n)` under the
substitution of the `ℓ i`. -/
theorem subst_det_of_intertwine (ℓ : ι → MvPolynomial ι' K) (hℓ : ∀ i, (ℓ i).IsHomogeneous 1)
    (e : ι ≃ ι') (P : Matrix ι ι' K) (Q : Matrix ι' ι K) (hPQ : P * Q = 1)
    (A : Matrix ι ι (MvPolynomial ι K)) (A' : Matrix ι' ι' (MvPolynomial ι' K))
    (hint : A.map (MvPolynomial.aeval ℓ) * P.map MvPolynomial.C = P.map MvPolynomial.C * A')
    (c : ℕ → K) :
    MvPowerSeries.subst (fun i => (ℓ i : MvPowerSeries ι' K))
        (Matrix.of fun k l (α : ι →₀ ℕ) =>
          c α.degree * MvPolynomial.coeff α ((A ^ α.degree) k l) :
            Matrix ι ι (MvPowerSeries ι K)).det =
      (Matrix.of fun k l (α : ι' →₀ ℕ) =>
          c α.degree * MvPolynomial.coeff α ((A' ^ α.degree) k l) :
            Matrix ι' ι' (MvPowerSeries ι' K)).det := by
  have ha : MvPowerSeries.HasSubst (fun i => (ℓ i : MvPowerSeries ι' K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
      exact (hℓ i).coeff_eq_zero (by simp)
  set E : Matrix ι ι (MvPowerSeries ι K) := Matrix.of fun k l (α : ι →₀ ℕ) =>
    c α.degree * MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  set E' : Matrix ι' ι' (MvPowerSeries ι' K) := Matrix.of fun k l (α : ι' →₀ ℕ) =>
    c α.degree * MvPolynomial.coeff α ((A' ^ α.degree) k l) with hE'def
  have hE' : ∀ k l (d : ι' →₀ ℕ), MvPowerSeries.coeff d (E' k l) =
      c d.degree * MvPolynomial.coeff d ((A' ^ d.degree) k l) := fun _ _ _ => rfl
  have hΨE : ∀ k l (d : ι' →₀ ℕ),
      MvPowerSeries.coeff d (MvPowerSeries.subst (fun i => (ℓ i : MvPowerSeries ι' K)) (E k l)) =
        c d.degree * MvPolynomial.coeff d (MvPolynomial.aeval ℓ ((A ^ d.degree) k l)) := by
    intro k l d
    rw [coeff_subst_of_homogeneous ℓ hℓ (E k l)
      (fun n => MvPolynomial.C (c n) * (A ^ n) k l) ?_ d]
    · rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
    · intro d
      rw [MvPolynomial.coeff_C_mul]
      rfl
  have hintn : ∀ n, A.map (MvPolynomial.aeval ℓ) ^ n * P.map MvPolynomial.C =
      P.map MvPolynomial.C * A' ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hint, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hmapn : ∀ n, (A ^ n).map (MvPolynomial.aeval ℓ) = A.map (MvPolynomial.aeval ℓ) ^ n := by
    intro n
    rw [← AlgHom.mapMatrix_apply, map_pow, AlgHom.mapMatrix_apply]
  have hEint : E.map (MvPowerSeries.substAlgHom ha) * P.map MvPowerSeries.C =
      P.map MvPowerSeries.C * E' := by
    refine Matrix.ext fun k l => MvPowerSeries.ext fun d => ?_
    have hpoly : ∑ m, MvPolynomial.coeff d (MvPolynomial.aeval ℓ ((A ^ d.degree) k m)) * P m l =
        ∑ m, P k m * MvPolynomial.coeff d ((A' ^ d.degree) m l) := by
      have h := congrArg (fun M => MvPolynomial.coeff d (M k l)) (hintn d.degree)
      rw [← hmapn] at h
      simp only [Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul]
      ring
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, MvPowerSeries.coeff_mul_C,
      MvPowerSeries.coeff_C_mul, MvPowerSeries.substAlgHom_apply, hΨE, hE']
    calc _ = c d.degree *
          ∑ m, MvPolynomial.coeff d (MvPolynomial.aeval ℓ ((A ^ d.degree) k m)) * P m l := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ = c d.degree * ∑ m, P k m * MvPolynomial.coeff d ((A' ^ d.degree) m l) := by rw [hpoly]
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
  set Pc : Matrix ι ι' (MvPowerSeries ι' K) := P.map MvPowerSeries.C with hPc
  set Qc : Matrix ι' ι (MvPowerSeries ι' K) := Q.map MvPowerSeries.C with hQc
  have hPQc : Pc * Qc = 1 := by
    rw [hPc, hQc, ← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hE2 : E.map (MvPowerSeries.substAlgHom ha) = Pc * E' * Qc := by
    calc E.map (MvPowerSeries.substAlgHom ha) =
        E.map (MvPowerSeries.substAlgHom ha) * (Pc * Qc) := by rw [hPQc, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hEint]
  have hsplit : Pc * E' * Qc = Pc.submatrix id e * E'.submatrix e e * Qc.submatrix e id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [← MvPowerSeries.coe_substAlgHom ha, AlgHom.map_det, AlgHom.mapMatrix_apply, hE2, hsplit,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    mul_comm (Pc.submatrix id e).det, mul_assoc, ← Matrix.det_mul, Matrix.submatrix_mul_equiv,
    hPQc, Matrix.submatrix_id_id, Matrix.det_one, mul_one]

omit [CharZero K] [Fintype ι] [DecidableEq ι] [DecidableEq ι'] in
/-- The change-of-basis forms as power series: `∑_j (b.repr (b' j) i) X_j` is the polynomial
`∑_j C (b.repr (b' j) i) * X_j` seen as a power series. -/
theorem changeForms_eq_coe (b : Module.Basis ι K L) (b' : Module.Basis ι' K L) :
    (fun i => ∑ j, b.repr (b' j) i • (MvPowerSeries.X j : MvPowerSeries ι' K)) =
      fun i => ((∑ j, MvPolynomial.C (b.repr (b' j) i) * MvPolynomial.X j :
        MvPolynomial ι' K) : MvPowerSeries ι' K) := by
  funext i
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  simp [MvPowerSeries.smul_eq_C_mul]

omit [CharZero K] [DecidableEq ι] [DecidableEq ι'] in
/-- The matrix of `ad x` in the coordinates of `b`, with the coordinates
`X_i = ∑_j (b.repr (b' j) i) X'_j` put in, times the change-of-basis matrix `b.toMatrix b'`, is
`b.toMatrix b'` times the matrix of `ad x` in the coordinates `X'` of `b'`. -/
theorem adMatrix_intertwine (b : Module.Basis ι K L) (b' : Module.Basis ι' K L) :
    (Matrix.of fun k l => ∑ i, MvPolynomial.X i *
        MvPolynomial.C (LieAlgebra.structureConstants b i l k) :
          Matrix ι ι (MvPolynomial ι K)).map
        (MvPolynomial.aeval fun i => ∑ j, MvPolynomial.C (b.repr (b' j) i) * MvPolynomial.X j) *
      (b.toMatrix b').map MvPolynomial.C =
    (b.toMatrix b').map MvPolynomial.C *
      (Matrix.of fun k l => ∑ i, MvPolynomial.X i *
        MvPolynomial.C (LieAlgebra.structureConstants b' i l k) :
          Matrix ι' ι' (MvPolynomial ι' K)) := by
  have h1 : ∀ j l k, b.repr ⁅b' j, b' l⁆ k =
      ∑ m, (∑ i, b.repr (b' j) i * LieAlgebra.structureConstants b i m k) * b.repr (b' l) m := by
    intro j l k
    conv_lhs => rw [← b.sum_repr (b' j), ← b.sum_repr (b' l)]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, LieAlgebra.structureConstants,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ j l k, b.repr ⁅b' j, b' l⁆ k =
      ∑ m, b.repr (b' m) k * LieAlgebra.structureConstants b' j l m := by
    intro j l k
    conv_lhs => rw [← b'.sum_repr ⁅b' j, b' l⁆]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, LieAlgebra.structureConstants]
    exact Finset.sum_congr rfl fun m _ => by ring
  refine Matrix.ext fun k l => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Module.Basis.toMatrix_apply,
    map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  trans ∑ j, MvPolynomial.X j * MvPolynomial.C (b.repr ⁅b' j, b' l⁆ k)
  · simp only [h1, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · simp only [h2, Finset.mul_sum, map_sum, map_mul]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring

/-- Change of basis for `j`: for two finite bases `b`, `b'` of `L`, `jSeries b'` is `jSeries b`
with the coordinates `X_i` of `x` in the basis `b` replaced by their expressions
`∑_j (b.repr (b' j) i) X'_j` in the coordinates `X'` of `x` in the basis `b'`.
Regime: a Lie algebra with a finite basis over a field of characteristic zero.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.7, unnumbered.
Catalogue: qt-def-duflo-j-function. -/
theorem jSeries_basis_change (b : Module.Basis ι K L) (b' : Module.Basis ι' K L) :
    LieAlgebra.jSeries b' =
      MvPowerSeries.subst
        (fun i => ∑ j, b.repr (b' j) i • (MvPowerSeries.X j : MvPowerSeries ι' K))
        (LieAlgebra.jSeries b) := by
  rw [changeForms_eq_coe]
  refine (subst_det_of_intertwine _ (fun i => ?_) (b.indexEquiv b') (b.toMatrix b')
    (b'.toMatrix b) (Module.Basis.toMatrix_mul_toMatrix_flip b b') _ _ (adMatrix_intertwine b b')
    (fun n => if Even n then ((2 : K) ^ n * (n + 1).factorial)⁻¹ else 0)).symm
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X K j).C_mul (b.repr (b' j) i)

/-- Change of basis for `j^{1/2}`: for two finite bases `b`, `b'` of `L`, `jHalfSeries b'` is the
image of `jHalfSeries b` under the induced linear change of coordinates, the coordinates `X_i`
of `x = ∑ X_i b_i` being replaced by `∑_j (b.repr (b' j) i) X'_j`, where `x = ∑ X'_j b'_j`. So
the series is one element of the completed symmetric algebra of the dual of `L`, whatever the
basis.
Regime: a Lie algebra with a finite basis over a field of characteristic zero; the super case is
not covered.
See more: Bar-Natan–Le–Thurston, *Two applications of elementary knot theory to Lie algebras and
Vassiliev invariants*, §1.1, unnumbered.
Catalogue: qt-def-duflo-j-function. -/
theorem jHalfSeries_basis_change (b : Module.Basis ι K L) (b' : Module.Basis ι' K L) :
    LieAlgebra.jHalfSeries b' =
      MvPowerSeries.subst
        (fun i => ∑ j, b.repr (b' j) i • (MvPowerSeries.X j : MvPowerSeries ι' K))
        (LieAlgebra.jHalfSeries b) := by
  have ha0 : ∀ i, MvPowerSeries.constantCoeff
      (∑ j, b.repr (b' j) i • (MvPowerSeries.X j : MvPowerSeries ι' K)) = 0 := by
    intro i
    simp [MvPowerSeries.smul_eq_C_mul]
  have ha : MvPowerSeries.HasSubst
      (fun i => ∑ j, b.repr (b' j) i • (MvPowerSeries.X j : MvPowerSeries ι' K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  symm
  rw [LieAlgebra.JHalfAgreement.eq_jHalfSeries_iff]
  constructor
  · have h1 : MvPowerSeries.subst
        (fun i => ∑ j, b.repr (b' j) i • (MvPowerSeries.X j : MvPowerSeries ι' K))
        (1 : MvPowerSeries ι K) = 1 := by
      rw [← MvPowerSeries.coe_substAlgHom ha, map_one]
    have h0 := MvPowerSeries.constantCoeff_subst_eq_zero ha ha0
      (f := LieAlgebra.jHalfSeries b - 1)
      (by rw [map_sub, LieAlgebra.JHalfAgreement.constantCoeff_jHalfSeries, map_one, sub_self])
    rw [MvPowerSeries.subst_sub ha, h1, map_sub, map_one, sub_eq_zero] at h0
    exact h0
  · rw [← MvPowerSeries.subst_pow ha, LieAlgebra.JHalfAgreement.jHalfSeries_pow_two,
      jSeries_basis_change b b']

end LieAlgebra.JHalfBasisChange
