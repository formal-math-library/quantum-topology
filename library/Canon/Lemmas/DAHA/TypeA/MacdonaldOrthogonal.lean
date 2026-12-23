/-
Macdonald functions for algebraically independent parameters: orthogonality and finite variables.
-/
import Canon.Lemmas.FurtherTheory.DAHA.ParameterMap
import Canon.Lemmas.FurtherTheory.EllipticHall.MacdonaldOperator

/-!
# Macdonald functions and Macdonald polynomials

For algebraically independent `q` and `v` with `t = v²` the Macdonald functions of different
diagrams are orthogonal, and in finitely many variables they are the Macdonald polynomials.  Both
facts hold over a field with square roots of the parameters and descend to smaller fields.

## Main results

* `DAHA.TypeA.isMacdonaldPolynomial_of_map`: a test for Macdonald polynomials in a larger field.
* `DAHA.TypeA.isMacdonaldPolynomial_projection`: Macdonald functions in finitely many variables.
* `DAHA.TypeA.pairing_eq_zero_of_isMacdonaldFunction`: orthogonality.
-/

noncomputable section

open MvPolynomial SymmetricFunction SkeinStructure.Macdonald FurtherTheory
  FurtherTheory.ParameterMap
open SkeinStructure.Deformation (projection)

namespace DAHA.TypeA

/-- A Laurent polynomial is a Macdonald polynomial if it is one over a larger field. -/
theorem isMacdonaldPolynomial_of_map {K L : Type*} [Field K] [Field L] {n : ℕ} {θ : K →+* L}
    {q v : Kˣ} {q' v' : Lˣ} (hq : θ (q : K) = q') (hv : θ (v : K) = v') {μ : YoungDiagram}
    {f : Laurent K n} (h : IsMacdonaldPolynomial q' v' μ (mapCoeff θ f)) :
    IsMacdonaldPolynomial q v μ f where
  length_le := h.length_le
  generic ν hν hd he := h.generic ν hν hd (by
    rw [← map_macdonaldEigenvalue hq hv, ← map_macdonaldEigenvalue hq hv, he])
  symmetric i := AddMonoidAlgebra.ext (Finsupp.ext fun a => θ.injective (by
    have hs := congrArg (fun f => f.coeff a) (h.symmetric i)
    simp only [simpleSwap, AddMonoidAlgebra.coeff_domCongr, coeff_mapCoeff] at hs ⊢
    exact hs))
  monic := θ.injective (by rw [← coeff_mapCoeff, h.monic, map_one])
  triangular a ha := h.triangular a (by
    rw [coeff_mapCoeff]
    exact (map_ne_zero θ).2 ha)
  eigen := by
    have he := h.eigen
    rw [← mapCoeff_apply (operatorLifts_macdonaldOperator hq hv)] at he
    refine AddMonoidAlgebra.ext (Finsupp.ext fun a => θ.injective ?_)
    have := congrArg (fun f => f.coeff a) he
    simpa [coeff_mapCoeff, map_macdonaldEigenvalue hq hv] using this

/-- The symmetric functions in finitely many variables over a larger field. -/
theorem map_projection {K L : Type*} [Field K] [Field L] (θ : K →+* L) (n : ℕ)
    (F : MvPolynomial ℕ K) :
    projection L n (MvPolynomial.map θ F) = mapCoeff θ (projection K n F) := by
  refine RingHom.congr_fun (f := (projection L n).toRingHom.comp (MvPolynomial.map θ))
    (g := (mapCoeff θ).comp (projection K n).toRingHom)
    (MvPolynomial.ringHom_ext (fun c => ?_) fun m => ?_) F
  · simp [mapCoeff]
  · simp only [projection, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X,
      aeval_X, JacobiTrudi.map_completeHom]
    exact congrArg (JacobiTrudi.completeHom · (m + 1)) (funext fun j => by simp [mapCoeff, mon])

/-- The scalar product over a larger field. -/
theorem map_pairing {K L : Type*} [Field K] [Field L] (θ : K →+* L) (q t : K)
    (f g : MvPolynomial ℕ K) :
    θ (pairing q t f g) = pairing (θ q) (θ t) (MvPolynomial.map θ f) (MvPolynomial.map θ g) := by
  have hw : ∀ α, θ (pairingWeight q t α) = pairingWeight (θ q) (θ t) α := fun α => by
    simp [pairingWeight, partRatio, Finsupp.prod]
  rw [pairing_apply, pairing_apply, support_map_of_injective _ θ.injective, map_sum]
  simp only [map_mul, hw, coeff_map]

variable {K : Type*} [Field K] [CharZero K]

/-- Algebraically independent parameters are independent. -/
theorem independentParameters_of_algebraicIndependent {q v : Kˣ}
    (h : AlgebraicIndependent ℚ ![(q : K), v]) : IndependentParameters q v := by
  simpa [IndependentParameters] using (linearIndependent_zpow_mul_zpow h).restrict_scalars' ℤ

variable {q t : K} {μ ν : YoungDiagram} {F G : MvPolynomial ℕ K}

/-- Over a field with square roots of the parameters a Macdonald function is a Macdonald polynomial
in finitely many variables. -/
theorem isMacdonaldPolynomial_mapCoeff_projection (h : AlgebraicIndependent ℚ ![q, t])
    (hF : IsMacdonaldFunction q t μ F) {L : Type*} [Field L] [CharZero L] [_root_.Algebra K L]
    {r v : Lˣ} (hr : (r : L) ^ 2 = algebraMap K L q) (hv : (v : L) ^ 2 = algebraMap K L t) {n : ℕ}
    (hn : μ.colLen 0 ≤ n + 1) :
    IsMacdonaldPolynomial (r ^ 2) v μ (mapCoeff (algebraMap K L) (projection K n F)) := by
  have hrv : AlgebraicIndependent ℚ ![(r : L), v] := algebraicIndependent_of_pow (a := 2) (b := 2)
    (by rw [hr, hv]; exact algebraicIndependent_algebraMap h)
  have hgen : IndependentParameters (r ^ 2) v := independentParameters_of_algebraicIndependent (by
    simpa using algebraicIndependent_zpow hrv two_ne_zero one_ne_zero)
  rw [← map_projection]
  exact SkeinStructure.Macdonald.isMacdonaldPolynomial_projection hgen (by
    rw [hr, hv]; exact isMacdonaldFunction_map h hF) hn

/-- In finitely many variables a Macdonald function is monic and triangular. -/
theorem coeff_projection_of_isMacdonaldFunction (h : AlgebraicIndependent ℚ ![q, t])
    (hF : IsMacdonaldFunction q t μ F) {n : ℕ} (hn : μ.colLen 0 ≤ n + 1) :
    (projection K n F).coeff (partitionExponent n μ) = 1 ∧
      ∀ b, (projection K n F).coeff b ≠ 0 → IsDominated b μ := by
  obtain ⟨-, r, v, -, -, hr, hv⟩ := exists_sqrt h
  have hM := isMacdonaldPolynomial_mapCoeff_projection h hF hr hv hn
  refine ⟨(algebraMap K (AlgebraicClosure K)).injective ?_, fun b hb => (hM.triangular b ?_).2⟩
  · rw [← coeff_mapCoeff, hM.monic, map_one]
  · rw [coeff_mapCoeff]
    exact (map_ne_zero _).2 hb

/-- **In finitely many variables a Macdonald function is a Macdonald polynomial.** -/
theorem isMacdonaldPolynomial_projection {q v : Kˣ} (h : AlgebraicIndependent ℚ ![(q : K), v])
    (hF : IsMacdonaldFunction (q : K) ((v : K) ^ 2) μ F) {n : ℕ} (hn : μ.colLen 0 ≤ n + 1) :
    IsMacdonaldPolynomial q v μ (projection K n F) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) q) two_pos
  have hr0 : r ≠ 0 := fun h0 => q.ne_zero (by simpa [h0] using hr.symm)
  refine isMacdonaldPolynomial_of_map (θ := algebraMap K (AlgebraicClosure K)) (by simp [hr])
    (Units.coe_map _ v).symm (isMacdonaldPolynomial_mapCoeff_projection (r := Units.mk0 r hr0)
      ?_ hF hr (by simp) hn)
  simpa using algebraicIndependent_zpow h one_ne_zero two_ne_zero

/-- **Macdonald functions of different diagrams are orthogonal.** -/
theorem pairing_eq_zero_of_isMacdonaldFunction (h : AlgebraicIndependent ℚ ![q, t]) (hne : μ ≠ ν)
    (hF : IsMacdonaldFunction q t μ F) (hG : IsMacdonaldFunction q t ν G) :
    pairing q t (powerSumCoords K F) (powerSumCoords K G) = 0 := by
  obtain ⟨f, r, v, hfr, hfv, hr, hv⟩ := exists_sqrt h
  have hrv := algebraicIndependent_variables f
  rw [hfr, hfv] at hrv
  obtain ⟨P, hU, horth, -⟩ := exists_orthogonal (r := r⁻¹) (v := v⁻¹)
    (independentParameters_of_algebraicIndependent (by
      simpa using algebraicIndependent_zpow hrv (a := -2) (b := -1) (by decide) (by decide)))
  have horth' : ∀ μ ν, μ ≠ ν → pairing (algebraMap K (AlgebraicClosure K) q)
      (algebraMap K (AlgebraicClosure K) t) (powerSumCoords _ (P μ)) (powerSumCoords _ (P ν)) =
        0 := by
    simpa [← hr, ← hv] using horth
  obtain ⟨-, -, h1⟩ := pow_ne_one_of_algebraicIndependent
    (algebraicIndependent_algebraMap (L := AlgebraicClosure K) h)
  have hP : ∀ {μ F}, IsMacdonaldFunction q t μ F → MvPolynomial.map (algebraMap K _) F = P μ :=
    fun hF => eq_of_isMacdonaldFunction hU horth' (fun k hk => (h1 k hk).1)
      (fun k hk => (h1 k hk).2) (isMacdonaldFunction_map h hF)
  refine (algebraMap K (AlgebraicClosure K)).injective ?_
  rw [map_pairing, map_powerSumCoords, map_powerSumCoords, hP hF, hP hG, horth' μ ν hne, map_zero]

end DAHA.TypeA

end
