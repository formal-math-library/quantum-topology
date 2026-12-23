import Canon.Lemmas.ComplementaryLemmas.Sen.CyclotomicLog

/-!
# The logarithm of a character

On the line `C(η)` the logarithm of the matrix of `σ` is `log η(σ)`.
-/

open Filter Topology Module

namespace ComplementaryLemmas.Sen

/-- Multiplication by `c` on a line as a linear map given by a matrix. -/
theorem toLin_singleton_apply {C : Type*} [Field C] (c x : C) :
    Matrix.toLin (Basis.singleton (Fin 1) C) (Basis.singleton (Fin 1) C) (Matrix.of fun _ _ => c) x =
      c * x := by
  have hx : x = x • Basis.singleton (Fin 1) C 0 := by
    rw [Basis.singleton_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [hx]
  rw [map_smul, Matrix.toLin_self, Fin.sum_univ_one, Basis.singleton_apply, smul_eq_mul,
    smul_eq_mul, mul_one, Matrix.of_apply, mul_comm]

variable {p : ℕ} [Fact p.Prime] {K Kbar C : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  [Field C] [TopologicalSpace C] [IsTopologicalRing C] [MulSemiringAction Gal(Kbar/K) C]
  [ContinuousSMul Gal(Kbar/K) C] [Algebra ℚ_[p] C] [ContinuousSMul ℚ_[p] C]
  [SMulCommClass Gal(Kbar/K) ℚ_[p] C]

/-- The logarithm of the matrix of `σ` on the line `C(η)`. -/
theorem tendsto_cocycleMatrix_twist (η : Gal(Kbar/K) →ₜ* ℤ_[p]ˣ) (σ : Gal(Kbar/K)) :
    Tendsto (fun m : ℕ => ((m.factorial : ℕ) : ℚ_[p])⁻¹ •
      ((SemilinearRep.twist η).cocycleMatrix (Basis.singleton (Fin 1) C) σ ^ m.factorial - 1)) atTop
        (𝓝 (Matrix.of fun _ _ => algebraMap ℚ_[p] C (iwasawaLog p ((η σ : ℤ_[p]) : ℚ_[p])))) := by
  have hU : (SemilinearRep.twist η).cocycleMatrix (Basis.singleton (Fin 1) C) σ =
      Matrix.of fun _ _ => algebraMap ℚ_[p] C ((η σ : ℤ_[p]) : ℚ_[p]) := by
    ext a b
    simp only [SemilinearRep.cocycleMatrix, Matrix.of_apply, Basis.singleton_apply,
      Basis.singleton_repr]
    change ((η σ : ℤ_[p]) : ℚ_[p]) • σ • (1 : C) = _
    rw [smul_one, Algebra.smul_def, mul_one]
  have hpow (u : C) (n : ℕ) : ((Matrix.of fun _ _ : Fin 1 => u) ^ n) 0 0 = u ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, Matrix.of_apply, pow_succ]
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  refine (((continuous_algebraMap ℚ_[p] C).tendsto _).comp (tendsto_iwasawaLog (η σ))).congr
    fun m => ?_
  rw [hU, Function.comp_apply, Matrix.smul_apply, Matrix.sub_apply, hpow, Matrix.one_apply_eq,
    smul_eq_mul, map_mul, map_sub, map_pow, map_one, ← Algebra.smul_def]

end ComplementaryLemmas.Sen
