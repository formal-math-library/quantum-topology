import Canon.AlgebraicGeometry.Adic.ProEtale.DeRham
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.LineConnection

/-!
# Filtered line bundles with connection

On a curve the trivial line bundle with the connection `f ↦ d f + f ω` and the filtration `Fil⁰ = O_X`,
`Fil¹ = 0` is a filtered module with integrable connection.
-/

open TensorProduct

namespace ComplementaryLemmas

/-- The module `R ⊗_A A` of differentials has no elements of degree two. -/
theorem ι_mul_ι_tensorProduct_self {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (u v : R ⊗[A] A) : ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v = 0 := by
  have h (w : R ⊗[A] A) : ∃ r : R, w = r • (1 ⊗ₜ[A] (1 : A)) :=
    ⟨TensorProduct.rid A R w, by
      rw [smul_tmul', smul_eq_mul, mul_one]
      exact ((TensorProduct.rid A R).symm_apply_apply w).symm⟩
  obtain ⟨r, rfl⟩ := h u
  obtain ⟨s, rfl⟩ := h v
  rw [map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]

variable {R B Ω : Type*} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup Ω] [Module B Ω]
  [Module R Ω]

/-- If there are no differentials of degree two, then `ω ∧ x = 0`. -/
theorem wedgeLeft_eq_zero (h : ∀ u v : Ω, ExteriorAlgebra.ι B u * ExteriorAlgebra.ι B v = 0)
    (M : Type*) [AddCommGroup M] [Module B M] (ω : Ω) (x : Ω ⊗[B] M) :
    Module.wedgeLeft M ω x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul u m => rw [Module.wedgeLeft, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, h, zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- The trivial line bundle with the connection `f ↦ d f + f ω` and the filtration `Fil⁰ = O_X`,
`Fil¹ = 0`, if there are no differentials of degree two. -/
def lineFilteredConnection (d : Derivation R B Ω)
    (h : ∀ u v : Ω, ExteriorAlgebra.ι B u * ExteriorAlgebra.ι B v = 0) (ω : Ω) :
    Module.FilteredConnection d B where
  toFun := lineConnection d ω
  leibniz := lineConnection_leibniz d ω
  integrable := ⟨0, fun b x => by
      simp only [AddMonoidHom.zero_apply, smul_zero, wedgeLeft_eq_zero h, add_zero],
    fun b m => by simp only [AddMonoidHom.zero_apply, wedgeLeft_eq_zero h, neg_zero],
    fun _ => rfl⟩
  finite := inferInstance
  projective := inferInstance
  fil i := if i ≤ 0 then ⊤ else ⊥
  fil_antitone i j hij := by
    by_cases hj : j ≤ 0
    · simp only [if_pos hj, if_pos (hij.trans hj), le_refl]
    · simp only [if_neg hj, bot_le]
  fil_separated := eq_bot_iff.mpr fun x hx => by
    have := (Submodule.mem_iInf _).mp hx 1
    simpa using this
  fil_exhaustive := eq_top_iff.mpr fun x _ => Submodule.mem_iSup_of_mem 0 (by simp)
  fil_complemented i := by
    by_cases hi : i ≤ 0
    · simp only [if_pos hi]; exact isComplemented_top
    · simp only [if_neg hi]; exact isComplemented_bot
  griffiths i e he := by
    by_cases hi : i ≤ 0
    · exact ⟨(d e + e • ω) ⊗ₜ ⟨1, by simp [show i - 1 ≤ 0 by omega]⟩, LinearMap.lTensor_tmul ..⟩
    · simp only [if_neg hi, Submodule.mem_bot] at he
      subst he
      rw [map_zero]
      exact zero_mem _

end ComplementaryLemmas
