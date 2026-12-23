import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Local equations with split Jacobian

A standard smooth algebra is the quotient of a polynomial algebra by equations whose Jacobian
matrix has a right inverse over it, so every smooth algebra is Zariski locally of that form: the
classical derived zero loci.

## Main results

* `DerivedGeometry.Koszul.exists_split_jacobian`: standard smooth algebras.
* `DerivedGeometry.Koszul.exists_span_eq_top_split_jacobian`: smooth algebras, on a cover.
* `DerivedGeometry.Koszul.exists_algebra_away`: near a prime, as `H₀` of the semifree algebra of
  equations with split injective Jacobian.
-/

universe u v

open MvPolynomial

namespace DerivedGeometry.Koszul

variable (k : Type u) [CommRing k] (B : Type v) [CommRing B] [Algebra k B]

/-- A standard smooth algebra has generators and equations whose Jacobian has a right inverse. -/
theorem exists_split_jacobian [Algebra.IsStandardSmooth k B] :
    ∃ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) k) (φ : MvPolynomial (Fin n) k →ₐ[k] B)
      (N : Matrix (Fin n) (Fin m) B), Function.Surjective φ ∧
        RingHom.ker φ = Ideal.span (Set.range f) ∧
          (Matrix.of fun j l => φ (pderiv l (f j))) * N = 1 := by
  classical
  obtain ⟨ι, σ, _, _, ⟨P₀⟩⟩ := Algebra.IsStandardSmooth.out (R := k) (S := B)
  let P := P₀.reindex (Finite.equivFin ι).symm (Finite.equivFin σ).symm
  let A : Matrix (Fin (Nat.card σ)) (Fin (Nat.card σ)) B :=
    Matrix.of fun i j => aeval P.val (pderiv (P.map i) (P.relation j))
  have hA : IsUnit A.det := by
    have h : A = (aeval P.val : MvPolynomial (Fin (Nat.card ι)) k →ₐ[k] B).mapMatrix
        P.jacobiMatrix :=
      Matrix.ext fun i j => congrArg (aeval P.val) (P.jacobiMatrix_apply i j).symm
    have hP := P.jacobian_isUnit
    rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_eq] at hP
    rwa [h, ← AlgHom.map_det]
  refine ⟨_, _, P.relation, aeval P.val,
    Matrix.of fun l i => ∑ i', if P.map i' = l then A⁻¹ i i' else 0,
    fun b => ⟨P.σ b, P.aeval_val_σ b⟩, ?_, ?_⟩
  · rw [P.span_range_relation_eq_ker]
    exact (P.ker_eq_ker_aeval_val).symm
  · refine Matrix.ext fun j i => ?_
    have hinv := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hinv
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [if_congr eq_comm rfl rfl, ← hinv]
    exact Finset.sum_congr rfl fun i' _ => mul_comm _ _

/-- A smooth algebra is covered by basic open sets on which it has generators and equations whose
Jacobian has a right inverse. -/
theorem exists_span_eq_top_split_jacobian [Algebra.Smooth k B] :
    ∃ s : Set B, Ideal.span s = ⊤ ∧ ∀ x ∈ s,
      ∃ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) k)
        (φ : MvPolynomial (Fin n) k →ₐ[k] Localization.Away x)
        (N : Matrix (Fin n) (Fin m) (Localization.Away x)), Function.Surjective φ ∧
          RingHom.ker φ = Ideal.span (Set.range f) ∧
            (Matrix.of fun j l => φ (pderiv l (f j))) * N = 1 := by
  obtain ⟨s, hs, h⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k B
  exact ⟨s, hs, fun x hx => have := h x hx; exists_split_jacobian k (Localization.Away x)⟩

section ZeroLocus

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : Type u} [CommRing B] [Algebra k B]

/-- Equations with a right inverse of their Jacobian over a quotient present it as `H₀` of their
semifree algebra, over which the Jacobian is split injective. -/
theorem exists_leftInverse_of_mul_eq_one {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    {φ : MvPolynomial (Fin n) k →ₐ[k] B} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) {N : Matrix (Fin n) (Fin m) B}
    (hN : (Matrix.of fun j l => φ (pderiv l (f j))) * N = 1) :
    Nonempty ((algebra f).zeroHomology ≃ₐ[k] B) ∧
      ∃ s : (Fin n → (algebra f).zeroHomology) →ₗ[(algebra f).zeroHomology]
          (Fin m → (algebra f).zeroHomology),
        s ∘ₗ (Matrix.of fun j l =>
          Presentation.classMap (coordinate f) (pderiv l (f j))).vecMulLinear = LinearMap.id := by
  let e : (algebra f).zeroHomology ≃ₐ[k] B :=
    ((Ideal.quotientKerAlgEquivOfSurjective (classMap_surjective f)).symm.trans
      (Ideal.quotientEquivAlgOfEq k ((ker_classMap f).trans hker.symm))).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ)
  have he : ∀ p, e (Presentation.classMap (coordinate f) p) = φ p := fun p => by
    have h : (Ideal.quotientKerAlgEquivOfSurjective (classMap_surjective f)).symm
        (Presentation.classMap (coordinate f) p) = Ideal.Quotient.mk _ p :=
      (AlgEquiv.symm_apply_eq _).2 rfl
    simp [e, h]
  have he' : ∀ p, e.symm (φ p) = Presentation.classMap (coordinate f) p := fun p =>
    (AlgEquiv.symm_apply_eq _).2 (he p).symm
  have hN' : (Matrix.of fun j l => Presentation.classMap (coordinate f) (pderiv l (f j))) *
      N.map e.symm = 1 := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) B => M.map e.symm) hN
    simp only [Matrix.map_mul] at h
    rw [Matrix.map_one _ (map_zero e.symm) (map_one e.symm)] at h
    rw [← h]
    congr 1
    ext j l
    exact (he' _).symm
  refine ⟨⟨e⟩, (N.map e.symm).vecMulLinear, LinearMap.ext fun c => ?_⟩
  rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
    Matrix.vecMul_vecMul, hN', Matrix.vecMul_one, LinearMap.id_apply]

/-- Near every prime a smooth algebra is `H₀` of the semifree algebra of equations with split
injective Jacobian. -/
theorem exists_algebra_away [Algebra.Smooth k B] (p : Ideal B) [p.IsPrime] :
    ∃ g ∉ p, ∃ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) k),
      Nonempty ((algebra f).zeroHomology ≃ₐ[k] Localization.Away g) ∧
        ∃ s : (Fin n → (algebra f).zeroHomology) →ₗ[(algebra f).zeroHomology]
            (Fin m → (algebra f).zeroHomology),
          s ∘ₗ (Matrix.of fun j l =>
            Presentation.classMap (coordinate f) (pderiv l (f j))).vecMulLinear = LinearMap.id := by
  obtain ⟨S, hS, h⟩ := exists_span_eq_top_split_jacobian k B
  obtain ⟨g, hgS, hg⟩ : ∃ g ∈ S, g ∉ p := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact (inferInstance : p.IsPrime).ne_top (top_le_iff.1 (hS ▸ Ideal.span_le.2 hc))
  obtain ⟨n, m, f, φ, N, hφ, hker, hN⟩ := h g hgS
  exact ⟨g, hg, n, m, f, exists_leftInverse_of_mul_eq_one f hφ hker hN⟩

end ZeroLocus

end DerivedGeometry.Koszul
