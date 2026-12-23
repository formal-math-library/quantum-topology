/-
The link invariant of a simple Lie algebra does not depend on the basis of the representation.
-/
import Canon.Lemmas.QuantumInvariant.KillingLinkValue
import Canon.Lemmas.QuantumInvariant.TensorPowerConj

/-!
# Conjugate representations have the same link invariant

The values of `IsKillingWordValue` are traces of matrices for one basis of the representation.
Conjugating the representation, that is, changing this basis, does not change them.
-/

open scoped Kronecker Manifold
open PowerSeries QuantumGroup QuantumInvariant IsKillingWordValue

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Checks

section Matrices

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Conjugation by an invertible matrix is an algebra homomorphism. -/
theorem exists_algHom_eq_conj {T T' : Matrix κ κ ℂ} (h : T * T' = 1) :
    ∃ φ : Matrix κ κ ℂ →ₐ[ℂ] Matrix κ κ ℂ, ∀ A, φ A = T * A * T' :=
  ⟨(MulSemiringAction.toAlgEquiv ℂ (Matrix κ κ ℂ)
    (ConjAct.toConjAct (Units.mk T T' h (mul_eq_one_comm.1 h)))).toAlgHom, fun _ => rfl⟩

/-- A constant change of basis commutes with reading a series of matrices as a matrix of
series. -/
theorem laurentMatrix_map_of_conj {φ : Matrix κ κ ℂ →ₐ[ℂ] Matrix κ κ ℂ} {T T' : Matrix κ κ ℂ}
    (hφ : ∀ A, φ A = T * A * T') (P : Hadic.FormalSeries (Matrix κ κ ℂ)) :
    laurentMatrix (Hadic.FormalSeries.map φ P) =
      T.map ((HahnSeries.ofPowerSeries ℤ ℂ).comp C) * laurentMatrix P *
        T'.map ((HahnSeries.ofPowerSeries ℤ ℂ).comp C) := by
  have h : seriesMatrix (Hadic.FormalSeries.map φ P) = T.map C * seriesMatrix P * T'.map C := by
    ext a b d
    rw [coeff_seriesMatrix, Hadic.FormalSeries.toPowerSeries_map, coeff_map]
    refine (congrFun₂ (hφ _) a b).trans ?_
    simp [Matrix.mul_apply, coeff_seriesMatrix]
  rw [laurentMatrix_eq, laurentMatrix_eq, h, map_mul, map_mul]
  rfl

end Matrices

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ ρ' : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The actions of `U(g)` for two conjugate representations are conjugate. -/
theorem envelopingMatrix_eq_comp_of_conj {e : V ≃ₗ[ℂ] V}
    (he : ∀ x v, ρ' x (e v) = e (ρ x v))
    {φ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ →ₐ[ℂ]
      Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ}
    (hφ : ∀ A, φ A = LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) e * A *
      LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) e.symm) :
    envelopingMatrix ρ' = φ.comp (envelopingMatrix ρ) := by
  refine UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x => ?_)
  have h (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) : envelopingMatrix σ (UniversalEnvelopingAlgebra.ι ℂ x) =
      LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) (σ x) :=
    congrArg (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V))
      (UniversalEnvelopingAlgebra.lift_ι_apply ℂ σ x)
  refine (h ρ').trans (Eq.trans ?_ (congrArg φ (h ρ)).symm)
  rw [hφ, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  refine congrArg _ (LinearMap.ext fun v => ?_)
  simp [← he]

/-- The actions of pairs for two conjugate representations are conjugate. -/
theorem pairMatrix_eq_map_of_conj
    {φ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ →ₐ[ℂ]
      Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ}
    (h : envelopingMatrix ρ' = φ.comp (envelopingMatrix ρ))
    {φ₂ : Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ →ₐ[ℂ]
      Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ}
    (h₂ : ∀ A B, φ₂ (A ⊗ₖ B) = φ A ⊗ₖ φ B)
    (z : Hadic.completedTensor ℂ (Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))) :
    pairMatrix ρ' z = Hadic.FormalSeries.map φ₂ (pairMatrix ρ z) := by
  have h3 : squareMatrix ρ' = φ₂.comp (squareMatrix ρ) := by
    refine PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x => ?_
    refine (PiTensorProduct.liftCommute_single _ (legMatrix_commute ρ') i x).trans
      (Eq.trans ?_ (congrArg φ₂
        (PiTensorProduct.liftCommute_single _ (legMatrix_commute ρ) i x)).symm)
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · rw [(legMatrix_apply ρ' x x).1, (legMatrix_apply ρ x x).1, h₂, map_one, h]
      rfl
    · rw [(legMatrix_apply ρ' x x).2, (legMatrix_apply ρ x x).2, h₂, map_one, h]
      rfl
  rw [pairMatrix_eq_map_tensorSquare, pairMatrix_eq_map_tensorSquare,
    Hadic.FormalSeries.map_map, h3]

/-- **Conjugate representations have the same values**, so these do not depend on the basis of
the representation in which the matrices are written. -/
theorem isKillingWordValue_iff_of_conj [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    {e : V ≃ₗ[ℂ] V} (he : ∀ x v, ρ' x (e v) = e (ρ x v)) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (x : ℂ⟦X⟧) : IsKillingWordValue ρ' L x ↔ IsKillingWordValue ρ L x := by
  set T := LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) e.toLinearMap with hT
  set T' := LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) e.symm.toLinearMap
    with hT'
  have h1 : T * T' = 1 := by
    rw [hT, hT', ← LinearMap.toMatrix_comp]
    simp
  have h2 : (T ⊗ₖ T) * (T' ⊗ₖ T') = 1 := by
    rw [← Matrix.mul_kronecker_mul, h1, Matrix.one_kronecker_one]
  obtain ⟨φ, hφ⟩ := exists_algHom_eq_conj h1
  obtain ⟨φ₂, hφ₂⟩ := exists_algHom_eq_conj h2
  have h3 := envelopingMatrix_eq_comp_of_conj he hφ
  have h4 := pairMatrix_eq_map_of_conj h3 (φ₂ := φ₂) fun A B => by
    rw [hφ₂, hφ, hφ, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  set f : ℂ →+* LaurentSeries ℂ := (HahnSeries.ofPowerSeries ℤ ℂ).comp C with hf
  have h5 : T'.map f * T.map f = 1 := by
    rw [← Matrix.map_mul, mul_eq_one_comm.1 h1]
    exact Matrix.map_one f (map_zero f) (map_one f)
  have h6 (A B : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) :
      (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
    ext
    simp
  refine exists_congr fun r => exists_congr fun 𝔥 => exists_congr fun b => exists_congr fun D =>
    exists_congr fun hb => exists_congr fun hD => exists_congr fun hD' => exists_congr fun w₀ =>
    exists_congr fun hw₀ => exists_congr fun i => exists_congr fun ψ => and_congr_right fun _ =>
    exists_congr fun n => exists_congr fun w => exists_congr fun c => and_congr_right fun _ => ?_
  refine iff_of_eq (congrArg (_ = ·) (trace_powOp_mul_wordOp_conj h5 ?_ ?_ ?_ w).symm)
  · rw [actionMatrix, actionMatrix, h3, ← Hadic.FormalSeries.map_map,
      laurentMatrix_map_of_conj hφ, Matrix.mul_assoc, h5, Matrix.mul_one]
  · have h7 : (T.map f ⊗ₖ T.map f).submatrix Prod.swap Prod.swap = T.map f ⊗ₖ T.map f := by
      ext
      simp [mul_comm]
    have h8 : (T'.map f ⊗ₖ T'.map f) * (T.map f ⊗ₖ T.map f) = 1 := by
      rw [← Matrix.mul_kronecker_mul, h5, Matrix.one_kronecker_one]
    rw [braidingMatrix, braidingMatrix, h4, laurentMatrix_map_of_conj hφ₂, h6, h6,
      Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ _ _ Prod.swap_bijective, h7, Matrix.submatrix_id_id,
      Matrix.mul_assoc, h8, Matrix.mul_one]
  · obtain ⟨M, hM, hMe, -⟩ := exists_braidingMatrix_eq ρ ψ hD w₀
    have h9 := ((Matrix.isUnit_iff_isUnit_det M).1 hM).map (HahnSeries.ofPowerSeries ℤ ℂ)
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hMe] at h9
    exact h9

end Checks
