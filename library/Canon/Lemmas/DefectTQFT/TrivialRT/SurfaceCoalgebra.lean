import Canon.DefectTQFT.TrivialRT.Labels
import Canon.Lemmas.Frobenius.Basic

/-!
# Surface algebras as algebras and coalgebras

A surface algebra is given by its counit and its copairing.  It has exactly one comultiplication
with this counit that makes it a Δ-separable symmetric Frobenius algebra, and every Δ-separable
symmetric Frobenius algebra of vector spaces arises in this way.

## Main results

* `DefectTQFT.SurfaceAlgebra.existsUnique_comultiplication`: the comultiplication of a surface
  algebra.
* `DefectTQFT.SurfaceAlgebra.exists_of_coalgebra`: every such Frobenius algebra is a surface
  algebra.
-/

universe u

open scoped TensorProduct

namespace DefectTQFT.SurfaceAlgebra

variable {k : Type u} [Field k]

/-- A surface algebra has exactly one comultiplication with its counit that makes it a Δ-separable
symmetric Frobenius algebra. -/
theorem existsUnique_comultiplication (A : SurfaceAlgebra k) :
    ∃! c : Coalgebra k A.carrier, FrobeniusAlgebra.IsSymmetric k A.carrier ∧
      LinearMap.mul' k A.carrier ∘ₗ c.comul = LinearMap.id ∧ c.counit = A.frobenius.counit := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := k) A.frobenius.copairing
  have hc := A.frobenius.isBimoduleCentral
  have h₁ (a : A.carrier) : ∑ i ∈ S, A.frobenius.counit (a * i.1) • i.2 = a := by
    have h := congrArg (fun t => TensorProduct.lid k _ (A.frobenius.counit.rTensor _ t)) (hc a)
    have h' := congrArg (· * a) A.frobenius.lid_rTensor_copairing
    rw [hS] at h h'
    simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_mul, mul_one, smul_mul_assoc] at h h'
    exact h.trans h'
  have h₂ (a : A.carrier) : ∑ i ∈ S, A.frobenius.counit (i.2 * a) • i.1 = a := by
    have h := congrArg (fun t => TensorProduct.rid k _ (A.frobenius.counit.lTensor _ t)) (hc a)
    have h' := congrArg (a * ·) A.frobenius.rid_lTensor_copairing
    rw [hS] at h h'
    simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_mul, mul_one, mul_smul_comm] at h h'
    exact h.symm.trans h'
  let c := Frobenius.coalgebraOfCopairing A.frobenius.counit S Prod.fst Prod.snd h₁ h₂
  have hF := FrobeniusAlgebra.of_copairing A.frobenius.counit S Prod.fst Prod.snd h₁ h₂
  refine ⟨c, ⟨{ toFrobeniusAlgebra := hF, counit_mul_comm := A.frobenius.counit_mul_comm },
    LinearMap.ext fun a => ?_, rfl⟩, fun c' h => ?_⟩
  · have h := congrArg (a * ·) A.mul_copairing
    rw [hS] at h
    refine (congrArg (LinearMap.mul' k A.carrier)
      (Frobenius.copairingComul_apply S Prod.fst Prod.snd a)).trans ?_
    simpa [Finset.mul_sum, mul_assoc] using h
  · exact FrobeniusAlgebra.coalgebra_eq_of_counit_eq c' c h.1.toFrobeniusAlgebra hF h.2.2

/-- Every Δ-separable symmetric Frobenius algebra of vector spaces is a surface algebra. -/
theorem exists_of_coalgebra (R : Type u) [Ring R] [Algebra k R] [Coalgebra k R]
    [FrobeniusAlgebra.IsSymmetric k R]
    (h : LinearMap.mul' k R ∘ₗ Coalgebra.comul = LinearMap.id) :
    ∃ (A : SurfaceAlgebra k) (e : R ≃ₐ[k] A.carrier),
      A.frobenius.copairing = TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul 1) ∧
        ∀ x, A.frobenius.counit (e x) = Coalgebra.counit x := by
  have := FrobeniusAlgebra.moduleFinite k R
  refine ⟨⟨R, ⟨⟨Coalgebra.counit, Coalgebra.comul 1, fun w => ?_, ?_, ?_⟩,
    FrobeniusAlgebra.IsSymmetric.counit_mul_comm⟩, LinearMap.congr_fun h 1⟩, AlgEquiv.refl,
    (LinearMap.congr_fun TensorProduct.map_id _).symm, fun _ => rfl⟩
  · rw [← FrobeniusAlgebra.comul_mul_eq_tmul_one_mul, ← FrobeniusAlgebra.comul_mul_eq_mul_one_tmul,
      one_mul, mul_one]
  · simp
  · simp

end DefectTQFT.SurfaceAlgebra
