import Canon.DefectTQFT.TuraevViroOrbifold
import Canon.Lemmas.DefectTQFT.TrivialRT.DatumLabels
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.TensorCat.SphericalFusion

/-!
# Labels of the orbifold datum of a spherical fusion category

Over an algebraically closed field the dimensions of the simple objects and the inverse of the
dimension of the category have square roots, and every choice of them gives labels.

## Main results

* `DefectTQFT.exists_sphericalLabels`: the labels.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u v₁ u₁

namespace DefectTQFT

section Roots

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] [TensorCat.IsSphericalFusion k C] {n : ℕ}
  (S : Fin n → C)

/-- Over an algebraically closed field the square roots exist and give labels of the datum. -/
theorem exists_sphericalLabels (hS : ∀ i, IsSimpleObject k (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    ∃ A : OrbifoldLabels (trivialRTData k), IsSphericalOrbifoldDatum S hS A := by
  let _ := PivotalCategoryB.rigidCategory C
  have hC : TensorCat.IsFusion k C := inferInstance
  have hroot : ∀ i, ∃ z : kˣ, PivotalCategoryB.dim (S i) = ((z : k) ^ 2) • 𝟙 (𝟙_ C) := fun i => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (PivotalCategoryB.scalarDim k (S i)) two_pos
    have h0 := StateSum.scalarDim_ne_zero_of_isSimpleObject k hC.unit_end
      (TensorCat.isNonDegenerate_of_isFusion k hC) (hS i)
    have hz0 : z ≠ 0 := fun e => h0 (by rw [← hz, e, zero_pow two_ne_zero])
    refine ⟨Units.mk0 z hz0, ?_⟩
    rw [Units.val_mk0, hz]
    exact (TensorCat.endScalar_smul_id_eq hC.unit_end _).symm
  choose ψ hψ using hroot
  obtain ⟨f, hf⟩ := IsAlgClosed.exists_pow_nat_eq (IsAdditiveSpherical.categoryDim k C)⁻¹ two_pos
  have hf0 : f ≠ 0 := fun e => inv_ne_zero hdim (by rw [← hf, e, zero_pow two_ne_zero])
  let φ := Units.mk0 f hf0
  obtain ⟨p, hp⟩ := DatumSphere.exists_pointLabel ψ φ hS 1
  obtain ⟨m, hm⟩ := DatumSphere.exists_pointLabel ψ φ hS (-1)
  refine ⟨OrbifoldLabels.mk
    (fun j => match j with
      | 0 => (sphericalLine S ψ φ : trivialRTLabel k 1)
      | 1 => (sphericalSurface ψ φ : trivialRTLabel k 2)
      | 2 => (ULift.up φ : trivialRTLabel k 3)) p m, inferInstance, hS_ne, hS_all, ψ, φ, hψ, ?_,
    rfl, rfl, rfl, hp, hm⟩
  rw [Units.val_mk0, hf, inv_mul_cancel₀ hdim]

end Roots

end DefectTQFT

end
