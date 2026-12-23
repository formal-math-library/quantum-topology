/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.Assembly
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.DA.StateSumMove
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.Labels
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.SphericalModels
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.Comparison
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.SphericalDefects
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.SphericalPoints
import Canon.Lemmas.FurtherTheory.TrivialRT.Proofs.PointLabelNe
import Canon.Lemmas.FurtherTheory.TrivialRT.Proofs.PointStateNe
import Canon.Lemmas.FurtherTheory.TrivialRT.ZeroPoints

/-!
# The orbifold datum of a spherical fusion category in the trivial theory

The theory of state sums, whose points are labelled by multimodule maps, has the orbifold datum of a
spherical fusion category.  The trivial theory, whose points are labelled by states, agrees with it
on bordisms without points, so it has this datum too.

## Main results

* `DefectTQFT.exists_isTrivialRTTheory_and_sphericalDatum`.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.StratifiedComplex FurtherTheory

universe u v₁ u₁

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- The sphere around a positive point whose label consists of multimodule maps. -/
theorem exists_pointSphere_pointLabel (p : PointLabel k) :
    ∃ T : PointSphere (eulerRTData k), Class.mk ((TrivialRT.toPointed k).obj T.1).complex =
      (_root_.trivialRTData k).adjacency 0 p 1 :=
  ⟨⟨⟨p.sphere, p.isDefectSphere.1⟩, p.isDefectSphere⟩, rfl⟩

variable [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] [IsSphericalFusion k C] {N : ℕ} (S : Fin N → C)
  (hS : ∀ i, IsSimpleObject k (S i))

/-- The trivial theory has the orbifold datum of every spherical fusion category, and its orbifold
theories are those of the datum in the theory of state sums. -/
theorem exists_isTrivialRTTheory_and_sphericalDatum (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    {Z' : DefectObj (_root_.trivialRTData k) ⥤ ModuleCat.{u} k} [Z'.Braided]
    (hZ' : Prebordism.IsTrivialRTTheory Z') :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k) (_ : Z.Braided), IsTrivialRTTheory Z ∧
      (∃ A : OrbifoldDatum Z, IsSphericalOrbifoldDatum S hS A.toOrbifoldLabels) ∧
      ∀ A : OrbifoldDatum Z, IsSphericalOrbifoldDatum S hS A.toOrbifoldLabels →
        ∃ A' : OrbifoldDatum Z', _root_.IsSphericalOrbifoldDatum S hS A'.toOrbifoldLabels ∧
          ∀ T : BordismB.TQFT 2 (ModuleCat.{u} k),
            IsOrbifoldTheory A T → IsOrbifoldTheory A' T := by
  obtain ⟨ι, hι, hpoint⟩ := exists_coordinates_sphericalPoint S hS hZ'
  obtain ⟨Z, _, e, _, hZ, he⟩ := exists_isTrivialRTTheory hι
  have hpt {ψ φ ε} {p : PointLabel k} (hp : IsSphericalPointLabel S hS ψ φ ε p) :
      ∃ x : SignedPointDefect k, SameStates e x p ∧ IsSphericalPointDefect S hS ψ φ ε (x.1 ε) ∧
        ∀ T hT μ, (x.1 (-ε)).state T hT μ = 0 := by
    obtain ⟨T, hT⟩ := exists_pointSphere_pointLabel p
    obtain ⟨x, hx⟩ := exists_hasStates hι T hT
    exact ⟨x, he hx, hpoint _ _ _ _ _ hp hx⟩
  have key {ψ : Fin N → kˣ} {φ : kˣ}
      (hψ : ∀ i, PivotalCategoryB.dim (S i) = ((ψ i : k) ^ 2) • 𝟙 (𝟙_ C))
      (hφ : (φ : k) ^ 2 * IsAdditiveSpherical.categoryDim k C = 1) :
      ∃ (L : OrbifoldLabels (_root_.trivialRTData k)) (p : ℤˣ → SignedPointDefect k),
        _root_.IsSphericalOrbifoldDatum S hS L ∧ L.pos ≠ L.neg ∧
        (∀ ε, IsSphericalPointDefect S hS ψ φ ε ((p ε).1 ε) ∧
          ∀ T hT μ, ((p ε).1 (-ε)).state T hT μ = 0) ∧
        SameLabels e (.mk (fun
          | 0 => sphericalLine S ψ φ
          | 1 => sphericalSurface ψ φ
          | 2 => ULift.up φ) (p 1) (p (-1))) L := by
    choose q hq using DatumSphere.exists_pointLabel ψ φ hS
    choose x hqx hx using fun ε => hpt (hq ε)
    let _ := PivotalCategoryB.rigidCategory C
    refine ⟨.mk (fun | 0 => sphericalLine S ψ φ | 1 => sphericalSurface ψ φ | 2 => ULift.up φ) (q 1)
      (q (-1)), x,
      ⟨inferInstance, hS_ne, hS_all, ψ, φ, hψ, hφ, rfl, rfl, rfl, hq 1, hq (-1)⟩,
      (hq 1).ne (isNonDegenerate_of_isFusion k inferInstance) hS_ne
        (hS_all _ IsAdditiveSpherical.algebraMap_bijective) (hq (-1)), hx, fun j => ?_, hqx 1,
      hqx (-1)⟩
    fin_cases j <;> exact ⟨_, rfl, rfl⟩
  refine ⟨Z, inferInstance, hZ, ?_, fun A ⟨ψ, φ, p, ⟨_, _, _, hψ, hφ⟩, hA, hp⟩ => ?_⟩
  · obtain ⟨-, -, -, -, ψ, φ, hψ, hφ, -⟩ := exists_sphericalLabels S hS hS_ne hS_all hdim
    obtain ⟨L, p, hL, hne, hp, H⟩ := key hψ hφ
    obtain ⟨A', hA'⟩ := exists_orbifoldDatum_of_stateSum hZ' L
      (OrbifoldLabels.isModelledAt_sphereComplex (IsSphericalOrbifoldDatum.hasLowerSpheres hL))
      (stateSum_move hS_ne hS_all hL)
    have : NatTrans.IsMonoidal e.symm.hom := inferInstanceAs (NatTrans.IsMonoidal e.inv)
    obtain ⟨A, hA, -⟩ := H.symm.isOrbifoldTheory TrivialRT.toPointed_injective hne hA'
    exact ⟨A, ψ, φ, p, ⟨inferInstance, hS_ne,
      fun X => ⟨hS_all X, fun ⟨i, ⟨f⟩⟩ => (hS i).of_iso f.symm⟩, hψ, hφ⟩, hA, hp⟩
  · obtain ⟨L, p', hL, -, hp', H⟩ := key hψ hφ
    obtain rfl : p = p' := funext fun ε => signedPointDefect_eq (hp ε) (hp' ε)
    have hne : p 1 ≠ p (-1) := fun h => by
      let _ := PivotalCategoryB.rigidCategory C
      have h0 := (hp (-1)).2
      rw [neg_neg, ← h] at h0
      obtain ⟨T, hT, μ, a, ha⟩ := (hp 1).1.exists_state_ne_zero
        (isNonDegenerate_of_isFusion k inferInstance) hS_ne
          (hS_all _ IsAdditiveSpherical.algebraMap_bijective)
      exact ha (congrFun (h0 T hT μ) a)
    obtain ⟨A', rfl, hA'⟩ := H.isOrbifoldTheory DefectMap.AddsPoints.injective hne hA
    exact ⟨A', hL, hA'⟩

end DefectTQFT
