import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.DefectTQFT.TuraevViroOrbifold
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.DualModels

/-!
# The spheres around the labels of the orbifold datum of a spherical category

The defect data put around the labels of the datum of a spherical category the spheres transverse
to the strata of duals, so these labels are compatible.

## Main results

* `DefectTQFT.IsSphericalOrbifoldDatum.hasLowerSpheres`: the spheres.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset

universe u v₁ u₁

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {A : OrbifoldLabels (trivialRTData k)}

namespace IsSphericalOrbifoldDatum

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The labels above dimension zero do not change the tetrahedral sphere. -/
theorem mapLabel_higherLabel_tetrahedronSphere (r : ULift.{u + 1} kˣ) (σ : SurfaceLabel k)
    (l : LineMultimodule k) :
    (tetrahedronSphere (L := trivialRTLabels k PEmpty.{u + 2}) r σ l).mapLabel higherLabel =
      tetrahedronSphere (L := trivialRTLabel k) r σ l := by
  have hl : ∀ u, ((tetrahedronSphere (L := trivialRTLabels k PEmpty.{u + 2}) r σ l).mapLabel
      higherLabel).label u = (tetrahedronSphere (L := trivialRTLabel k) r σ l).label u := by
    intro u
    simp only [StratifiedComplex.mapLabel, tetrahedronSphere, tetrahedronLabel]
    split_ifs <;> rfl
  refine StratifiedComplex.ext_of_isTop hl fun u hu => ?_
  obtain ⟨x, hx, hc⟩ := id hu
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact (if_pos ⟨y, hy, hc⟩).trans (if_pos ⟨_, (hl u).symm.trans hx, hc⟩).symm

/-- **The datum has the transverse spheres.**  The data put around the labels of the datum of a
spherical category the spheres transverse to the strata of duals. -/
theorem hasLowerSpheres (hA : IsSphericalOrbifoldDatum S hS A) : A.HasLowerSpheres := by
  obtain ⟨-, -, -, ψ, φ, -, -, h2, h1, h0, hpos, hneg⟩ := hA
  have hreg : (fun i : ℕ => (ULift.up (if h : i < (sphericalLine S ψ φ).size then
      ((sphericalLine S ψ φ).sheet ⟨i, h⟩).after else (sphericalLine S ψ φ).bulk) :
      ULift.{u + 1} kˣ)) = fun _ => ULift.up φ := funext fun i => by
    split_ifs <;> simp [sphericalLine, sphericalSurface, Sheet.after]
  refine A.hasLowerSpheres_of_spheres ?_ ?_ ?_ ?_
  · change trivialRTLabelAdjacency k 2 (A.label 1) 1 = _
    rw [h1, h2]
    simp only [trivialRTLabelAdjacency, trivialRTAdjacency, if_pos]
    rfl
  · change trivialRTLabelAdjacency k 1 (A.label 0) 1 = _
    rw [h0, h1, h2]
    simp only [trivialRTLabelAdjacency, trivialRTAdjacency, if_pos]
    refine Eq.trans ?_ (TetrahedronModel.class_turnedCircle (L := trivialRTLabel k) _ _
      (sphericalLine S ψ φ))
    unfold LineMultimodule.lineSphere
    erw [hreg]
    rfl
  · change trivialRTLabelAdjacency k 0 A.pos 1 = _
    rw [h0, h1, h2]
    simp only [trivialRTLabelAdjacency, trivialRTAdjacency, if_pos]
    refine congrArg StratifiedComplex.Class.mk ?_
    rw [hpos.1]
    exact mapLabel_higherLabel_tetrahedronSphere _ _ _
  · change trivialRTLabelAdjacency k 0 A.neg (-1) = _
    rw [h0, h1, h2]
    simp only [trivialRTLabelAdjacency, trivialRTAdjacency,
      if_neg (show ¬((-1 : ℤˣ) = 1) by decide)]
    refine congrArg (fun T => StratifiedComplex.Class.mk (StratifiedComplex.reverse T)) ?_
    rw [hneg.1]
    exact mapLabel_higherLabel_tetrahedronSphere _ _ _

end IsSphericalOrbifoldDatum

end DefectTQFT

end
