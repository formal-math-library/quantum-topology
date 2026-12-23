import Canon.DefectTQFT.TrivialRT.SphericalPoint
import Canon.Lemmas.DefectTQFT.TrivialRT.DatumSphere

/-!
# Tests of the spheres of the point labels of a spherical category

* At the points dual to the faces opposite to the vertices `0` and `2` the lines leave a positive
  point, at the other two they arrive.
* At every point the sheets carry the signs of the line label and follow each other in its cyclic
  order, so `edgeSlot` is a marking.
* Every arc of the sphere ends at a point.
-/

noncomputable section

namespace DefectTQFT.SphericalPointSanity
open CategoryTheory MonoidalCategory Finset DatumSphere
universe u v₁ u₁

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C) (ψ : Fin N → kˣ) (φ : kˣ)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- **The signs.**  The lines at the points opposite to `0` and `2` leave a positive point, the
others arrive. -/
theorem isEmitting_iff (p : LineCell (datumSphere S ψ φ)) :
    IsEmitting 1 p ↔ p.cell = {oppositeFace 0} ∨ p.cell = {oppositeFace 2} := by
  obtain ⟨-, f, hf, hp⟩ := lineCell_eq S ψ φ p
  have hval : (datumSphere S ψ φ).orient p.cell = topValue p.cell :=
    orient_datumSphere S ψ φ p.label_eq (by simpa using p.card_eq)
  have key : ∀ f ∈ faces₃, topValue {f} = 1 ↔ ({f} : Finset ℕ) = {oppositeFace 0} ∨
      ({f} : Finset ℕ) = {oppositeFace 2} := by
    unfold faces₃; decide +kernel
  rw [IsEmitting, one_mul, hval, hp]
  exact key f hf

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- **The sheets.**  At every point of the sphere of the datum the sheets can be numbered as in
the line label: `edgeSlot` is a marking. -/
theorem exists_marking (p : LineCell (datumSphere S ψ φ)) :
    ∃ m : Marking p, ∀ t, ∀ f ∈ p.cell, ∀ e ∈ t.1.cell, e ≠ f →
      ((m.number t : Fin p.label.size) : ℕ) = edgeSlot f e :=
  DatumSphere.exists_marking S ψ φ p

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- **The arcs.**  Every arc of the sphere ends at a point. -/
theorem exists_joined_point (t : SurfaceCell (datumSphere S ψ φ)) :
    ∃ (p : LineCell (datumSphere S ψ φ)) (t' : SurfaceCell (datumSphere S ψ φ)),
      p.cell ⊆ t'.cell ∧ SurfaceJoined (datumSphere S ψ φ) ∅ t t' :=
  DatumSphere.exists_joined_point S ψ φ t

end DefectTQFT.SphericalPointSanity

end
