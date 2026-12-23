import Canon.DefectTQFT.RelativeStateSum
import Canon.DefectTQFT.TrivialRT.SphericalDatum
import Canon.Lemmas.FurtherTheory.DefectTQFT.AssociatorBlocks

/-!
# The weights of the points of the datum are those of the tetrahedra

At the colours that a colouring puts on the four faces of an ordered tetrahedron the weight of a
point label is the matrix coefficient of the tetrahedron in the model of the category.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main results

* `DefectTQFT.sphericalPointWeight_eq_tetrahedronWeight`.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex StateSum
open FurtherTheory.AssociatorBlocks

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} (S : Fin n → C)
  (hS : ∀ i, IsSimpleObject k (S i)) {V : Type} [LinearOrder V]
  {K : PreAbstractSimplicialComplex V}

open Classical in
/-- **The weight of a point is that of its tetrahedron**, the sign `1` being that of a
tetrahedron that is negative in the model. -/
theorem sphericalPointWeight_eq_tetrahedronWeight
    (c : Colouring k (fun i => (⟨S i, hS i⟩ : {Y : C // IsSimpleObject k Y})) K
      fun _ => (Finset.univ : Finset (Fin n)))
    (P : Set (Fin 4 → V)) (σ : K.OrdTetrahedron) {ε : ℤˣ} (hε : σ.toFun ∈ P ↔ ε = -1)
    (s : Fin 4 → TriangleColour k S)
    (h0 : s 0 = ⟨((c.1 σ.face0.edge0).1, (c.1 σ.face0.edge1).1, (c.1 σ.face0.edge2).1),
      c.2 σ.face0⟩)
    (h1 : s 1 = ⟨((c.1 σ.face1.edge0).1, (c.1 σ.face1.edge1).1, (c.1 σ.face1.edge2).1),
      c.2 σ.face1⟩)
    (h2 : s 2 = ⟨((c.1 σ.face2.edge0).1, (c.1 σ.face2.edge1).1, (c.1 σ.face2.edge2).1),
      c.2 σ.face2⟩)
    (h3 : s 3 = ⟨((c.1 σ.face3.edge0).1, (c.1 σ.face3.edge1).1, (c.1 σ.face3.edge2).1),
      c.2 σ.face3⟩) :
    sphericalPointWeight S hS ε s = (StateSum.categoryModel k C).tetrahedronWeight
      (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
      (fun e => ⟨S (c.1 e).1, hS _⟩) c.2 σ := by
  rw [sphericalPointWeight, h0, h1, h2, h3]
  refine (sum_ite_faces
    (T := fun x => Fin (Module.finrank k ((StateSum.categoryModel k C).H
      ⟨S x.1, hS _⟩ ⟨S x.2.1, hS _⟩ ⟨S x.2.2, hS _⟩))) _ (c.1 σ.face3.edge2).1 (c.1 σ.face3.edge1).1
    (c.1 σ.face3.edge0).1 (c.1 σ.face0.edge0).1 (c.1 σ.face0.edge1).1 (c.1 σ.face1.edge1).1
    (c.2 σ.face1) (c.2 σ.face3) (c.2 σ.face0) (c.2 σ.face2)).trans ?_
  rw [StateSum.Model.tetrahedronWeight]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact (if_pos rfl).trans (((repr_inverseOrZero_eq _ _ _ _ _).trans
      (negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm.trans
        (if_neg fun h => absurd (hε.1 h) (by decide)).symm)
  · exact (if_neg (by decide)).trans (((repr_inverseOrZero_eq _ _ _ _ _).trans
      (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm.trans (if_pos (hε.2 rfl)).symm)

end DefectTQFT
