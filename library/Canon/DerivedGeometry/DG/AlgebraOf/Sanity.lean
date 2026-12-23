import Canon.DerivedGeometry.DG.Algebra.Sanity
import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# Checks of the algebra of an object of the infinity-category of dg algebras

Objects and semifree algebras correspond one to one, an edge of algebras runs between its source
and its target, the ground object has the ground algebra, and the dual numbers with an odd `ε` and
`dε = 1` keep their grading and their differential.
-/

namespace DerivedGeometry.AlgebraOfSanity

universe u

open CategoryTheory Opposite Simplicial

open DGExamples (oddDual oddEps oddEps_mem d_oddEps)
open DGAlgebraSanity (isSemifree_oddDual)

section

variable {k : Type u} [CommRing k]

/-- The algebra of the object of an algebra is that algebra. -/
theorem algebraOf_algebraVertex (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    algebraOf (algebraVertex R) = R :=
  rfl

/-- An object is the object of its algebra. -/
theorem algebraVertex_algebraOf (v : (DGAlgebra k) _⦋0⦌) : algebraVertex (algebraOf v) = v :=
  (CoherentNerve.eq_vertexOf_obj v).symm

/-- Objects and semifree algebras correspond one to one. -/
theorem algebraOf_bijective : Function.Bijective (algebraOf (k := k)) :=
  Function.bijective_iff_has_inverse.2
    ⟨algebraVertex, algebraVertex_algebraOf, algebraOf_algebraVertex⟩

/-- The algebras of the ends of the edge of a map are its source and its target. -/
theorem algebraOf_algebraEdge {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) :
    algebraOf ((DGAlgebra k).δ 1 (algebraEdge φ).edge) = R ∧
      algebraOf ((DGAlgebra k).δ 0 (algebraEdge φ).edge) = S :=
  ⟨congrArg algebraOf (algebraEdge φ).src_eq, congrArg algebraOf (algebraEdge φ).tgt_eq⟩

/-- The ground object has the ground algebra. -/
theorem algebraOf_groundVertex : (algebraOf (groundVertex k)).1 = groundAlgebra k :=
  rfl

end

/-- A real example: the algebra of the object of these dual numbers has an element of degree one
with boundary `1`. -/
theorem exists_boundary_one_oddDual :
    ∃ e ∈ (algebraOf (algebraVertex ⟨oddDual, isSemifree_oddDual⟩)).1.obj.deg 1,
      (algebraOf (algebraVertex ⟨oddDual, isSemifree_oddDual⟩)).1.obj.d e = 1 :=
  ⟨oddEps, oddEps_mem, d_oddEps⟩

/-- The ground object is not the object of these dual numbers: nothing bounds `1` in its
algebra. -/
theorem algebraVertex_oddDual_ne_ground :
    algebraVertex ⟨oddDual, isSemifree_oddDual⟩ ≠ groundVertex ℚ := fun h => by
  obtain ⟨e, -, he⟩ := exists_boundary_one_oddDual
  revert e
  rw [h]
  intro e he
  exact zero_ne_one (α := ℚ) he

end DerivedGeometry.AlgebraOfSanity
