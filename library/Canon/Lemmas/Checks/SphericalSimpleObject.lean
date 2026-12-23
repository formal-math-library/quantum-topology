import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# Simple objects of a spherical category

In the source an object `a` of a spherical category over a field `F` is simple when `End(a) ≅ F`.
The library asks that the scalars be exactly the endomorphisms.

* `isSimpleObject_iff`: the two conditions agree.
* `isSimpleObject_iff_existsUnique`: in a semisimple spherical category with the set `J` of the
  source, the simple objects are the objects isomorphic to a member of `J`, which is unique.
-/

universe w v u

open CategoryTheory

namespace Checks.SphericalSimpleObject

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An object `X` is simple if and only if the algebra `End(X)` is isomorphic to the ground
field. -/
theorem isSimpleObject_iff (X : C) : IsSimpleObject k X ↔ Nonempty (End X ≃ₐ[k] k) := by
  constructor
  · exact fun h => ⟨(AlgEquiv.ofBijective (Algebra.ofId k (End X)) h).symm⟩
  · rintro ⟨e⟩
    have h : (algebraMap k (End X) : k → End X) = e.symm := funext fun a => by
      rw [← e.symm.commutes a, Algebra.algebraMap_self_apply]
    rw [IsSimpleObject, h]
    exact e.symm.bijective

/-- In a category that is split by the family `S`, an object is simple if and only if it is
isomorphic to a member of `S`, and then to exactly one. -/
theorem isSimpleObject_iff_existsUnique {J : Type*} {S : J → C} (hS : IsSplittingFamily k S)
    (X : C) : IsSimpleObject k X ↔ ∃! j, Nonempty (X ≅ S j) :=
  ⟨fun h => hS.existsUnique_iso h, fun ⟨j, ⟨e⟩, _⟩ => (hS.isSimpleObject j).of_iso e.symm⟩

end Checks.SphericalSimpleObject
