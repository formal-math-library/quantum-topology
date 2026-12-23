import Canon.Bridge.Proofs.CraneYetter.Moves.FacetSum
import Canon.Lemmas.CraneYetter.Proofs.Relative.SumStates

/-!
# The Crane–Yetter sum with fixed boundary states

The state sum of an oriented family of 4-simplices in which the labels of the triangles and the
indices of the tetrahedra of a given complex, usually the boundary, are held fixed.

## Main definitions

* `CraneYetter.Bridge.Facets.free`: the faces outside the given complex.
* `CraneYetter.Bridge.relSum`: the sum over their labels and indices.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u t i

variable {V : Type t} [LinearOrder V]

open Classical in
/-- The increasing `m`-tuples of vertices in one simplex of the family whose vertices do not span a
simplex of `B`. -/
noncomputable def Facets.free (B : Set (Finset V)) (P : Finset (Fin 5 → V)) (m : ℕ) :
    Finset (Fin m → V) :=
  (Facets.faces P m).filter fun q => Finset.univ.image q ∉ B

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] {J : ι → C} {M : ℕ}

/-- The state sum of an oriented family of 4-simplices relative to `B`, for given frames: the sum
runs over the labels and indices of the free triangles and tetrahedra, those of `B` are given by `f`
and `j`, and the free vertices, edges and triangles alone contribute factors. -/
noncomputable def relSum (E : (Fin 4 → V) → FrameFamily k J M) (B : Set (Finset V))
    (P : Finset (Fin 5 → V)) (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin M) : k :=
  familyDimension k J ^ (((Facets.free B P 1).card : ℤ) - (Facets.free B P 2).card) *
    sumStates (fun a => qdim k (J a)) (Facets.free B P 3) (Facets.free B P 4)
      (fun f j => ∏ s ∈ Facets.faces P 5, term (decide (s ∈ P)) E f j s) f j

end CraneYetter.Bridge
