import Canon.AlgebraicTopology.Theta.SegalSheaf
import Canon.Topology.Category.DeltaGenerated.Quillen.Pi
import Canon.Lemmas.CategoryTheory.HammockValue

/-!
# Path components of the levels of a presheaf of spaces on `Θ_n`

For an object `T` of `Θ_n`, the set of path components of the space `F T` is a functor of the
presheaf of spaces `F`, and it carries the levelwise weak homotopy equivalences to bijections.
Hence a vertex of a hammock mapping space from `F` to `G` acts on these sets.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.Theta

variable (n : ℕ)

/-- The set of path components of the level `T` of a presheaf of spaces on `Θ_n`, as a functor
of the presheaf. -/
def levelComponents (T : (Theta n)ᵒᵖ) : ((Theta n)ᵒᵖ ⥤ TopCat.{u}) ⥤ Type u where
  obj F := ZerothHomotopy (TopCat.toDeltaGenerated.obj (F.obj T))
  map α := ↾(DeltaGeneratedQuillen.pi0Map (TopCat.toDeltaGenerated.map (α.app T)).hom.hom)
  map_id F := by
    ext x
    induction x using ZerothHomotopy.rec
    rfl
  map_comp α β := by
    ext x
    induction x using ZerothHomotopy.rec
    rfl

/-- A levelwise weak homotopy equivalence is a bijection on the path components of every
level. -/
theorem levelComponents_isInvertedBy (T : (Theta n)ᵒᵖ) :
    (levelwiseWeakEquivalences.{u} n).IsInvertedBy (levelComponents n T) :=
  fun _ _ _ hα => (isIso_iff_bijective _).2 (hα T).1

/-- The path component of a point of the level `T`. -/
def levelComponent {n : ℕ} {T : (Theta n)ᵒᵖ} {F : (Theta n)ᵒᵖ ⥤ TopCat.{u}} (x : F.obj T) :
    (levelComponents n T).obj F :=
  ZerothHomotopy.mk (X := TopCat.toDeltaGenerated.obj (F.obj T)) x

/-- Every path component of the level `T` is the component of a point. -/
theorem levelComponent_surjective {n : ℕ} {T : (Theta n)ᵒᵖ} {F : (Theta n)ᵒᵖ ⥤ TopCat.{u}} :
    Function.Surjective (levelComponent (F := F) (T := T)) := fun c => by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  exact ⟨x, rfl⟩

/-- A natural transformation carries the component of a point to the component of its image. -/
theorem levelComponents_map_levelComponent {n : ℕ} {T : (Theta n)ᵒᵖ}
    {F G : (Theta n)ᵒᵖ ⥤ TopCat.{u}} (α : F ⟶ G) (x : F.obj T) :
    (levelComponents n T).map α (levelComponent x) = levelComponent ((α.app T).hom x) :=
  rfl

end CategoryTheory.Theta
