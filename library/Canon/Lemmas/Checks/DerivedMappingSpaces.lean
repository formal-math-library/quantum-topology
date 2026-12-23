import Canon.DerivedGeometry.Descent
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Strict mapping spaces into left fibrations

The space of maps over `B` from a simplicial set `T` into a left fibration is the derived one: it
is a mapping space of left fibrations, hence of the ∞-category of left fibrations over `B`, for a
left fibration in the place of `T`.
-/

universe u

open CategoryTheory SSet

namespace Checks.DerivedMappingSpaces

variable {B : SSet.{u}}

/-- The mapping complexes of the simplicial category of left fibrations over `B`, whose coherent
nerve is the ∞-category of left fibrations over `B`, are the strict spaces of maps over `B`. -/
theorem sHom_eq_overSHom (L W : LFib B) :
    SimplicialCategory.sHom L W = overSHom L.obj W.obj := rfl

/-- Every simplicial set `T` over `B` has a left anodyne map to a left fibration `L` over `B`, and
for every left fibration `W` restriction along it is an equivalence of Kan complexes from the
space of maps `L ⟶ W` over `B`, a mapping complex of left fibrations, to the strict space of maps
`T ⟶ W` over `B`. -/
theorem exists_leftFibration (T : Over B) : ∃ (L : LFib B) (g : T ⟶ L.obj), leftAnodyne g.left ∧
    ∀ W : LFib B, KanComplex (overSHom T W.obj) ∧ IsLocalAlong g W.obj := by
  obtain ⟨Z, i, p, -, hi, hp, h⟩ := exists_leftAnodyne_comp_leftFibration T.hom
  let g : T ⟶ Over.mk p := Over.homMk i h
  have hg : leftAnodyne g.left := hi
  exact ⟨⟨Over.mk p, hp⟩, g, hg, fun W =>
    ⟨kanComplex_overSHom T W.obj W.property, isLocalAlong_of_leftAnodyne g hg W.property⟩⟩

end Checks.DerivedMappingSpaces
