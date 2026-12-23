import Canon.CategoryTheory.InfinityOne.Spaces
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.MappingClassesPoint

/-!
# Functors on classes of morphisms

A map of quasicategories acts on the homotopy classes of edges between two vertices. It is full at
these vertices if every class between the images comes from one upstairs. This is so when it is a
homotopy equivalence on the mapping space.

## Main definitions and results

* `ComplementaryLemmas.MorphismClasses.mapClass`: the action on classes.
* `ComplementaryLemmas.MorphismClasses.IsFullAt`: fullness at two vertices.
* `ComplementaryLemmas.MorphismClasses.isFullAt_of_isHomotopyEquivalence`: the criterion by mapping spaces.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.MorphismClasses

variable {X Y Z : SSet.{u}}

/-- The action of a map of simplicial sets on classes of edges. -/
def mapClass (F : X ⟶ Y) {x y : X _⦋0⦌} (m : hoObj x ⟶ hoObj y) :
    hoObj (F.app _ x) ⟶ hoObj (F.app _ y) :=
  (hoFunctor.map F).toFunctor.map m

/-- The class of an edge is sent to the class of its image. -/
theorem mapClass_homMk (F : X ⟶ Y) {x y : X _⦋0⦌} (e : Edge x y) :
    mapClass F (Truncated.HomotopyCategory.homMk e.toTruncated) =
      Truncated.HomotopyCategory.homMk (e.map F).toTruncated :=
  Truncated.mapHomotopyCategory_homMk _ _

/-- The action of a composite. -/
theorem mapClass_comp [Quasicategory X] (F : X ⟶ Y) (G : Y ⟶ Z) {x y : X _⦋0⦌}
    (m : hoObj x ⟶ hoObj y) : mapClass (F ≫ G) m = mapClass G (mapClass F m) := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  rw [mapClass_homMk, mapClass_homMk]
  exact (mapClass_homMk G (e.map F)).symm

/-- A map of simplicial sets is *full* at two vertices if it is surjective on the classes of edges
between them. -/
def IsFullAt (F : X ⟶ Y) (x y : X _⦋0⦌) : Prop :=
  Function.Surjective (mapClass F (x := x) (y := y))

/-- A map that is a homotopy equivalence on a mapping space is full there. -/
theorem isFullAt_of_isHomotopyEquivalence [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y)
    {x y : X _⦋0⦌} (h : InfinityFoundations.IsHomotopyEquivalence (SSet.homSpace.map F x y)) :
    IsFullAt F x y :=
  (MappingClass.bijective_map_of_isHomotopyEquivalence F h).2

/-- An isomorphism is full. -/
theorem isFullAt_of_isIso [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y) [IsIso F]
    (x y : X _⦋0⦌) : IsFullAt F x y := by
  have := isEquivalence_hoFunctor_map (isEquivalence_of_isIso F)
  exact (hoFunctor.map F).toFunctor.map_surjective

namespace IsFullAt

variable [Quasicategory X] {F : X ⟶ Y} {G : Y ⟶ Z} {x y : X _⦋0⦌}

/-- Full maps compose. -/
theorem comp (hF : IsFullAt F x y) (hG : IsFullAt G (F.app _ x) (F.app _ y)) :
    IsFullAt (F ≫ G) x y := by
  intro n
  obtain ⟨n', rfl⟩ := hG n
  obtain ⟨m, rfl⟩ := hF n'
  exact ⟨m, mapClass_comp F G m⟩

/-- If a composite is full, the second map is full. -/
theorem of_comp (h : IsFullAt (F ≫ G) x y) : IsFullAt G (F.app _ x) (F.app _ y) := by
  intro n
  obtain ⟨m, rfl⟩ := h n
  exact ⟨mapClass F m, (mapClass_comp F G m).symm⟩

end IsFullAt

end ComplementaryLemmas.MorphismClasses
