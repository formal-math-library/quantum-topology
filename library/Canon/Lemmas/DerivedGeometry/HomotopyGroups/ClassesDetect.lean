import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ClassesProduct
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductTransport
import Canon.Lemmas.InfinityCat.MappingClasses
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Homotopy classes of maps detect homotopy equivalences

Two maps to a Kan complex with the same class are homotopic, so a map of Kan complexes that gives
a bijection of classes of maps from every simplicial set is a homotopy equivalence.

## Main results

* `DerivedGeometry.isHomotopyEquivalence_of_bijective_classMap`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet

namespace DerivedGeometry

variable {K X Y : SSet.{u}}

/-- A map of Kan complexes with bijective maps of classes is a homotopy equivalence. -/
theorem isHomotopyEquivalence_of_bijective_classMap [KanComplex X] [KanComplex Y] {f : X ⟶ Y}
    (h : ∀ K : SSet.{u}, Function.Bijective (classMap K f)) :
    InfinityCat.IsHomotopyEquivalence f := by
  refine InfinityCat.isHomotopyEquivalence_of_homotopy f (fun K g g' ⟨H⟩ => ?_) fun K b => ?_
  · refine nonempty_homotopy_of_classOf_eq ((h K).1 ?_)
    rw [classMap_classOf, classMap_classOf, classOf_eq_of_homotopy K H]
  · obtain ⟨c, hc⟩ := (h K).2 (classOf K b)
    obtain ⟨g, rfl⟩ := classOf_surjective K c
    rw [classMap_classOf] at hc
    exact ⟨g, nonempty_homotopy_of_classOf_eq hc⟩

end DerivedGeometry
