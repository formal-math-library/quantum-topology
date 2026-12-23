import Canon.InfinityFoundations.HomotopyEquivalence
import Canon.InfinityFoundations.MappingSpace

/-!
# Comparison of the mapping spaces of an ∞-category
-/

universe u

open CategoryTheory Simplicial

namespace InfinityFoundations

/-- In an ∞-category `Hom^R(x, y)`, `Hom^L(x, y)` and `Map(x, y)` are Kan complexes, `Map(x, y)`
is the fibre over `x` of the fat slice over `y` and the fibre over `y` of the fat slice under
`x`, and the canonical maps from `Hom^R(x, y)` and `Hom^L(x, y)` to `Map(x, y)` are homotopy
equivalences.

Catalogue: qt-thm-w-gl-equivalence-criterion-and-mapping-spaces
First proved or stated (we believe): Joyal (2008), The Theory of Quasi-Categories and its Applications; Lurie (2009), Higher Topos Theory.
See more: lurie-htt p.260 -/
theorem mappingSpaces_kanComplex_and_homotopyEquivalent (C : SSet.{u}) [C.Quasicategory]
    (x y : C _⦋0⦌) :
    IsIso (fatSliceOverFibreToMapSpace x y) ∧ IsIso (fatSliceUnderFibreToMapSpace x y) ∧
      SSet.KanComplex (rightMappingSpace x y) ∧ SSet.KanComplex (leftMappingSpace x y) ∧
        SSet.KanComplex (SSet.mapSpace C x y) ∧
          IsHomotopyEquivalence (rightToMapSpace x y) ∧
            IsHomotopyEquivalence (leftToMapSpace x y) :=
  sorry

end InfinityFoundations
