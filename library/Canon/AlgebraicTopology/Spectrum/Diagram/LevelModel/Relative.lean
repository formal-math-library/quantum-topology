import Canon.CategoryTheory.Enriched.BasedSpace.Free
import Canon.Topology.Category.CompactlyGenerated.SmashWH.Quillen

/-!
# The level model structure on `D`-spaces relative to a subcategory

`T` is the category `KTopStar.TObj` of based weak Hausdorff k-spaces under the smash product.
For a `T`-category `D`, a `D`-space is an `EnrichedDiagram T D`: based spaces `X d` with based
maps `X d ∧ D(d, e) → X e`. A set `C` of objects of `D` cuts down the levels that are tested.

* `HomotopicalAlgebra.relativeLevelEquivalences`, `relativeLevelFibrations`,
  `relativeQCofibrations`, `relativeGeneratingQCofibrations`,
  `relativeGeneratingAcyclicQCofibrations`: the five classes of maps of `D`-spaces.
-/

universe u w

open CategoryTheory MonoidalCategory

attribute [local instance] KTopStar.instMonoidalT KTopStar.instSymmetricT

namespace HomotopicalAlgebra

open CategoryTheory.EnrichedDiagram

variable {D : Type w} [EnrichedCategory KTopStar.TObj.{u} D]

/-- The level equivalences of `D`-spaces relative to a subcategory with object set `C`: the maps
`f` with `f(c) : X(c) → Y(c)` a weak homotopy equivalence of based spaces for every `c ∈ C`.

See more: mmss-diagram-spectra p.22
See more: mmss-diagram-spectra p.14
Convention: a subcategory enters only through its objects; `D` need not be skeletally small. -/
def relativeLevelEquivalences (C : Set D) :
    MorphismProperty (EnrichedDiagram KTopStar.TObj.{u} D) := fun _ _ f =>
  ∀ c ∈ C, KTopStar.weakHomotopyEquivalences ((evaluation c).map f)

/-- The level fibrations of `D`-spaces relative to a subcategory with object set `C`: the maps
`f` with `f(c)` a Serre fibration for every `c ∈ C`.

See more: mmss-diagram-spectra p.22
See more: mmss-diagram-spectra p.14
Convention: a subcategory enters only through its objects; `D` need not be skeletally small. -/
def relativeLevelFibrations (C : Set D) :
    MorphismProperty (EnrichedDiagram KTopStar.TObj.{u} D) := fun _ _ f =>
  ∀ c ∈ C, KTopStar.serreFibrations ((evaluation c).map f)

/-- The q-cofibrations relative to `C`: the maps with the left lifting property against the maps
that are level equivalences and level fibrations relative to `C`.

See more: mmss-diagram-spectra p.22
See more: mmss-diagram-spectra p.14
Convention: a subcategory enters only through its objects; `D` need not be skeletally small. -/
def relativeQCofibrations (C : Set D) :
    MorphismProperty (EnrichedDiagram KTopStar.TObj.{u} D) :=
  (relativeLevelEquivalences C ⊓ relativeLevelFibrations C).llp

/-- The generating q-cofibrations relative to `C`: the maps `F_c i` of free `D`-spaces, for
`c ∈ C` and `i` one of the inclusions `(∂Dⁿ)₊ → (Dⁿ)₊`.

See more: mmss-diagram-spectra p.22
See more: mmss-diagram-spectra p.14
Convention: a subcategory enters only through its objects; `D` need not be skeletally small. -/
def relativeGeneratingQCofibrations (C : Set D) :
    MorphismProperty (EnrichedDiagram KTopStar.TObj.{u} D) :=
  fun _ _ f => ∃ c ∈ C, KTopStar.generatingCofibrations.strictMap (free c) f

/-- The generating acyclic q-cofibrations relative to `C`: the maps `F_c j` of free `D`-spaces,
for `c ∈ C` and `j` one of the inclusions `(Dⁿ)₊ → (Dⁿ × I)₊` at the end `0`.

See more: mmss-diagram-spectra p.22
Convention: a subcategory enters only through its objects; `D` need not be skeletally small. -/
def relativeGeneratingAcyclicQCofibrations (C : Set D) :
    MorphismProperty (EnrichedDiagram KTopStar.TObj.{u} D) :=
  fun _ _ f => ∃ c ∈ C, KTopStar.generatingAcyclicCofibrations.strictMap (free c) f

end HomotopicalAlgebra
