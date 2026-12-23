import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.CategoryTheory.SmallObject.RelativeCellComplex
import Mathlib.CategoryTheory.MorphismProperty.Retract

universe u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TopCat unitInterval

namespace TopCat

/-- A *relative cell complex* of spaces: a map `f : A ⟶ X` that is a transfinite composition,
indexed by a well-ordered `J`, of attachments of cells `∂Dⁿ ⟶ Dⁿ`. Any number of cells of any
dimension may be attached at each step. This is `IsRelativeCellComplex` for the cells `∂Dⁿ ⟶ Dⁿ`.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 424, prose).
Catalogue: ht-def-cofibration-model-structure-on-spaces.
Catalogue: ht-def-relative-cell-complex-2. -/
abbrev relativeCellComplexes : MorphismProperty TopCat.{u} := fun _ _ f =>
  IsRelativeCellComplex.{u, u} (fun n : ℕ => diskBoundaryInclusion.{u} n) f

/-- A *cofibration* of spaces, as Schwede describes the Quillen model structure: a map that is
a retract, in the arrow category, of a relative cell complex.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 424, prose).
Catalogue: ht-def-cofibration-model-structure-on-spaces. -/
def cellCofibrations : MorphismProperty TopCat.{u} :=
  relativeCellComplexes.retracts

end TopCat

namespace Action

variable {G : Type u} [Group G]

/-- A `G`-map `i : A ⟶ X` of `G`-spaces is a *`G`-cofibration* (an equivariant version of an
Hurewicz cofibration) if it has the `G`-equivariant homotopy extension property: for every
`G`-map `φ : X ⟶ Y` and `G`-homotopy `H : A × I → Y` (`H(g a, t) = g H(a, t)`) with
`H(a, 0) = φ(i a)`, there is a `G`-homotopy `H' : X × I → Y` with `H'(x, 0) = φ x` and
`H'(i a, t) = H(a, t)`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §I.1, prose.
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered, prose.
Catalogue: ht-def-g-cofibration. -/
def IsHCofibration {A X : Action TopCat.{u} G} (i : A ⟶ X) : Prop :=
  ∀ (Y : Action TopCat.{u} G) (φ : X ⟶ Y) (H : C(A.V × I, Y.V)),
    (∀ g a t, H (TopCat.Hom.hom (A.ρ g) a, t) = TopCat.Hom.hom (Y.ρ g) (H (a, t))) →
    (∀ a, H (a, 0) = φ.hom.hom (i.hom.hom a)) →
      ∃ H' : C(X.V × I, Y.V),
        (∀ g x t, H' (TopCat.Hom.hom (X.ρ g) x, t) = TopCat.Hom.hom (Y.ρ g) (H' (x, t))) ∧
        (∀ x, H' (x, 0) = φ.hom.hom x) ∧ ∀ a t, H' (i.hom.hom a, t) = H (a, t)

/-- A based `G`-map `i : A ⟶ X` of based `G`-spaces is a *based `G`-cofibration* if it has the
based `G`-homotopy extension property. This is `IsHCofibration` with `Y` and `φ` based and the
`G`-homotopy `H` based, `H(∗, t) = ∗`. The extension `H'` is then based, since `∗ = i(∗)`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §I.1, prose.
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered, prose.
Catalogue: ht-def-g-cofibration. -/
def IsBasedHCofibration {A X : Under (𝟙_ (Action TopCat.{u} G))} (i : A ⟶ X) : Prop :=
  ∀ (Y : Under (𝟙_ (Action TopCat.{u} G))) (φ : X ⟶ Y) (H : C(A.right.V × I, Y.right.V)),
    (∀ g a t, H (TopCat.Hom.hom (A.right.ρ g) a, t) =
      TopCat.Hom.hom (Y.right.ρ g) (H (a, t))) →
    (∀ p t, H (A.hom.hom.hom p, t) = Y.hom.hom.hom p) →
    (∀ a, H (a, 0) = φ.right.hom.hom (i.right.hom.hom a)) →
      ∃ H' : C(X.right.V × I, Y.right.V),
        (∀ g x t, H' (TopCat.Hom.hom (X.right.ρ g) x, t) =
          TopCat.Hom.hom (Y.right.ρ g) (H' (x, t))) ∧
        (∀ x, H' (x, 0) = φ.right.hom.hom x) ∧ ∀ a t, H' (i.right.hom.hom a, t) = H (a, t)

/-- A *relative free `G`-cell complex*: a `G`-map `f : A ⟶ X` of `G`-spaces that is a transfinite
composition, indexed by a well-ordered `J`, of attachments of free cells `G × ∂Dⁿ ⟶ G × Dⁿ`.
This is `IsRelativeCellComplex` for these cells, and the relative form of
`TopGSpace.IsFreeCellComplex` over a discrete group, which is the case `A = ∅`.
See more: Schwede, Symmetric spectra, §4, unnumbered (p. 430, prose bullet lists).
Catalogue: ht-def-free-g-cofibration.
Catalogue: ht-def-relative-cell-complex-2. -/
abbrev relativeFreeCellComplexes : MorphismProperty (Action TopCat.{u} G) := fun _ _ f =>
  IsRelativeCellComplex.{u, u} (fun n : ℕ => copowerMap G (diskBoundaryInclusion.{u} n)) f

/-- A *free `G`-cofibration* of based `G`-spaces: a based `G`-map that is a retract, in the
arrow category of based `G`-spaces, of a based `G`-map whose underlying `G`-map is a relative
free `G`-cell complex.
See more: Schwede, Symmetric spectra, §4, unnumbered (p. 430, prose bullet lists).
Catalogue: ht-def-free-g-cofibration. -/
def basedFreeCofibrations : MorphismProperty (Under (𝟙_ (Action TopCat.{u} G))) :=
  (relativeFreeCellComplexes.inverseImage (Under.forget _)).retracts

/-- A *`G`-cofibration* of based `G`-spaces in Schwede's sense: a based `G`-map that is a retract,
in the arrow category of based `G`-spaces, of a based `G`-map whose underlying `G`-map is a
relative `G`-cell complex, with cells `G/H × ∂Dⁿ ⟶ G/H × Dⁿ` for all subgroups `H` and all `n`.
This is not the `G`-HEP notion `IsBasedHCofibration`.
See more: Schwede, Symmetric spectra, §4, unnumbered (p. 430, prose bullet lists).
Catalogue: ht-def-g-cofibration-3. -/
def basedCellCofibrations : MorphismProperty (Under (𝟙_ (Action TopCat.{u} G))) :=
  (MorphismProperty.inverseImage (fun _ _ f => IsRelativeCellComplex.{u, u}
    (fun p : Subgroup G × ℕ => copowerMap (G ⧸ p.1) (diskBoundaryInclusion.{u} p.2)) f)
    (Under.forget _)).retracts

end Action

namespace PointedGSSet

variable {G : Type u} [Group G]

/-- A *free `G`-cofibration* of based `G`-simplicial sets: a based `G`-map `f : X ⟶ Y` that is
injective in every simplicial degree `n` and such that `G` acts freely on `Yₙ ∖ f(Xₙ)`:
`g y = y` for a simplex `y` outside the image of `f` forces `g = 1`.
See more: Schwede, Symmetric spectra, §4, unnumbered (p. 430, prose bullet lists).
Catalogue: ht-def-free-g-cofibration. -/
def freeCofibrations : MorphismProperty (PointedGSSet G) := fun _ Y f =>
  ∀ n : SimplexCategoryᵒᵖ, Function.Injective (f.right.hom.app n) ∧
    ∀ y : Y.right.V.obj n, y ∉ Set.range (f.right.hom.app n) →
      ∀ g : G, NatTrans.app (Y.right.ρ g) n y = y → g = 1

/-- A *`G`-cofibration* of based `G`-simplicial sets in Schwede's sense: a monomorphism of based
`G`-simplicial sets (i.e. injective in every simplicial dimension).
See more: Schwede, Symmetric spectra, §4, unnumbered (p. 430, prose bullet lists).
Catalogue: ht-def-g-cofibration-3. -/
def cofibrations : MorphismProperty (PointedGSSet G) :=
  MorphismProperty.monomorphisms _

end PointedGSSet
