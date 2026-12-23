import Canon.AlgebraicTopology.Theta.SegalSheaf
import Mathlib.CategoryTheory.Enriched.EnrichedCat

/-!
# The ∞-categories of Segal sheaves, of (∞,n)-categories and of flagged (∞,n)-categories

Ayala and Francis define three ∞-categories as full subcategories of ∞-categories of functors
with values in spaces: the Segal sheaves and the univalent Segal sheaves (the (∞,n)-categories)
inside the presheaves of spaces on Joyal's category `Θ_n`, and the flagged (∞,n)-categories
inside the sequences of (∞,n)-categories indexed by `[n]`. Each is presented here as a
simplicial category: its mapping spaces are those of the Dwyer–Kan hammock localisation of the
ambient category of strict functors at the objectwise weak homotopy equivalences.

## Main definitions

* `CategoryTheory.Theta.SegalSheaf n`: the ∞-category of Segal sheaves on `Θ_n`.
* `CategoryTheory.Theta.inftyNCat n`: the ∞-category of (∞,n)-categories.
* `CategoryTheory.Theta.FlaggedInftyNCategory n`: the ∞-category of flagged (∞,n)-categories.
-/

universe u v w

open CategoryTheory Opposite Simplicial

/-- The simplicial category with a given type of objects, placed in a category `C` by `f`, whose
mapping spaces are those of the hammock localisation of `C` at `W`: the full simplicial
subcategory of that localisation spanned by the values of `f`. -/
@[instance_reducible]
def CategoryTheory.MorphismProperty.hammockFull {C : Type u} [Category.{v} C]
    (W : MorphismProperty C) [W.ContainsIdentities] {O : Type w} (f : O → C) :
    EnrichedCategory SSet.{max u v} O where
  Hom F G := W.hammockLocalization (f F) (f G)
  id F := W.hammockId (f F)
  comp F G H := W.hammockComp (f F) (f G) (f H)
  id_comp F G := by
    ext k σ
    exact Category.id_comp _
  comp_id F G := by
    ext k σ
    exact Category.comp_id _
  assoc F G H K := by
    ext k σ
    exact Category.assoc _ _ _

namespace CategoryTheory.Theta

/-- The ∞-category of Segal sheaves on Joyal's category `Θ_n`, as a category enriched in
simplicial sets.

An object is a presheaf of topological spaces on `Θ_n` that turns every Segal covering square
into a homotopy pullback square. The simplicial set of maps between two of them is their mapping
space in the ∞-category of all presheaves of spaces on `Θ_n`: the Dwyer–Kan hammock localisation
of presheaves and natural transformations at the maps that are a weak homotopy equivalence at
every object, so zigzags may pass through arbitrary presheaves.

See more: ayala-francis-cobordism-hypothesis p.12
See more: ayala-francis-cobordism-hypothesis p.12

Convention: ∞-categories are simplicial categories; presheaves of spaces form the Dwyer–Kan hammock localisation at levelwise weak equivalences, whose zigzags reduce, as in Dwyer–Kan, by identities and composites only, cancellation holding up to an edge; limit diagrams are homotopy limit diagrams. -/
def SegalSheaf (n : ℕ) : EnrichedCat SSet.{u + 1} :=
  haveI := levelwiseWeakEquivalences_containsIdentities.{u} (n := n)
  letI := MorphismProperty.hammockFull
    ((DeltaGenerated.weakHomotopyEquivalences.inverseImage
      TopCat.toDeltaGenerated.{u}).functorCategory (Theta n)ᵒᵖ)
    fun F : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n)) => F.obj
  EnrichedCat.of SSet.{u + 1} (ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n)))

/-- The ∞-category `Cat_n` of (∞,n)-categories, as a category enriched in simplicial sets.

An object, an (∞,n)-category, is a univalent Segal sheaf on Joyal's category `Θ_n`: a presheaf
of topological spaces on `Θ_n` that carries the opposite of every Segal covering diagram, and of
every univalence diagram, to a homotopy limit diagram.

The simplicial set of maps from `F` to `G` is the mapping space from `F` to `G` in the ∞-category
of all presheaves of spaces on `Θ_n`, so that `Cat_n` is a full subcategory of it. That
∞-category is the Dwyer–Kan hammock localisation of the category of presheaves and natural
transformations at the maps that are a weak homotopy equivalence at every object of `Θ_n`. A
vertex of the mapping space is a zigzag of natural transformations from `F` to `G`, through
arbitrary presheaves, whose backward maps are such equivalences, and a simplex of dimension `k`
is a zigzag of chains of `k` such equivalences; identities and adjacent maps of one direction
are contracted. The identity is the empty zigzag and composition joins zigzags end to end.

See more: ayala-francis-cobordism-hypothesis p.12
See more: ayala-francis-cobordism-hypothesis p.12

Convention: ∞-categories are simplicial categories; presheaves of spaces form the Dwyer–Kan hammock localisation at levelwise weak equivalences, whose zigzags reduce, as in Dwyer–Kan, by identities and composites only, cancellation holding up to an edge; limit diagrams are homotopy limit diagrams. -/
def inftyNCat (n : ℕ) : EnrichedCat SSet.{u + 1} :=
  haveI := levelwiseWeakEquivalences_containsIdentities.{u} (n := n)
  letI := MorphismProperty.hammockFull
    ((DeltaGenerated.weakHomotopyEquivalences.inverseImage
      TopCat.toDeltaGenerated.{u}).functorCategory (Theta n)ᵒᵖ)
    fun F : UnivalentSegalSheaf.{u} n => F.obj
  EnrichedCat.of SSet.{u + 1} (UnivalentSegalSheaf.{u} n)

/-- The ∞-category `fCat_n` of flagged (∞,n)-categories, as a category enriched in simplicial
sets.

An object is a sequence `C_0 → ⋯ → C_n` of (∞,n)-categories that satisfies `IsFlagged`: the
`k`-th term is an (∞,k)-category and the map from the `j`-th to the `k`-th is
`(k−j)`-connective. The simplicial set of maps between two sequences is their mapping space in
the ∞-category of all functors from `[n]` to presheaves of spaces on `Θ_n`: the Dwyer–Kan
hammock localisation of those strict functors at the transformations that are a weak homotopy
equivalence at every index and every object of `Θ_n`. So a map need only commute with the
sequences up to coherent homotopy, and the objects form a full subcategory of the functors
from `[n]` to `Cat_n`.

See more: standard textbooks
See more: ayala-francis-cobordism-hypothesis p.12

Convention: ∞-categories are simplicial categories; functors from [n] to presheaves are strict ones, in their Dwyer–Kan hammock localisation at transformations that are weak equivalences at each index and object; as in Dwyer–Kan, zigzags reduce by identities and composites only. -/
def FlaggedInftyNCategory (n : ℕ) : EnrichedCat SSet.{u + 1} :=
  haveI : (((DeltaGenerated.weakHomotopyEquivalences.inverseImage
      TopCat.toDeltaGenerated.{u}).functorCategory (Theta n)ᵒᵖ).functorCategory
        (Fin (n + 1))).ContainsIdentities :=
    ⟨fun _ _ => levelwiseWeakEquivalences_containsIdentities.{u}.id_mem _⟩
  letI := MorphismProperty.hammockFull
    (((DeltaGenerated.weakHomotopyEquivalences.inverseImage
      TopCat.toDeltaGenerated.{u}).functorCategory (Theta n)ᵒᵖ).functorCategory (Fin (n + 1)))
    fun C : ObjectProperty.FullSubcategory (IsFlagged.{u} (n := n)) =>
      C.obj ⋙ ObjectProperty.ι _
  EnrichedCat.of SSet.{u + 1} (ObjectProperty.FullSubcategory (IsFlagged.{u} (n := n)))

end CategoryTheory.Theta
