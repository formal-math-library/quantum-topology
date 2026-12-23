import Canon.InfinityCat.TStructure
import Canon.InfinityFoundations.LocalObject

/-!
# Localization of a stable infinity-category at a set of morphisms

Blumberg, Gepner and Tabuada localize stable infinity-categories of presheaves of spectra at sets of
morphisms and use that the results are stable.  An object `Z` is local for a morphism `s : a ⟶ b`
when composition with `s` is an equivalence from the space of maps `b ⟶ Z` to the space of maps
`a ⟶ Z`.  The homotopy groups of these spaces see the maps of degree zero and up only, so the local
objects need not be closed under suspension, and then they do not span a stable subcategory.  A
localization among stable infinity-categories inverts the desuspensions of the morphisms as well:
its local objects are those all of whose shifts are local.

## Main definitions

* `ComplementaryLemmas.stableLocalSubcategory S`: the full subcategory of the objects all of whose shifts
  are `S`-local.
-/

universe u

open CategoryTheory Simplicial

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- The localization of a stable infinity-category `X` at a set `S` of morphisms, taken among stable
infinity-categories: the full subcategory of `X` spanned by the objects all of whose suspensions and
desuspensions are `S`-local.  When the `S`-local objects are closed under suspension, this is the
full subcategory on the `S`-local objects. -/
noncomputable def stableLocalSubcategory (S : Set (X _⦋1⦌)) : X.Subcomplex :=
  InfinityCat.fullSubcomplex X {Z | ∀ (n : ℤ) (Z' : X _⦋0⦌),
    InfinityCat.IsShift X n Z Z' → InfinityCat.IsLocalObject S Z'}

end ComplementaryLemmas
