import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct.OperadOfOperads
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.UnderlyingFunctor
import Canon.Lemmas.InfinityCat.CoherentNerveMap

/-!
# From ∞-operads to their underlying ∞-categories

The passage from an ∞-operad to its underlying ∞-category maps the ∞-operad of small ∞-operads to
the Cartesian operad of ∞-categories.

## Main definition

* `SSet.OperadOfOperads.ToCategories`: the map `θ` to the Cartesian operad
  `InfinityCat.CatInftyTimes` of ∞-categories.

See more: Lurie, *Higher algebra*, Section 2.2.5.
-/

universe u

open CategoryTheory InfinityCat

namespace SSet

/-- `θ : Op(∞)^⊗ → Cat∞^×`, the map of operadic nerves induced by `O^⊗ ↦ O`: an ∞-operad goes to
its underlying ∞-category, its fibre over `⟨1⟩`, and a multilinear map to the functor that it
restricts to on the product of these fibres.  `Cat∞^×` is the Cartesian operad of ∞-categories,
`InfinityCat.CatInftyTimes`.
See more: Lurie, Higher Algebra, §2.2.5, unnumbered (paragraph before Proposition 2.2.5.15).
See more: lurie-ha p.223 ; entries p.920
Catalogue: ht-con-the-symmetric-monoidal-category-cat-of-small-categories-unde. -/
noncomputable def OperadOfOperads.ToCategories : OperadOfOperads.{u} ⟶ CatInftyTimes.{u} :=
  CoherentNerve.mapOfEnriched ComplementaryLemmas.UnderlyingCategory.functor.{u}

end SSet
