import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FullSubcomplex

/-!
# Essential images of functors between infinity-categories

## Main definitions

* `InfinityCat.essentialImage F`: the full subcategory of the target of `F` spanned by the
  objects equivalent to a value of `F`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The *essential image* of a map `F : C ⟶ D` of infinity-categories: the full subcategory of
`D` spanned by the objects `d` that receive an invertible edge from `F c` for some object `c` of
`C`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.261.
See more: Lurie, Kerodon, Definition 4.6.2.11 (tag 01JQ); van der Weide, Univalent Enriched Categories
and the Enriched Rezk Completion, Example 4.4
Convention: the full simplicial subset on the objects joined to a value of F by an invertible map out of it; a standard treatment takes infinity-categories (D a quasicategory), and the same words are the definition here for any simplicial sets. -/
def essentialImage (F : C ⟶ D) : D.Subcomplex :=
  fullSubcomplex D {d | ∃ (c : C _⦋0⦌) (e : Edge (F.app _ c) d), IsInvertibleEdge e}

end InfinityCat
