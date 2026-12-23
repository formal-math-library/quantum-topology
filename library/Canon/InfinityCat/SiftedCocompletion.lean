import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.InfinityCat.FiniteCoproducts
import Canon.InfinityCat.SiftedColimits

/-!
# The sifted cocompletion of an infinity-category with finite coproducts

For a small infinity-category `C` with finite coproducts, the presheaves of spaces on `C` that
turn finite coproducts into products form a full subcategory `P_Σ(C)`. It is the cocompletion of
`C` under small sifted colimits.

## Main definitions

* `InfinityCat.siftedCocompletion C`: the full subcategory `P_Σ(C)` of the presheaves on `C`.
* `InfinityCat.siftedColimitFunctors A D`: the functors from `A` to `D` that preserve small sifted
  colimits, as a full subcategory of all functors.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- The sifted cocompletion `P_Σ(C)`: the full subcategory of the presheaves of small spaces on
`C` on those that carry finite coproducts of `C` to products of spaces. A presheaf is a map
`Cᵒᵖ ⟶ S`, and it carries coproducts to products when its opposite preserves finite coproducts.

See more: lurie-htt p.525
Convention: small means belonging to the universe w; C : SSet.{w + 1} is any simplicial set, the source's being small quasicategories with finite coproducts. -/
noncomputable def siftedCocompletion (C : SSet.{w + 1}) : (SSet.presheaves.{w} C).Subcomplex :=
  fullSubcomplex _ {F | PreservesFiniteCoproducts (SSet.opFunctor.map (SSet.homOfVertex F))}

/-- The full subcategory of `Fun(A, D)` on the functors that preserve small sifted colimits.

See more: lurie-htt p.528
Convention: small means `w`-small; A and D are any simplicial sets, quasicategories in the source. -/
noncomputable def siftedColimitFunctors (A D : SSet.{u}) : ((ihom A).obj D).Subcomplex :=
  fullSubcomplex _ {F | PreservesSiftedColimits.{w} (SSet.homOfVertex F)}

end InfinityCat
