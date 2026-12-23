import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullSubcomplex

/-!
# Invertible paths and the mapping path object

The simplicial set of invertible paths in a simplicial set and the mapping path object of a map.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial

namespace Export

variable {X Y : SSet.{u}}

/-- The *invertible paths* in `Y`: the full simplicial subset of `Fun(Δ[1], Y)` spanned by the
vertices whose edge of `Y` is invertible.  For a quasicategory these are the natural
isomorphisms between maps `Δ[0] ⟶ Y`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.124.
See more: Lurie, Kerodon, Construction 4.5.2.1 (tag 032Z), case C1 = C
Convention: stated for any simplicial set; an edge is invertible when it has an inverse with both composites witnessed by 2-simplices. -/
noncomputable def invertiblePaths (Y : SSet.{u}) : ((ihom Δ[1]).obj Y).Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | SSet.IsInvertibleEdge Y (SSet.edgeOfArrowVertex v)}

/-- The *mapping path object* of `f : X ⟶ Y`: the pullback of `f` and evaluation at `0` of the
invertible paths in `Y`; its vertices are pairs of a vertex `x` of `X` and an invertible edge
starting at `f x`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.124.
See more: Lurie, Kerodon, Construction 4.5.2.1 (tag 032Z), case C1 = C
Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.37.
See more: Riehl and Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.1.6
Convention: the paths start at the image of the point of `X`, so it is evaluation at 0 as in the Brown factorisation `P_f` (Riehl–Verity), where another convention evaluates at 1; the path object is the full subobject of invertible edges, not the free-isomorphism cotensor; `X`, `Y` any simplicial sets. -/
noncomputable def mappingPathSpace (f : X ⟶ Y) : SSet.{u} :=
  pullback f ((invertiblePaths Y).ι ≫ SSet.evalArrow Y 0)

/-- The projection of the mapping path object of `f : X ⟶ Y` to `X`, sending a pair to its start
point.  It is the projection `q` of the factorisation.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.124.
See more: Lurie, Kerodon, Construction 4.5.2.1 (tag 032Z), case C1 = C
Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.37.
See more: Riehl and Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.1.6
Convention: the projection `q` of the Brown factorisation, for the endpoint 0 and path object of `mappingPathSpace`; another common convention evaluates at 1. -/
noncomputable def mappingPathSpace.start (f : X ⟶ Y) : mappingPathSpace f ⟶ X :=
  pullback.fst _ _

end Export
