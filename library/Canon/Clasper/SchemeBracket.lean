/-
Schemes for a link and their brackets, after Habiro, Claspers and finite type invariants of
links, §6.2.
-/
import Canon.Clasper.Link
import Canon.Clasper.Graph
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Schemes for a link and their brackets

A scheme of size `l` for a link `γ` in an oriented 3-manifold `M` is a family `S₁, …, S_l` of
pairwise disjoint claspers for `γ`.  If every member is tame, surgery on any subfamily `S'`
turns `γ` into a link `γ^{S'}` in `M`, and the bracket of the scheme is the alternating sum

`∑_{S' ⊆ S} (-1)^{l - |S'|} class(γ^{S'})`

of the classes of these `2 ^ l` links, an element of the free abelian group on the classes of
links of the pattern of `γ`.  For the empty scheme it is the class of `γ`, and for a scheme with
one member `G` it is the class of the result of surgery on `G` minus the class of `γ`.

Surgery on a tame clasper is realised inside `M` by a map of `M` which is the identity away
from the clasper (`Clasper.GraphClasper.IsSurgeryMap`).  The maps of disjoint claspers can be
taken to move points in disjoint subsets of `M` only, and surgery on a subfamily is then
realised by the map which is, on the subset of each of its members, the map of that member, and
the identity elsewhere.

The bracket is given as a relation: the results of surgery are links determined up to
equivalence, and a bracket is the alternating sum for some maps realising the surgeries.  For a
scheme with one member the brackets are the differences of the class of a result of surgery, in
the sense of `Clasper.Link.IsSurgery`, and of the class of the link.

The same alternating sums over the subfamilies of a family of claspers, of the classes of
closed 3-manifolds instead of links, are the generators of `Clasper.yFiltration`.

## Main definitions

* `Clasper.Link.IsSchemeBracket γ S x`: the family `S` is a scheme of tame claspers for the link
  `γ`, and `x` is its bracket.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}

namespace Link

/-- The family `S = (S 0, …, S (l - 1))` of graph claspers for the link `γ` in the oriented
manifold `(M, o)` is a **scheme** of size `l` of tame claspers, and `x` is its **bracket**, an
element of the free abelian group on the set of classes of links of the pattern of `γ`, two
links being in one class when they are equivalent, that is, ambient isotopic relative to the
end points.

In full: the members lie in pairwise disjoint subsets `N i` of `M`, so that they are pairwise
disjoint claspers, and each member is tame: a map `f i` of `M` realises surgery on `S i` and is
the identity outside `N i`.  For every set `s` of indices the map `F s` performs the surgeries
of the members `S i` with `i ∈ s`: it is `f i` on `N i` for `i ∈ s`, and the identity at the
points outside these `N i`.  The link `R s`, the result `γ^{S'}` of surgery on the subfamily
`S' = {S i | i ∈ s}`, is the image of `γ`, arcs and circles, under `F s`.  Then `x` is the sum,
over all `2 ^ l` sets `s` of indices, of `(-1) ^ (l - |s|)` times the class of `R s`.

So the bracket of the empty scheme is the class of `γ`, and the bracket of a scheme with one
member `G` is the class of the result of surgery on `G` minus the class of `γ`.

The source takes a scheme of any tame claspers.  The members here are graph claspers, which have
no boxes: schemes with claspers that have boxes are left out, as surgery on such a clasper is not
defined in this library.

See more: habiro-claspers p.47
See more: habiro-claspers p.48
See more: habiro-claspers p.47 ; habiro-claspers p.48
Convention: narrower than the source: only members without boxes (`Clasper.GraphClasper`), where the source allows boxes; a relation, as `Clasper.Link.IsSurgery`: `x` is the bracket through some maps realising the surgeries, results taken up to equivalence; a family that is no scheme of tame claspers has no bracket; `M` is oriented, of any dimension; no base link: the group depends only on the pattern. -/
def IsSchemeBracket {o : Manifold.Orientation I M} {l : ℕ} (γ : Link I M P c)
    (S : Fin l → GraphClasper o γ.carrier)
    (x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))) : Prop :=
  ∃ (N : Fin l → Set M) (f : Fin l → M → M) (F : Finset (Fin l) → M → M)
    (R : Finset (Fin l) → Link I M P c),
    Pairwise (fun i j => Disjoint (N i) (N j)) ∧
    (∀ i, (S i).carrier ⊆ N i ∧ (S i).IsSurgeryMap (f i) ∧ ∀ p, p ∉ N i → f i p = p) ∧
    (∀ s, ∀ i ∈ s, ∀ p ∈ N i, F s p = f i p) ∧
    (∀ s p, (∀ i ∈ s, p ∉ N i) → F s p = p) ∧
    (∀ s, (∀ j t, (R s).arc j t = F s (γ.arc j t)) ∧ ∀ j t, (R s).toFun j t = F s (γ.toFun j t)) ∧
    x = ∑ s : Finset (Fin l), (-1 : ℤ) ^ (l - s.card) • FreeAbelianGroup.of (Quot.mk _ (R s))

end Link

end Clasper
