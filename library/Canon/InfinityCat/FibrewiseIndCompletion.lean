import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.LinearFunctors

/-!
# Fibrewise Ind-completion of a family of infinity-categories

A family of infinity-categories over `S` is a coCartesian fibration over `S`.  A map of families
exhibits a fibrewise Ind-completion if on each fibre it exhibits an Ind-completion and the
transition functors of the target preserve small filtered colimits; these are then the
extensions of the transition functors of the source, so a diagram of categories `C(s)` gives
the diagram of the categories `Ind(C(s))` without a choice of extensions.  The limit of that
diagram is the infinity-category of coCartesian sections of the target.

## Main definitions

* `InfinityCat.IsFibrewiseIndCompletion p q i`: over `S`, the map `i` from `p` to `q` exhibits
  `q` as the fibrewise Ind-completion of `p`.
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- For maps `p : X ⟶ S` and `q : Y ⟶ S`, a map `i : X ⟶ Y` *exhibits `q` as the fibrewise
Ind-completion of `p`* if it is a map over `S` of coCartesian fibrations that carries
coCartesian edges to coCartesian edges, its restriction to the fibres over each vertex of `S`
exhibits an Ind-completion, and every functor between fibres of `q` associated to an edge of
`S` preserves small filtered colimits.

See more: lurie-htt p.425 ; lurie-htt p.424 ; lurie-htt p.139
Convention: the source's Ind-completion of one infinity-category, applied to each member of a family; functoriality is that of the extensions preserving filtered colimits. Small means `w`-small. -/
def IsFibrewiseIndCompletion {S X Y : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (i : X ⟶ Y) : Prop :=
  IsCoCartesianFibration p ∧ IsCoCartesianFibration q ∧
    (∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e)) ∧
    (∃ h : i ≫ q = p, ∀ s : S _⦋0⦌, IsIndCompletion.{w} (fibreMap i h s)) ∧
    ∀ (s t : S _⦋0⦌) (f : Edge s t) (F : (fibre q s : SSet.{u}) ⟶ (fibre q t : SSet.{u})),
      IsAssociatedFunctor q f F → PreservesFilteredColimits.{w} F

end InfinityCat
