import Canon.HigherCat.SegalSpace

/-!
# Invertible points of a Segal space

A point `α` of the space `X_1` of arrows of a Segal space is invertible when there is an arrow
`β` back from its target to its source such that the two composites of `α` and `β` lie in the
essential image of the degeneracy map `X_0 ⟶ X_1`: each lies in a path component of `X_1` that
contains an identity arrow.

## Main definitions

* `HigherCat.IsDegenerateClass X w`: the homotopy class `w` of arrows lies in the essential
  image of the degeneracy map.
* `HigherCat.IsInvertiblePoint X h α`: the point `α` of `X_1` of the Segal space `X` is
  invertible.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (X : SimplicialObject SSet.{u})

/-- A homotopy class `w` of arrows from `x` to `y` of a simplicial space lies in the essential
image of the degeneracy map `X_0 ⟶ X_1` when the path component of `X_1` that contains the
arrows of `w` also contains a degenerate arrow. -/
def IsDegenerateClass {x y : (X _⦋0⦌) _⦋0⦌} (w : SSet.π₀ (mapSpace X x y)) : Prop :=
  SSet.mapπ₀ (hoPullback.fst _ _) w ∈ Set.range (SSet.mapπ₀ (X.σ 0))

/-- A point `α` of `X_1`, an arrow of the Segal space `X`, is invertible when there is a point
`β` of the space of arrows from the target of `α` to its source, the fibre of
`X_1 ⟶ X_0 × X_0` over the pair of the target and the source of `α`, such that a composite of
`β` followed by `α` and a composite of `α` followed by `β` both lie in the essential image of
the degeneracy map `X_0 ⟶ X_1`.

See more: gaitsgory-rozenblyum-vol1 p.469
See more: gaitsgory-rozenblyum-vol1 p.469
Convention: the fibre is the homotopy fibre `mapSpace`, and composites are taken for the relation `IsComposite` between homotopy classes of arrows, which for a Segal space is the graph of the composition given by the Segal equivalence. -/
def IsInvertiblePoint (_ : IsSegalSpace X) (α : (X _⦋1⦌) _⦋0⦌) : Prop :=
  ∃ β : (mapSpace X (edgeTarget X α) (edgeSource X α)) _⦋0⦌,
    (∃ w : SSet.π₀ (mapSpace X (edgeTarget X α) (edgeTarget X α)),
      IsComposite X (SSet.π₀.mk β) (SSet.π₀.mk (mapSpace.ofEdge X α)) w ∧
        IsDegenerateClass X w) ∧
    ∃ w : SSet.π₀ (mapSpace X (edgeSource X α) (edgeSource X α)),
      IsComposite X (SSet.π₀.mk (mapSpace.ofEdge X α)) (SSet.π₀.mk β) w ∧
        IsDegenerateClass X w

end HigherCat
