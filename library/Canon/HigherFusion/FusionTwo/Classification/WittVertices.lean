import Canon.HigherFusion.FusionTwo.Classification.WittContext

/-!
# Modules over nondegenerate braided fusion categories

The 2-groupoid `BMF1C^ndeg(sVect)` through `A ↦ Mod(A)`: the contexts on one object and their weak
equivalences, as a superspace through the parity.  It is the source of the map to the Witt space.

## Main definitions

* `HigherFusion.wittVertices k`: the superspace of contexts on one object.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherFusion

variable (k : Type u) [Field k]

/-- The superspace `BMF1C^ndeg(sVect)` modelled through `A ↦ Mod(A)`, the source of `[-]`: the
classifying space of the linear Gray monoids of modules over `sVect`-nondegenerate braided
fusion categories, as connected fusion 2-categories with their maps from `sVect`, and compatible
weak equivalences.  Its paths are weak equivalences, so its components are classes under braided
equivalence; Witt equivalences are not paths here but in `witt`.  The map `omega` to
`bmfNondegenerate`, which sends `Mod(A)` to `A`, is a weak equivalence of superspaces:
`ShortProofs.HigherFusion.WittVertices.isEquivariantWeakEquivalence_omega`.

See more: dhjnppry-classification-fusion-2 p.9
See more: dhjnppry-classification-fusion-2 p.22
See more: dhjnppry-classification-fusion-2 p.53
Convention: `BMF1C^ndeg(sVect)` (p.9) through the fully faithful `A ↦ Mod(A)`: contexts on one object, connected fusion 2-categories as Gray monoids up to completion with the map from `sVect`; the 2-groupoid is the classifying space of their weak equivalences, natural equivalences being homotopies. -/
noncomputable def wittVertices : Superspace.{u + 1} :=
  (WittContext.parityAction 0 : IdInvolution (WittContext.{u, u} k 0)).superspace

end HigherFusion
