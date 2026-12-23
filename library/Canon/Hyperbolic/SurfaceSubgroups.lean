/-
Quasi-Fuchsian surface subgroups of hyperbolic 3-manifold groups.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Hyperbolic.Manifold
import Canon.Hyperbolic.QuasiFuchsian

/-!
# Quasi-Fuchsian surface subgroups

For a complete hyperbolic structure `X ≅ H³/Γ` the group `Γ` is the fundamental group of `X`,
given with its action on hyperbolic space and so on the sphere at infinity.

## Main definitions

* `Hyperbolic.CompleteStructure.QuasiFuchsianSurfaceSubgroup S`: the subgroups of `Γ` that are
  quasi-Fuchsian and are groups of closed orientable surfaces of genus at least two.
-/

namespace Hyperbolic

/-- A *quasi-Fuchsian surface subgroup* of the fundamental group of a complete hyperbolic
structure `X ≅ H³/Γ`: a subgroup of `Γ` which is a quasi-Fuchsian group of isometries and which,
as an abstract group, is the group of a closed orientable surface of genus at least two. The
subgroup is part of the data, and two of these are equal when the subgroups are.

See more: afw-3-manifold-groups p.58
Convention: the manifold need not be closed as in the source, any complete structure serving; the fundamental group is identified with the deck group `Γ`, as the source fixes an identification; the surface is closed, orientable, of genus at least two; quasi-Fuchsian is `Hyperbolic.IsQuasiFuchsian`. -/
structure CompleteStructure.QuasiFuchsianSurfaceSubgroup {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) where
  /-- The group of isometries. -/
  toSubgroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)
  /-- It consists of covering transformations. -/
  le_Γ : toSubgroup ≤ S.Γ
  /-- It is quasi-Fuchsian. -/
  isQuasiFuchsian : IsQuasiFuchsian toSubgroup
  /-- It is the group of a closed orientable surface of genus at least two. -/
  isSurfaceGroup : IsSurfaceGroup toSubgroup

end Hyperbolic
