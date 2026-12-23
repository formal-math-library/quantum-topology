/-
Continuous maps of principal bundles with discrete structure group over different bases.
-/
import Canon.FiniteGauge.PrincipalBundle

/-!
# Continuous maps of principal bundles

A continuous map of principal `Γ`-bundles, from a bundle `P'` over a space `X'` to a bundle `P`
over a space `X`, is a continuous map of the total spaces that commutes with the action of `Γ`.
It carries the fibres of `P'` to fibres of `P`, so it induces a map of the bases; the morphisms
of bundles over one base (`FiniteGauge.PrincipalBundleB.Hom`) are the continuous maps of bundles
that induce the identity.  Over manifolds the maps of bundles are the smooth ones,
`FiniteGauge.PrincipalBundleB.SmoothBundleMap`.

## Main definitions

* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap P' P`: the continuous maps of `Γ`-bundles from
  `P'` to `P`.
-/

universe u u' v

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X' : Type u'} [TopologicalSpace X'] {X : Type u}
  [TopologicalSpace X]

/-- A **continuous map of `Γ`-bundles** from the principal `Γ`-bundle `P'` over the space `X'`
to the principal `Γ`-bundle `P` over the space `X`: a continuous map `φ` of the total spaces
which commutes with the right actions of the structure group, `φ (p · g) = φ p · g` for every
point `p` of `P'` and every `g` in `Γ`.  Nothing is asked of the bases: `φ` carries orbits into
orbits, hence induces a map `X' → X`, sending the image of `p` to the image of `φ p`.

Convention: bundles are topological, as in `FiniteGauge.PrincipalBundleB`, over any two spaces and for any discrete group; the right action of `g` is the action of `op g`. -/
@[ext]
structure ContinuousBundleMap (P' : PrincipalBundleB Γ X') (P : PrincipalBundleB Γ X) where
  /-- The map of total spaces. -/
  toFun : P'.TotalSpace → P.TotalSpace
  /-- The map is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The map commutes with the action of the structure group. -/
  map_smul' : ∀ (g : Γᵐᵒᵖ) (p : P'.TotalSpace), toFun (g • p) = g • toFun p

end PrincipalBundleB

end FiniteGauge
