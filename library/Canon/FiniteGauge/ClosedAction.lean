/-
The exponentiated action of a principal bundle over a closed oriented 3-manifold, computed on a
cycle that represents the fundamental class.
-/
import Canon.Bordism.FundamentalCycle
import Canon.FiniteGauge.CharClass

/-!
# The action of a bundle over a closed oriented `3`-manifold

Let `Γ` be a group and `ω` a `3`-cocycle of `Γ` with values in the circle group.  The classical
action of the gauge theory twisted by `ω` gives a principal `Γ`-bundle `P` over a closed
oriented `3`-manifold `X` the number `e^{2πi S_X(P)}`: the value of the pull-back of the cocycle
along a classifying map of `P` on the fundamental class of `X`.  Here the classifying map is a
choice of a point in every fibre of `P` and the fundamental class is given by a singular cycle
that represents it; for a cocycle the number depends on neither.

## Main definitions

* `FiniteGauge.PrincipalBundleB.chainWeight P ω S z`: the value `⟨P^*ω(S), z⟩` of the cochain of
  a choice `S` of points in the fibres of `P` on a singular chain `z`.
* `FiniteGauge.PrincipalBundleB.closedAction P ω hω S x`: the exponentiated action of `P` over a
  closed oriented `3`-manifold, on a fundamental cycle `x`.
-/

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ]

/-- The value `⟨P^*ω(S), z⟩`, in the circle, of the cochain of a principal bundle `P` and a
choice `S` of a point in every fibre on a singular `3`-chain `z`: the product, over the
singular simplices of `z`, of `ω` of the transports of `P` along the edges `01`, `12`, `23` of
the simplex relative to `S`, raised to the coefficient of the simplex. -/
noncomputable def chainWeight {X : Type u} [TopologicalSpace X] (P : PrincipalBundleB Γ X)
    (ω : Γ → Γ → Γ → Circle) (S : ∀ x, P.proj ⁻¹' {x})
    (z : AlgebraicTopology.singularChain X 3) : Circle :=
  Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω) z)

/-- The **exponentiated action** `e^{2πi S_X(P)}` **of a principal bundle over a closed oriented
`3`-manifold**: the value of the pull-back of the cocycle along a classifying map of the bundle
on the fundamental class of the manifold.

Here `P` is a principal `Γ`-bundle over the closed oriented `3`-manifold `X` and `ω` is a
`3`-cocycle of `Γ` with values in the circle group.
The classifying map is given by a choice `S` of a point in every fibre of `P`, and the
fundamental class `[X]` by a singular cycle `x` that represents it.  The action is the number
`⟨P^*ω(S), x⟩`: the product, over the singular simplices of `x`, of `ω` of the transports of `P`
along the edges `01`, `12`, `23` of the simplex relative to `S`, raised to the coefficient of
the simplex.  In the simplicial model of the classifying space, the nerve of `Γ`, whose
`3`-simplices are the triples of group elements, this is the value of the cocycle `ω` on the
image of the cycle under the classifying map that the chosen points determine.

The number depends neither on the chosen points nor on the cycle that represents `[X]`, and
it is the same for isomorphic bundles.

See more: freed-quinn-finite-gauge-group p.5
Convention: the value is `e^{2πi S}` in the circle, for `d + 1 = 3`; the classifying map is simplicial, to the nerve of `Γ`, given by a choice `S` of a point in every fibre, and the fundamental class by a cycle `x` representing it; the value depends on neither choice. -/
noncomputable def closedAction {X : BordismB.ClosedOrientedManifold 3}
    (P : PrincipalBundleB Γ X.carrier) (ω : Γ → Γ → Γ → Circle)
    (_hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p})
    (x : BordismB.FundamentalCycle X) : Circle :=
  P.chainWeight ω S x.chain

end PrincipalBundleB

end FiniteGauge
