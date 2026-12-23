/-
The exponentiated action of a principal bundle over a manifold with boundary, a linear map
between the hermitian lines of the bundle over the two ends.
-/
import Canon.FiniteGauge.ClosedAction
import Canon.FiniteGauge.LineBundle
import Canon.FiniteGauge.PullbackPoints
import Canon.Lemmas.FiniteGauge.LineBundle
import Canon.Triangulation.ChainBetween

/-!
# The action of a bundle over a manifold with boundary

Freed and Quinn's classical action of a principal bundle `P` with a finite structure group over
a compact oriented manifold `X` with boundary is not a number: the exponential
`e^{2πi S_X(P, F)}` of the integral over `X` of the pull-back of the cocycle along a classifying
map `F` changes with `F`, in the way the elements of the line `L_{∂P}` of the restriction of `P`
to the boundary do, and so it is an element `e^{2πi S_X(P)}` of unit norm of that line.  When
the boundary consists of an incoming end `Y₀` and an outgoing end `Y₁`, so that
`∂X = Y₁ ⊔ -Y₀`, an element of the line of the boundary is a linear map from the line of `P`
over `Y₀` to the line of `P` over `Y₁`: the kernel of the push-pull quantization, which glues
by composition.

Here the cocycle is a group `3`-cocycle `ω` with values in the circle, the lines are those
that `ω` attaches to the bundles on surfaces (`FiniteGauge.lineBundle`), a classifying map is a
choice of a point in every fibre, and the manifold enters through a singular chain that runs
from the image of a cycle of `Y₀` to the image of a cycle of `Y₁`, as a chain does that
represents the fundamental class of a bordism.

## Main definitions

* `FiniteGauge.PrincipalBundleB.cycleChainAction P ω hω z`: the action of `P` on the chain `z`,
  a linear map from the line of the pull-back of `P` to `Y₀` to the line of its pull-back to
  `Y₁`, for base cycles of any two spaces.
* `FiniteGauge.PrincipalBundleB.chainAction P ω hω z`: this action for closed oriented surfaces
  `Y₀`, `Y₁` with fundamental cycles.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]
  {Y₀ Y₁ : Type u} [TopologicalSpace Y₀] [TopologicalSpace Y₁] {ι₀ : C(Y₀, X)}
  {ι₁ : C(Y₁, X)} {y₀ : AlgebraicTopology.singularChain Y₀ 2}
  {y₁ : AlgebraicTopology.singularChain Y₁ 2}
  [Fact (AlgebraicTopology.singularChainBoundary Y₀ 2 y₀ = 0)]
  [Fact (AlgebraicTopology.singularChainBoundary Y₁ 2 y₁ = 0)]

open Classical in
/-- The action of a chain on the lines of a bundle at base cycles of any two spaces mapped to
`X`: for a bundle `P` over `X` and a chain `z` with `∂z = ι₁_* y₁ - ι₀_* y₀`, the linear map that
sends an element `l` of the line of `P|Y₀` to the element of the line of `P|Y₁` with the value
`⟨P^*ω(S), z⟩ * l (S|Y₀, y₀)` at `(S|Y₁, y₁)`, when the singular `3`-cycles of the two ends are
boundaries, and `0` otherwise.  For closed oriented surfaces the first case holds, and the map
is `FiniteGauge.PrincipalBundleB.chainAction`. -/
noncomputable def cycleChainAction (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : AlgebraicTopology.ChainBetween
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)) :
    (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) →ₗ[ℂ] (cycleLineBundle ω hω y₁).obj (P.pullback ι₁) :=
  if h : (∀ c : AlgebraicTopology.singularChain Y₀ 3,
        AlgebraicTopology.singularChainBoundary Y₀ 3 c = 0 →
          ∃ b : AlgebraicTopology.singularChain Y₀ 4,
            AlgebraicTopology.singularChainBoundary Y₀ 4 b = c) ∧
      ∀ c : AlgebraicTopology.singularChain Y₁ 3,
        AlgebraicTopology.singularChainBoundary Y₁ 3 c = 0 →
          ∃ b : AlgebraicTopology.singularChain Y₁ 4,
            AlgebraicTopology.singularChainBoundary Y₁ 4 b = c then
    let S : ∀ x, P.proj ⁻¹' {x} := Classical.choice P.nonempty_points
    (((P.pullback ι₁).lineEquiv hω y₁ Fact.out h.2 (P.pullbackPoints ι₁ S)).symm.toLinearMap ∘ₗ
      ((P.chainWeight ω S z.chain : ℂ) •
        ((P.pullback ι₀).lineEquiv hω y₀ Fact.out h.1 (P.pullbackPoints ι₀ S)).toLinearMap) :
      (P.pullback ι₀).line ω y₀ →ₗ[ℂ] (P.pullback ι₁).line ω y₁)
  else 0

/-- The **exponentiated action on a manifold with boundary**: Freed and Quinn's element
`e^{2πi S_X(P)}` of `L_{∂P}`, the integral of the pull-back of the cocycle over the whole
`3`-manifold, for a principal `Γ`-bundle `P` with a `3`-cocycle `ω` and a boundary split into an
incoming surface `Y₀` and an outgoing one `Y₁`, `∂X = Y₁ ⊔ -Y₀`.  The line of `Y₁ ⊔ -Y₀` is the
tensor product of the line of `P|Y₁` and the conjugate of that of `P|Y₀`, that is, the space of
linear maps from the second line to the first, so the element is given as such a map.

Only a chain of the manifold is used, so the element is defined for a principal bundle `P` over
any space `X` to which two closed oriented surfaces are mapped by `ι₀` and `ι₁`, and for a
`3`-chain `z` with `∂z = ι₁_* y₁ - ι₀_* y₀`, where `y₀`, `y₁` are fundamental cycles of the
surfaces; a chain that represents the fundamental class of a bordism relative to its boundary is
one (`BordismB.FundamentalChain`), and all of these give one element.  A classifying map of `P` is
a choice `S` of a point in every fibre; it restricts to one of each of `P|Y₀` and `P|Y₁`.  The
line of the bundle on an end consists of functions of such a choice and of a fundamental cycle
(`FiniteGauge.lineBundle`), the invariant sections over the classifying maps of the end, and the
element takes `ψ₀` to the `ψ₁` with

`ψ₁ (S|Y₁, y₁) = ⟨P^*ω(S), z⟩ * ψ₀ (S|Y₀, y₀)`

for every `S`, the number being the pull-back of the cocycle paired with the chain
(`FiniteGauge.PrincipalBundleB.chainWeight`): the product, over the simplices of `z` with their
coefficients as exponents, of `ω` of the transports along the edges `01`, `12`, `23`.  It is
unitary and turns the sum of composable chains into composition.  For an empty `Y₀`, whose line
is `ℂ`, the map sends a scalar to that multiple of the element.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-quinn-finite-gauge-group p.7
See more: freed-quinn-finite-gauge-group p.14
Convention: the element e^{2πi S_X(P)} of L_∂P of (1.6), not the comparison (1.4); for ∂X = Y₁ ⊔ -Y₀ read in Hom(L_Y₀, L_Y₁); more generally any space X and chain z with ∂z = ι₁_* y₁ - ι₀_* y₀ in place of [X], a bordism giving the source's; d = 2; the default 0 never occurs for closed surfaces. -/
noncomputable abbrev chainAction {X : Type} [TopologicalSpace X]
    {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} {ι₀ : C(Y₀.carrier, X)} {ι₁ : C(Y₁.carrier, X)}
    {y₀ : BordismB.FundamentalCycle Y₀} {y₁ : BordismB.FundamentalCycle Y₁}
    (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : AlgebraicTopology.ChainBetween (y₀.push ι₀) (y₁.push ι₁)) :
    (lineBundle ω hω y₀).obj (P.pullback ι₀) →ₗ[ℂ] (lineBundle ω hω y₁).obj (P.pullback ι₁) :=
  P.cycleChainAction ω hω z

end PrincipalBundleB

end FiniteGauge
