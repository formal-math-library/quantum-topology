/-
The product of two invariant sections of the line bundles of a cocycle over the bundles on two
surfaces, an invariant section over the bundles on their disjoint union.
-/
import Canon.FiniteGauge.LineBundle
import Canon.FiniteGauge.PullbackPoints
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# The product of sections over a disjoint union

A principal bundle over a disjoint union `Y ⊔ Y'` of two surfaces restricts to a bundle over
`Y` and a bundle over `Y'`, and a choice of a point in every fibre restricts with it.  For the
hermitian line bundles of a group `3`-cocycle over the bundles on the three surfaces
(`FiniteGauge.lineBundle`), an invariant section over the bundles on `Y ⊔ Y'` is the product of
an invariant section over the bundles on `Y` and one over the bundles on `Y'` when its values
are the products of the values of the two at the restrictions.  In the field theory of a
finite gauge group the state space of a surface is the space of the invariant sections, the
state space of a disjoint union is the tensor product of the state spaces of the two surfaces,
and the product of two sections is the state that a pure tensor names.

## Main definitions

* `FiniteGauge.IsTensorSection ω hω v v' v''`: the invariant section `v''` over the bundles on
  `Y ⊔ Y'` is the product of the invariant sections `v` over the bundles on `Y` and `v'` over
  the bundles on `Y'`.
-/

universe v

namespace FiniteGauge

open CategoryTheory Simplicial Opposite BordismB

variable {Γ : Type v} [Group Γ] {Y Y' : ClosedOrientedManifold 2}

/-- The invariant section `v''` of the line bundle over the principal bundles on the disjoint
union `Y ⊔ Y'` of two closed oriented surfaces is the **product of the invariant sections** `v`,
over the bundles on `Y`, and `v'`, over the bundles on `Y'`: for every principal bundle `Q` over
`Y ⊔ Y'` and every choice `S` of a point in every fibre of `Q`, the value of `v''` at `Q`, at
`S` and at the sum of the two fundamental cycles is the product of the value of `v` at the
restriction of `Q` to `Y` and the value of `v'` at the restriction of `Q` to `Y'`, at the
choices of points that `S` induces and at the two cycles.

The line bundles are those of the `3`-cocycle `ω` for fundamental cycles `y` of `Y`, `y'` of `Y'`
and `y''` of `Y ⊔ Y'` (`FiniteGauge.lineBundle`); the three arguments are invariant sections,
elements of Mathlib's submodule of sections of the line bundle: the states of the field theory
of a finite gauge group.  The sum of the images of `y` and `y'` represents the fundamental class
of `Y ⊔ Y'`, so it is one of the cycles at which `v''` is defined.  Two invariant sections have
at most one product, and exactly one when `Γ` is finite; it is linear in each of the two, and it
is the state that a pure tensor names in the field theory.

See more: standard textbooks
Convention: values are taken at a choice of a point in every fibre and at the choices it induces on the restrictions, the pull-backs along the inclusions of `Y` and `Y'`; the base cycles are fundamental cycles of closed oriented surfaces, so the sum of the images of `y` and `y'` is homologous to `y''`. -/
def IsTensorSection (ω : Γ → Γ → Γ → Circle) (hω : groupCohomology.IsMulCocycle₃B ω)
    {y : FundamentalCycle Y} {y' : FundamentalCycle Y'} {y'' : FundamentalCycle (Y.sum Y')}
    (v : ModuleCat.sectionsSubmodule (lineBundle ω hω y ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (v' : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y' ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (v'' : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y'' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) : Prop :=
  ∃ h : Finsupp.mapDomain
        ((TopCat.toSSet.map (TopCat.ofHom
          (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier)))).app (op ⦋2⦌)) y.chain +
      Finsupp.mapDomain
        ((TopCat.toSSet.map (TopCat.ofHom
          (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier)))).app (op ⦋2⦌)) y'.chain ∈
      AlgebraicTopology.homologousChains y''.chain,
    ∀ (Q : PrincipalBundleB Γ (Y.sum Y').carrier) (S : ∀ x, Q.proj ⁻¹' {x}),
      (v''.1 Q : Q.line ω y''.chain).1 S ⟨_, h⟩ =
        (v.1 (Q.pullback ⟨Sum.inl, continuous_inl⟩) :
            (Q.pullback (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier))).line ω
              y.chain).1
            (Q.pullbackPoints ⟨Sum.inl, continuous_inl⟩ S)
            (AlgebraicTopology.homologousChains.base y.chain) *
          (v'.1 (Q.pullback ⟨Sum.inr, continuous_inr⟩) :
            (Q.pullback (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier))).line ω
              y'.chain).1
            (Q.pullbackPoints ⟨Sum.inr, continuous_inr⟩ S)
            (AlgebraicTopology.homologousChains.base y'.chain)

end FiniteGauge
