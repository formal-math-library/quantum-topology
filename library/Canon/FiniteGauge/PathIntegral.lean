/-
The path integral of a bordism between the state spaces of finite gauge theory: the push-pull
map of invariant sections of the line bundles of the two ends.
-/
import Canon.Bordism.FundamentalChain
import Canon.FiniteGauge.BoundaryAction
import Canon.FiniteGauge.InvariantSection
import Canon.FiniteGauge.RelativeBundle
import Canon.FiniteGauge.SurfaceLine

/-!
# The path integral of a bordism

The quantum Chern–Simons theory with a finite gauge group `Γ` at a level given by a `3`-cocycle
`ω` attaches to a closed oriented surface the space of invariant sections of the hermitian line
bundle of `ω` over the groupoid of `Γ`-bundles on the surface (`FiniteGauge.lineBundle`), and
to a bordism `W` from `Y₀` to `Y₁` the linear map `t_* ∘ e^{2πi S_W} ∘ s^*`: a section is
pulled back along the restriction `s` of bundles on `W` to `Y₀`, multiplied by the
exponentiated action, and pushed forward along the restriction `t` to `Y₁`.  The push-forward
is the path integral over the bundles on `W` with a given boundary value: a finite sum over the
isomorphism classes of bundles on `W` with the restriction to `Y₁` held fixed
(`FiniteGauge.RelativeBundle`, for the inclusion of the outgoing end), each counted with the
inverse of the order of its automorphism group.

## Main definitions

* `FiniteGauge.pathIntegral ω hω z v Q`: the value at `Q` of the path integral of the section
  `v` over a bordism.
-/

universe u v

namespace FiniteGauge

open CategoryTheory Simplicial Opposite PrincipalBundleB

variable {Γ : Type v} [Group Γ]

noncomputable section

variable {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
  {y₀ : BordismB.FundamentalCycle Y₀} {y₁ : BordismB.FundamentalCycle Y₁}

/-- The **path integral** `t_* ∘ e^{2πi S_W} ∘ s^*` of a bordism `W` from the closed oriented
surface `Y₀` to the closed oriented surface `Y₁`, in the gauge theory with a finite group `Γ`
and a circle-valued `3`-cocycle `ω`: the push-pull map of the state spaces.
`pathIntegral ω hω z v Q` is the value, at a principal `Γ`-bundle `Q` over `Y₁`, of the image
of the section `v`.

The surfaces are given with cycles `y₀`, `y₁` that represent their fundamental classes
(`BordismB.FundamentalCycle`), which give the hermitian line bundles
`L₀ = lineBundle ω hω y₀` and `L₁ = lineBundle ω hω y₁` over the groupoids of
bundles on `Y₀` and on `Y₁`, `hω` being the cocycle identity of `ω`; `v` is an invariant
section of `L₀`, an element of the state space of `Y₀`; and `z` is a chain that represents the
fundamental class of `W` relative to its boundary, with boundary `y₁ - y₀`
(`BordismB.FundamentalChain`).  The value is the finite sum

`∑ (1 / #Aut (P, θ)) • L₁(θ) (e^{2πi S_W(P)} (v (P|Y₀)))`

over the isomorphism classes of the pairs `(P, θ)` of a principal bundle `P` on `W` and an
identification `θ` of its restriction to `Y₁` with `Q` (`FiniteGauge.RelativeBundle`, for the
inclusion of the outgoing end and `Q`): the
integral of the exponentiated action over the bundles on `W` with boundary value `Q`, for the
measure that gives every class the inverse of the order of its automorphism group.  Here `P|Y₀`
is the restriction of `P` to the incoming end, `v (P|Y₀)` is the value of the section, an
element of the line of `P|Y₀`; `e^{2πi S_W(P)}`, the exponentiated action of `P`, is the action
of the chain of `z` from the line of `P|Y₀` to the line of `P|Y₁`
(`FiniteGauge.PrincipalBundleB.chainAction`); `L₁(θ)` carries the line of `P|Y₁` to the line of
`Q`; and `Aut (P, θ)` is the group of the automorphisms of `P` that induce the identity on `Q`.
So the section is pulled back along the restriction to `Y₀`, multiplied by the action, and
pushed forward along the restriction to `Y₁`.  For the empty surfaces the state spaces are `ℂ`
and the sum is the partition function of the closed manifold `W`.

See more: freed-remarks-chern-simons p.9 ; freed-quinn-finite-gauge-group p.11
Convention: the value at `Q` of the image of `v`, for the lines at fundamental cycles of the ends and the action of a fundamental chain `z` between them; each class enters through a representative; `Γ` is finite, so the classes are finitely many and their automorphism groups finite. -/
def pathIntegral [Finite Γ] (ω : Γ → Γ → Γ → Circle) (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : W.FundamentalChain y₀ y₁)
    (v : {s : ∀ P : PrincipalBundleB Γ Y₀.carrier, (lineBundle ω hω y₀).obj P //
      IsInvariantSection (lineBundle ω hω y₀) s})
    (Q : PrincipalBundleB Γ Y₁.carrier) : (lineBundle ω hω y₁).obj Q :=
  ∑ᶠ c : Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q)),
    (Nat.card (Aut c.out) : ℂ)⁻¹ • (lineBundle ω hω y₁).map c.out.hom.iso.hom
      (c.out.left.of.chainAction ω hω z.toChainBetween (v.1 (c.out.left.of.pullback W.inEnd)))

end

end FiniteGauge
