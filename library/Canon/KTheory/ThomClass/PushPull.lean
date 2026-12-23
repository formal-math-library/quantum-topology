/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.Pushforward

/-!
# Pull-back and push-forward along a correspondence

A correspondence `Z ← X → Y` of spaces with actions of compact groups takes twisted classes on `Z`
to twisted classes on `Y` when its second map is `K`-oriented: they are pulled back along the first
map and pushed forward along the second, once the two twistings that `X` receives from `Z` and from
`Y` have been identified.

## Main definitions

* `KTheory.KOrientation.Identification O h σ τ`: identifications of the two twistings.
* `KTheory.KOrientation.pushPull O h θ`: the map `f_* ∘ h^*`.
-/

noncomputable section

namespace KTheory.KOrientation

open CompactOperatorBundle

variable {G K X Y Z H₁ H₂ P₁ P₂ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [MulAction K Z] [ContinuousSMul K Z]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction K P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b)
  {φ : G →ₜ* K} (h : EquivariantMap G X (Along φ Z))

/-- An **identification of the twistings** `h^* σ` and `f^* τ` of `X`, for a correspondence
`Z ← X → Y` with the maps `h` and `f`, a twisting `σ` of `Z` and a twisting `τ` of `Y`: a Morita
equivalence of the two on the tubular neighbourhood in which the push-forward along `f` takes place.
For every `K`-orientation of `f`, whatever its tubular neighbourhood, there is one exactly when the
pull-backs `h^* σ` and `f^* τ` are Morita equivalent over `X` itself
(`KTheory.KOrientation.nonempty_identification_iff`). The push-forward depends on an identification
only through its restriction to `X`: `KTheory.KOrientation.existsUnique_pushforward`.

See more: standard textbooks
Convention: Morita equivalence is the notion of equivalence for bundles of algebras; up to isomorphism, an identification on the tubular neighbourhood is one over `X`, its deformation retract. It is asked on the tubular neighbourhood, where the push-forward uses it. -/
def Identification (σ : CompactOperatorBundle K Z H₁ P₁) (τ : CompactOperatorBundle G Y H₂ P₂) :
    Type _ :=
  MoritaEquivalence (((σ.along φ).pullback h).pullback (O.normal.toBase a))
    (τ.pullback O.tubeToBase)

/-- **Pull-back followed by push-forward** along a correspondence `Z ← X → Y` with the maps `h` and
`f`, of which `f` is `K`-oriented: the map `f_* ∘ h^*` from the twisted `K`-theory of `Z` in degree
`-a` to that of `Y` in degree `-b`.  Every Morita equivalence of the twistings `h^*σ` and `f^*τ`
over `X` gives exactly one such map (`KTheory.KOrientation.existsUnique_pushPull`).

See more: fht-consistent-orientation-moduli p.5
Convention: `h` may go to a quotient by another group, along a homomorphism `φ`; the `K`-orientation of `f` and the identification `θ` of the twistings of `X` are arguments and may be any, where the source takes those of an orientation consistent under gluing. -/
def pushPull {σ : CompactOperatorBundle K Z H₁ P₁} {τ : CompactOperatorBundle G Y H₂ P₂}
    (θ : O.Identification h σ τ) : σ.TwistedKDegree a →+ τ.TwistedKDegree b :=
  (O.pushforward ((σ.along φ).pullback h) τ θ).comp (σ.pullbackClass φ h a)

end KTheory.KOrientation
