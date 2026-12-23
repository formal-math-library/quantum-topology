/-
The double bracket and the self-intersection map of a planar surface.
-/
import Canon.GoldmanTuraev.Expansion.BasedCrossings
import Canon.GoldmanTuraev.Operations

/-!
# Operations of based loops

The crossings of two based loops of a planar surface give the double bracket `κ`, and the
self-crossings of one give the self-intersection map `μ`.

## Main definitions

* `GoldmanTuraev.IsDoubleBracket`: the double bracket `κ`.
* `GoldmanTuraev.IsSelfIntersectionMap`: the self-intersection map `μ`.
-/

open Filter Topology
open scoped unitInterval

noncomputable section

namespace GoldmanTuraev

open PlanarSurface

variable (K : Type*) [Field K] {n : ℕ} {P : PlanarSurface n}

/-- The map `κ` is the **double bracket** of the surface, which measures the intersections of based
loops: on immersed loops `α` at `•` and `β` at `*` that cross transversally it is minus the sum
over the crossings `p` of the local intersection number times
`β_{*p} α_{p•} ν ⊗ ν̄ α_{•p} β_{p*}`.

See more: akkn-goldman-turaev-lie p.21
Convention: `κ` is given on pairs of loops, a basis of `Kπ ⊗ Kπ`; the loop `α` at `•` stands for `ν̄ α ν`. The arc `ν` is short, which does not matter. -/
def IsDoubleBracket (κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (α : Path (P.sidePoint δ) (P.sidePoint δ))
    (β : Path P.basePoint P.basePoint),
    IsImmersedPath α → IsImmersedPath β → MeetTransversally α β →
      κ (element ((P.sideArc δ).symm.trans (α.trans (P.sideArc δ)))) (element β) =
        -∑ᶠ p : {p : I × I // α p.1 = β p.2}, Finsupp.single
          (element ((initialPart β p.1.2).trans
              (((finalPart α p.1.1).cast p.2.symm rfl).trans (P.sideArc δ))),
            element ((P.sideArc δ).symm.trans
              ((initialPart α p.1.1).trans ((finalPart β p.1.2).cast p.2 rfl))))
          (localSign α β p.1.1 p.1.2 : K)

/-- The map `μ` is the **self-intersection map** of the surface with the blackboard framing: on an
immersed path `γ` from `•` to `*` with transverse self-crossings that starts in a fixed direction
into the surface, ends in the opposite one and has rotation number `-1/2` it is minus the sum over
the self-crossings, at the parameters `s < t`, of the local intersection number times
`|γ_{st}| ⊗ ν̄ γ_{0s} γ_{t1}`.

See more: akkn-goldman-turaev-lie p.22
See more: akkn-goldman-turaev-lie p.24
Convention: the path `γ` stands for `ν̄ γ`; the direction is that from `*` to the centre. -/
def IsSelfIntersectionMap (μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ γ : Path (P.sidePoint δ) P.basePoint, IsImmersedPath γ →
    (∃ r : ℝ, 0 < r ∧ velocity γ 0 = r • (P.centre - P.basePoint)) →
    (∃ r : ℝ, 0 < r ∧ velocity γ 1 = -(r • (P.centre - P.basePoint))) →
    rotationNumber (velocity γ) 0 1 = -(1 / 2) →
    IsSelfTransverse γ →
      μ (element ((P.sideArc δ).symm.trans γ)) =
        -∑ᶠ p : {p : I × I // p.1 < p.2 ∧ γ p.1 = γ p.2}, Finsupp.single
          (Goldman.freeClassOf (.mk ((γ.subpath p.1.1 p.1.2).cast rfl p.2.2)),
            element ((P.sideArc δ).symm.trans
              ((initialPart γ p.1.1).trans ((finalPart γ p.1.2).cast p.2.2 rfl))))
          (localSign γ γ p.1.1 p.1.2 : K)

end GoldmanTuraev

end
