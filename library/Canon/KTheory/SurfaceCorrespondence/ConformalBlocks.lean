/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BasicLineBundle
import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lie.CompactForm
import Canon.Lie.Complexification

/-!
# The dimension of the space of conformal blocks

With a complex structure a closed surface is a complex curve `X`, and flat connections of a compact
simply connected group `G` on it are bundles of the complexified group `G_ℂ`.  The stack of all
`G_ℂ`-bundles on `X` has a basic line bundle `O(1)`, with the powers `O(h)`.  The sections of `O(h)`
are the conformal blocks of level `h`.  The dimension of their space depends on the genus alone; it
is the index of `O(h)`, and the value on the surface of the field theory of Freed, Hopkins and
Teleman.

## Main definitions

* `KTheory.ConjugationTwisting.conformalBlockDim hG X h`: this dimension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

/-- The sections of `O(h)` form a space of the finite dimension `m`, for some complexification
`Spec A` of the group `G` and some basic line bundle `ℒ = O(1)` on the stack of its bundles on the
curve `X`. -/
def HasConformalBlocks (G : Type*) [Group G] [TopologicalSpace G]
    (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom] (h m : ℕ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℂ A) (ι : G →* WithConv (A →ₐ[ℂ] ℂ))
    (β : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ A))
    (ℒ : StackModule
      (Bun.toBase (C := X) (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))),
    HopfAlgebra.IsComplexification ι ∧ Bun.IsBasicLineBundle X β ℒ ∧
      Module.Finite Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections ∧
      Module.finrank Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections = m

open Classical in
/-- **The dimension of the space of conformal blocks**, the space `H⁰(O(h))` of the sections of the
line bundle `O(h)` for a level `h ≥ 0`, a simply connected compact group `G` with a simple Lie
algebra and a closed surface with a complex structure, the curve `X`.  The line bundle `O(h)` is the
`h`-th power of the basic line bundle on the stack of `G_ℂ`-bundles on `X`.  Where it comes from a
line bundle on the moduli space of semistable bundles, this one has the same number of independent
sections (`KTheory.ConjugationTwisting.finrank_moduliSpace_eq_conformalBlockDim`).  By Theorem 2.9
of the source the dimension is also the index of `O(h)`.  The source speaks of other compact groups
too, which are left out here.

See more: teleman-five-lectures-tft p.9
Convention: `O(h)` is taken on the stack of all `G_ℂ`-bundles on `X`, where it has the same sections as on the moduli space.  Every complexification `G_ℂ` of `G` and every basic line bundle `O(1)` give the same dimension, for all `G` and `X` as above, so the value 0 of the other case is not used. -/
def conformalBlockDim {n L : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
    {φ : L →ₗ[ℂ] Matrix n n ℂ} (_hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
      (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom] (h : ℕ) : ℕ :=
  if H : ∃! m, HasConformalBlocks G X h m then H.choose else 0

end KTheory.ConjugationTwisting

end
