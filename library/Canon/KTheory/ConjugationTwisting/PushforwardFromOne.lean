/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.KTheory.ConjugationTwisting.RepresentationClass
import Canon.KTheory.ThomClass.ThomHomomorphism

/-!
# The push-forward from the identity element of a group

For a compact group `G` acting on itself by conjugation the push-forward along the inclusion of the
identity element takes the twisted `K`-group there to that of `G` in the degree of its dimension.
An isomorphism of the twisting over the multiplication makes the first group the representation
ring.

## Main definitions

* `KTheory.ConjugationTwisting.IsFibrePushforward`: the push-forward of a class at the identity.
* `KTheory.ConjugationTwisting.IsPushforwardFromOne`: that of a representation of the group.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}
  {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}

variable (τ) in
/-- The identifications, along a map `j` of the Lie algebra times `ℝ^d` to `G × ℝ^d`, of the
twisting with its fibre at the identity element. -/
abbrev FibreIso
    (j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)) :
    Type _ :=
  CompactOperatorBundle.Pairing (fibreTwisting τ) (trivialTwisting G (ThomSpace G d) ℂ)
    (τ.pullback (⟨(EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d)
      (Conjugation G)).1.comp j.1, fun g y => congrArg Prod.fst (j.2 g y)⟩ :
        EquivariantMap G (FixedPoint G × ThomSpace G d) (Conjugation G)))
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ :
      EquivariantMap G (FixedPoint G × ThomSpace G d) (FixedPoint G × ThomSpace G d))

/-- The class `x` in degree `-d` is **the push-forward of the class `c` along the inclusion of the
identity element** of a compact group, for the orientation by the spinors `S` of its normal space,
the Lie algebra, times `ℝ^d`.  It is the push-forward `KTheory.KOrientation.pushforward` of the
`K`-orientation of this inclusion by the spinors `S`:
`KTheory.ConjugationTwisting.isFibrePushforward_iff_pushforward`.

The class `c` is pushed along the zero section of a tube: an equivariant open embedding `j` of the
Lie algebra times `ℝ^d` in `G × ℝ^d` of the form `(A, t) ↦ (exp (f(A) • A), t)` with `f` continuous
and positive.  The twisting along `j` is identified with its fibre at the identity by a `κ` that is
the identity over the origin.  All `j` are isotopic and `κ` is unique up to homotopy, so there is at
most one `x` (`KTheory.ConjugationTwisting.IsFibrePushforward.unique`); it exists if the twisting is
trivial near `1` (`KTheory.ConjugationTwisting.IsFrameSection.existsUnique_isFibrePushforward`).

See more: standard textbooks
Convention: spinors `S` of the normal space `𝔤 × ℝ^d` orient the inclusion, so that no twisting of the normal bundle appears; they exist only for `d` of the parity of `dim G`, so `-d` is the degree `dim G`, as `K`-theory has period two; `x` does not depend on `j` and `κ`. -/
def IsFibrePushforward [CompactSpace G] (S : SpinorModule G (ThomSpace G d) thomForm)
    (c : (fibreTwisting τ).twistedK) (x : τ.TwistedKDegree d) : Prop :=
  ∃ (j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d))
    (hj : IsOpenEmbedding j.1) (κ : FibreIso τ j),
    (∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
      toMatrix G (j.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out)) ∧
    (∀ p r, r.1 = 0 → ∃ w : unitary (H →L[ℂ] H), (∀ v, (w : H →L[ℂ] H) (κ.tensor v 1) = v) ∧
      (κ.frame p r).1.2 = τ.act p.1.2 w) ∧
    τ.tubularPushforward (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d)
      (Conjugation G)) j hj κ S c = x

/-- The class `x` in degree `-d` is **the push-forward of the representation `V`** of a compact
group along the inclusion of its identity element.  On a simply connected group, for a level that is
nowhere zero, each continuous `V` has exactly one:
`KTheory.ConjugationTwisting.existsUnique_isPushforwardFromOne`, for simple factors adapted to the
group; there always are such: `KTheory.ConjugationTwisting.exists_isFactorDecomposition`.  The
push-forward is additive in `V`
(`KTheory.ConjugationTwisting.IsPushforwardFromOne.exists_representationRing`) and takes tensor
products to Pontryagin products
(`KTheory.ConjugationTwisting.isPontryaginProduct_of_isPushforwardFromOne`).

Convention: `μ` makes the twisted `K`-group of the identity element the representation ring `R(G)`; the spinors `S` of the normal space `𝔤 × ℝ^d` orient the inclusion, so that no twisting of the normal bundle appears; they exist only for `d` of the parity of `dim G`, so `-d` is the degree `dim G`, as `K`-theory has period two; `x` does not depend on the tube.

The isomorphism `μ` over the multiplication trivialises the twisting at the identity.  The product
of a frame `p` there with itself is `p w` for a unitary `w`, so that `w (v ⊗ v')` is a product on
`H`, and each `g` moves `p` by exactly one unitary that respects it; the pairs `s g` of `g` and this
unitary split the extension of `G` that the twisting defines at `p`.  Through `s` the representation
`V` is a twisted representation `W`, with a class `c` at the identity, and `x` is the push-forward
of `c`.

This is the map `t_*` of Freed, Hopkins and Teleman (3.31) for a disc, whose flat connections are
the point `1`.  There the isomorphism of twistings (3.30) and the orientation come from a universal
orientation; here `μ` trivialises the twisting at `1`, and `S` is any.  On a group without
non-trivial continuous characters, such as a simply connected one, nothing depends on `μ`:
`KTheory.ConjugationTwisting.isPushforwardFromOne_iff`.

See more: standard textbooks -/
def IsPushforwardFromOne [CompactSpace G] (μ : MultiplicationIso τ) (S : SpinOrientation G d)
    {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (x : τ.TwistedKDegree d) : Prop :=
  ∃ (p : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))) (w : unitary (H →L[ℂ] H))
    (s : G →ₜ* (fibreTwisting τ).FrameExtension p)
    (W : (fibreTwisting τ).FrameExtension p →* Matrix (Fin k) (Fin k) ℂ)
    (c : (fibreTwisting τ).twistedK),
    μ.frame p.1.2 p.1.2 = τ.act p.1.2 w ∧
    (∀ g, (fibreTwisting τ).frameHom p (s g) = g) ∧
    (∀ g v v', (fibreTwisting τ).frameRep p (s g) (w.1 (μ.tensor v v')) =
      w.1 (μ.tensor ((fibreTwisting τ).frameRep p (s g) v)
        ((fibreTwisting τ).frameRep p (s g) v'))) ∧
    (∀ g, W (s g) = V g) ∧ (fibreTwisting τ).IsRepresentationClass p W c ∧
    IsFibrePushforward S.lie c x

end KTheory.ConjugationTwisting
