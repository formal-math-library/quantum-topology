/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.FixedFrame

/-!
# The class of a twisted representation at a point

Over a point a twisting of the `K`-theory of a group `G` is a projective representation, and the
twisted group is that of the twisted representations of `G`: the representations of the extension
of `G` by the scalars that the projective representation gives, on which the scalars act as scalars.

## Main definitions

* `KTheory.CompactOperatorBundle.IsRepresentationClass`: the class of a twisted representation.
-/

noncomputable section

namespace KTheory

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q]

/-- For a twisting `σ` of a point and a frame `p`, `c` is **the class of the twisted representation
`V`** of the compact group `G` in the twisted group `K_G^σ` of the point.

Here `V` represents the extension of `G` by the pairs `(g, u)` of an element `g` of `G` and a
unitary operator `u` of `H` with `g p = p u`, and `c` is the class of an idempotent matrix `e` of
compact operators whose image in `H^N`, with `(g, u)` acting as `ρ(g) ⊗ u`, is isomorphic to `V`.

See more: segal-equivariant-k-theory p.5
See more: schwede-global-homotopy-theory p.665
See more: standard textbooks
Convention: without a twisting, `H = ℂ`, the extension is `G × U(1)`, a representation of it on which `U(1)` acts as scalars is one of `G`, and `c` its class in `K_G` of the point, the representation ring; with one, scalars `u` act on `V` as scalars, as they do on the image. -/
def CompactOperatorBundle.IsRepresentationClass [Unique Y] (σ : CompactOperatorBundle G Y H Q)
    (p : Q) {k : ℕ} (V : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ) (c : σ.twistedK) : Prop :=
  ∃ (e : EquivariantIdempotent σ.action) (T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)),
    (∀ i j, (e.matrix i j).fst = 0) ∧
    c.1 = equivariantK0.of e ∧
    Function.Injective T ∧
    Set.range T = Set.range (fun (x : Fin e.rank → H) i => ∑ j, (e.matrix i j).snd.1 p (x j)) ∧
    ∀ z v i, T ((V z).mulVec v) i = ∑ j, e.rep (σ.frameHom p z) i j • σ.frameRep p z (T v j)

end KTheory
