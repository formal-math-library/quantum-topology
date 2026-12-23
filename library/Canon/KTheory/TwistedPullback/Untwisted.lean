/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistingPower.Exterior
import Canon.Lemmas.KTheory.UnitalSections

/-!
# Untwisted classes of representations

The trivial bundle of algebras `X × ℂ` is a twisting of the equivariant `K`-theory of `X` whose
twisted groups are the untwisted ones.  A representation `V` of the group has a class there, that of
the trivial bundle `X × V`; for a point these classes are those of the representation ring.

## Main definitions

* `Supplements.untwisted G X`: the trivial twisting of `X`.
* `Supplements.representationClass X V`: the class of the trivial bundle `X × V`.
-/

noncomputable section

namespace Supplements

open KTheory

variable (G : Type) [Group G] [TopologicalSpace G] (X : Type) [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- The **trivial twisting** of the `G`-equivariant `K`-theory of a space `X`: the trivial bundle of
algebras `X × ℂ`, on which the group acts through `X` alone.

See more: standard textbooks
See more: fht-consistent-orientation-moduli p.8
Convention: the product bundle `X × ℂ` itself, ungraded; the bundles Morita equivalent to it, which the source also calls trivial, are not identified with it. -/
def untwisted : Twisting G X :=
  ⟨ℂ, _, trivialTwisting G X ℂ⟩

variable {G} [CompactSpace X] {k : ℕ} (V : G →ₜ* Matrix (Fin k) (Fin k) ℂ)

/-- The sections of the trivial bundle `X × V`: the image of the diagonal matrix with entries the
constant function `1`, on which the group acts through `V`. -/
def trivialBundle : EquivariantIdempotent ((untwisted G X).bundle.suspension 0).action where
  rank := k
  rep := V
  continuous_rep := V.continuous_toFun
  matrix := Matrix.diagonal fun _ =>
    Unitization.inr ⟨1, ((trivialTwisting G X ℂ).suspension 0).isSection_one⟩
  isIdempotentElem := by
    rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal, ← Unitization.inr_mul]
    exact congrArg (fun a => Matrix.diagonal fun _ => Unitization.inr a)
      (Subtype.ext (funext fun _ => mul_one _))
  equivariant g := by
    ext1 i j
    rw [Matrix.diagonal_map (map_zero _), Matrix.mul_diagonal, Matrix.diagonal_mul,
      CompactOperatorBundle.action_inr]
    exact Algebra.commutes (V g i j) _

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The **class of a representation** `V` of a compact group `G` in the equivariant `K`-theory of a
compact space `X`: the class of the trivial bundle `X × V`.  For a point it is the class `[V]` in
the representation ring `R(G)`.

See more: segal-equivariant-k-theory p.5 -/
def representationClass : (untwisted G X).bundle.TwistedKDegree 0 :=
  ⟨equivariantK0.of (trivialBundle X V), (equivariantK0.map_of _ _ _).trans
    (equivariantK0.of_eq_zero_of_matrix_eq_zero _
      ((Matrix.diagonal_map (map_zero (Unitization.fstHom ℂ _))).trans Matrix.diagonal_zero))⟩

end Supplements

end
