/-
The graded Lie ring of the Y-filtration of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YFiltration
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Lie.Basic

/-!
# The graded Lie ring of homology cylinders

The homology cylinders over a surface form a monoid `C`, filtered by the sets `C[k]` of those that
are `Y_k`-equivalent to the product.  The quotients `C[k]/Y_{k+1}` are abelian groups, and the
commutators in the groups `C/Y_l` make their sum a graded Lie ring.

## Main definition

* `FurtherTheorems.IsCylinderLieRing cl`: the target of the classes `cl` is this Lie ring.
-/

namespace FurtherTheorems

open FiniteTypeFoundations.CylinderLie

/-- For relations `r k` on a monoid let `C k` be the set of the `x` with `r k x 1`.  The Lie ring
`L` is the direct sum of the groups `C k` modulo `r (k + 1)`, and `cl k x` is the class of
`x ∈ C k`: the classes of `x` and `y` add up to that of `z` exactly if `x y` and `z` are
equivalent.  The bracket of the classes of `x ∈ C i` and `y ∈ C j` is that of their commutator
`c = x y x⁻¹ y⁻¹`. -/
def IsGradedLieRing {M L : Type*} [Monoid M] [LieRing L] (r : ℕ → M → M → Prop)
    (cl : ∀ k : ℕ+, {x // r k x 1} → L) : Prop :=
  (∀ (k : ℕ+) (x y z : {x // r k x 1}), cl k x + cl k y = cl k z ↔ r (k + 1) (x * y) z) ∧
  (∃ A : ℕ+ → AddSubgroup L, (∀ k, (A k : Set L) = Set.range (cl k)) ∧ DirectSum.IsInternal A) ∧
  ∀ (i j : ℕ+) (x : {x // r i x 1}) (y : {y // r j y 1}), ∃ c : {c // r (i + j : ℕ+) c 1},
    r (i + j + 1) (c * (y * x)) (x * y) ∧ ⁅cl i x, cl j y⁆ = cl (i + j) c

/-- The Lie ring `L` is the graded Lie ring `Gr^Y C` of the homology cylinders over `F_g`: the
direct sum of the abelian groups `C[k]/Y_{k+1}`, `k ≥ 1`, with the bracket that the commutators of
cylinders induce.  That it is this ring, up to an isomorphism that preserves the classes, is
`FurtherTheorems.isCylinderLieRing_iff_exists_lieEquiv`.  Here `cl k x` is the class of `x ∈ C[k]`.

See more: habiro-claspers p.79 ; habiro-claspers p.78 ; chm-functorial-lmo-invariant p.47
Convention: over the integers and a direct sum, as in Habiro; the later paper tensors this ring with `ℚ`, which its theorem here does too. A predicate on `L` with the classes, which it determines up to a unique isomorphism. That `L` exists is part of the theorem on the rational Lie algebra. -/
def IsCylinderLieRing {g : ℕ} {L : Type*} [LieRing L] (cl : ∀ k : ℕ+, yTerm g k → L) : Prop :=
  IsGradedLieRing (YEquivalent (g := g)) cl

end FurtherTheorems
