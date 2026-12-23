/-
Compact simple matrix groups and principal `su(2)` triples in their Lie algebras.
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup
import Canon.Gauge.Connection

/-!
# Compact simple groups and principal triples

The gauge group of the Kapustin–Witten equations is a compact simple Lie group, here a compact
connected group of unitary matrices with simple Lie algebra `𝔤`.  A triple `t₁, t₂, t₃` in `𝔤`
with `[t₁, t₂] = t₃` and its cyclic permutations is the image of a standard basis of `su(2)`;
it is principal when `t₁ + i t₂` is a regular element of the complexification of `𝔤`.

## Main definitions

* `Gauge.IsCompactSimpleUnitaryGroup G`: `G` is a compact simple Lie group of matrices.
* `Gauge.IsPrincipalTriple G t`: `t` is the image of a standard basis of `su(2)` under a
  principal embedding into the Lie algebra of `G`.
-/

open Module
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The group `G` of complex matrices is a **compact simple Lie group**: a closed connected set
of unitary matrices, closed under products, whose Lie algebra `Gauge.lieAlgebra G` is not abelian
and has no ideals other than zero and itself.  For `SU(N)`, `N ≥ 2`, and `SO(3)` this holds.

See more: standard textbooks
Convention: a compact Lie group is given as a closed group of unitary matrices, as every one can be; a simple one is connected with simple Lie algebra, so its centre may be finite. -/
structure IsCompactSimpleUnitaryGroup (G : Submonoid (Matrix n n ℂ)) : Prop where
  /-- The matrices of `G` are unitary. -/
  mem_unitaryGroup : ∀ g ∈ G, g ∈ Matrix.unitaryGroup n ℂ
  /-- `G` is closed, so compact. -/
  isClosed : IsClosed (G : Set (Matrix n n ℂ))
  /-- `G` is connected. -/
  isConnected : IsConnected (G : Set (Matrix n n ℂ))
  /-- The Lie algebra of `G` is not abelian. -/
  exists_mul_ne_mul : ∃ X ∈ lieAlgebra G, ∃ Y ∈ lieAlgebra G, X * Y ≠ Y * X
  /-- The only ideals of the Lie algebra of `G` are zero and the Lie algebra itself. -/
  eq_bot_or_eq_of_ideal : ∀ I : Submodule ℝ (Matrix n n ℂ),
    (I : Set (Matrix n n ℂ)) ⊆ lieAlgebra G →
    (∀ X ∈ lieAlgebra G, ∀ Y ∈ I, X * Y - Y * X ∈ I) →
    I = ⊥ ∨ (I : Set (Matrix n n ℂ)) = lieAlgebra G

/-- The centraliser of the matrix `x` in the complexified Lie algebra of `G`, the complex span
of the Lie algebra. -/
def complexCentralizer (G : Submonoid (Matrix n n ℂ)) (x : Matrix n n ℂ) :
    Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ (lieAlgebra G) ⊓
    LinearMap.ker (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x)

/-- The three matrices `t 0, t 1, t 2` are the images `t₁, t₂, t₃` of a standard basis of `su(2)`
under a **principal embedding** into the Lie algebra of `G`: they lie in it, satisfy
`[t₁, t₂] = t₃` with its cyclic permutations, and the nilpotent element `t₁ + i t₂` is regular:
its centraliser in the complexified Lie algebra has the least dimension of all centralisers
there.

See more: mazzeo-witten-nahm-pole-boundary p.4
See more: mazzeo-witten-nahm-pole-boundary p.2
Convention: regular means least dimension of the centraliser, which is the rank; the complexified Lie algebra is the complex span, as the Lie algebra of a unitary group meets `i` times itself in zero. -/
def IsPrincipalTriple (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ) : Prop :=
  (∀ a, t a ∈ lieAlgebra G) ∧
    (t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧
      t 2 * t 0 - t 0 * t 2 = t 1) ∧
    ∀ x ∈ Submodule.span ℂ (lieAlgebra G),
      finrank ℂ (complexCentralizer G (t 0 + Complex.I • t 1)) ≤
        finrank ℂ (complexCentralizer G x)

end Gauge

end
