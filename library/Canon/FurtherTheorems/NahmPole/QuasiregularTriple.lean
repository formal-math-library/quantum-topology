/-
Compact groups of matrices and quasiregular `su(2)` triples in their Lie algebras.
-/
import Canon.Gauge.Connection
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Quasiregular triples

A triple `t₁, t₂, t₃` in the Lie algebra of a compact group with `[t₁, t₂] = t₃` and its cyclic
permutations is the image of a standard basis of `su(2)`.  It is quasiregular when the trivial
representation of `su(2)` does not occur in the Lie algebra.

## Main definitions

* `FurtherTheorems.NahmPole.IsCompactUnitaryGroup G`: `G` is a compact Lie group of matrices.
* `FurtherTheorems.NahmPole.IsQuasiregularTriple G t`: `t` is quasiregular.
* `FurtherTheorems.NahmPole.commutant G t`: the commutant of `t` in `G`.
-/

open scoped Matrix.Norms.Frobenius

namespace FurtherTheorems.NahmPole

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The group `G` of complex matrices is a **compact Lie group**: a closed set of unitary matrices
that contains `1` and is closed under products.

See more: standard textbooks
Convention: a compact Lie group is given as a closed group of unitary matrices, as every one can be; inverses lie in `G`, being limits of powers. -/
structure IsCompactUnitaryGroup (G : Submonoid (Matrix n n ℂ)) : Prop where
  /-- The matrices of `G` are unitary. -/
  mem_unitaryGroup : ∀ g ∈ G, g ∈ Matrix.unitaryGroup n ℂ
  /-- `G` is closed, so compact. -/
  isClosed : IsClosed (G : Set (Matrix n n ℂ))

/-- The matrices `t 0, t 1, t 2` are the images `t₁, t₂, t₃` of a standard basis of `su(2)` under a
**quasiregular** homomorphism into the Lie algebra of `G`: they lie in it, satisfy `[t₁, t₂] = t₃`
with its cyclic permutations, and spin zero does not occur in the Lie algebra: its only element
that commutes with all three is zero.

See more: mazzeo-witten-nahm-pole-boundary p.32 -/
def IsQuasiregularTriple (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ) : Prop :=
  (∀ a, t a ∈ Gauge.lieAlgebra G) ∧
    (t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧
      t 2 * t 0 - t 0 * t 2 = t 1) ∧
    ∀ X ∈ Gauge.lieAlgebra G, (∀ a, t a * X = X * t a) → X = 0

/-- The **commutant** in `G` of the homomorphism from `su(2)` to its Lie algebra that takes a
standard basis to `t 0, t 1, t 2`: the group of the elements of `G` that commute with these.

See more: mazzeo-witten-nahm-pole-boundary p.35 -/
def commutant (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ) :
    Submonoid (Matrix n n ℂ) :=
  G ⊓ Submonoid.centralizer (Set.range t)

end FurtherTheorems.NahmPole
