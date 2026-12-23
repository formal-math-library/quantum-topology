/-
The Khovanov chain complex of an oriented link diagram over a graded ring.
-/
import Canon.Lemmas.Khovanov.GradedComplex
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The Khovanov chain complex over a graded ring

Khovanov's algebra `A` over a commutative graded ring `R` is free on `1`, of degree `1`, and
`X`, of degree `-1`, with `X² = 0` and the comultiplication `Δ 1 = 1 ⊗ X + X ⊗ 1`,
`Δ X = X ⊗ X`.  A diagram gives a cube of graded `R`-modules, a tensor power of `A` for each
way of smoothing all the crossings, and the cube gives a complex of graded `R`-modules whose
differential keeps the grading.  Moving this complex in both gradings, by numbers read off the
signs of the crossings, gives the normalized complex, whose homology is the invariant of the
link.

This file builds the complex over any commutative graded ring.  Over a ring that lies in degree
zero it is the Khovanov complex with coefficients in that ring, with its quantum grading.

## Main definitions

* `KhovanovB.gradedComplex.shifted 𝒜 D a b`: the complex `C(D)[a]{b}`, the unnormalized
  complex `C(D)` for `a = b = 0`.
* `KhovanovB.gradedComplex 𝒜 D o`: the normalized complex
  `C̄(D) = C(D)[x(D)]{2x(D) - y(D)}` of the diagram `D` with the orientation `o`.
-/

namespace KhovanovB

open Diagram

universe u w

variable {R : Type u} [CommRing R] {σ : Type w} [SetLike σ R] [AddSubgroupClass σ R]

/-- The complex `C(D)[a]{b}` of graded modules over the graded ring `R`, for the link diagram
`D` and integers `a` and `b`; for `a = b = 0` it is the unnormalized Khovanov complex `C(D)`.
The module in place `i` is free on the enhanced states of `D` of height `i + a`, the smoothings
with the 1-smoothing at `i + a` crossings in which each circle carries `1` or `X`; the generator
of an enhanced state `x` has the degree of `x`, the number of circles with `1` minus the number
with `X` plus the height, lowered by `b`.  The differential sends the generator of `x` to the
sum of the generators of the `y` with the coefficients `differentialCoeff D y x`: the signed sum
over the edges of the cube of the maps that multiply the labels of two circles that merge and
apply `Δ` to the label of a circle that splits.  It keeps the grading and squares to zero. -/
noncomputable def gradedComplex.shifted (𝒜 : ℤ → σ) [GradedRing 𝒜] (D : PD) (a b : ℤ) :
    CochainComplex (GradedModuleCatB 𝒜) ℤ :=
  CochainComplex.of
    (fun i => GradedModuleCatB.free 𝒜
      fun x : {x : EnhancedState D // x.height = i + a} => x.1.qDegree - b)
    (fun i => GradedModuleCatB.ofLinearMap
      (Matrix.vecMulLinear (Matrix.of fun (x : {x : EnhancedState D // x.height = i + a})
        (y : {y : EnhancedState D // y.height = i + 1 + a}) =>
          ((differentialCoeff D y.1 x.1 : ℤ) : R)))
      fun _ _ hf => GradedModuleCatB.vecMul_mem_freeDeg 𝒜 _ _ (fun x y => by
        rw [sub_sub_sub_cancel_right]
        exact intCast_differentialCoeff_mem 𝒜 D.isPlanar x.1 y.1) hf)
    fun i => GradedModuleCatB.hom_ext_apply fun f =>
      vecMul_vecMul_differentialCoeff D.isPlanar (by ring) f

/-- The Khovanov chain complex of the link diagram `D` with the orientation `o`, over the
commutative graded ring `R`: the normalized complex `C̄(D) = C(D)[x(D)]{2x(D) - y(D)}`, a
complex of graded `R`-modules whose differential keeps the grading.  Here `C(D)` is the
unnormalized complex, the complex of the cube of smoothings of `D` built from Khovanov's
algebra `A`, free over `R` on `1` and `X` with `X² = 0` and `Δ 1 = 1 ⊗ X + X ⊗ 1`; it is
`gradedComplex.shifted 𝒜 D 0 0` and does not see the orientation.  The number `x(D)` counts
the negative crossings and `y(D)` the positive ones, `[s]` moves a complex `s` places to the
left and `{k}` lowers the degree of every term by `k`.  So the module in place `i` is free on
the enhanced states with the 1-smoothing at `i + x(D)` crossings, and the generator of an
enhanced state has its degree in `C(D)` raised by `y(D) - 2x(D)`.

See more: lawson-lipshitz-sarkar-burnside p.8
See more: ozsvath-szabo-branched-double-covers p.30
Convention: this is the normalized complex of (2); the complex of (1) is its helper `shifted` at `a = b = 0`. The ground ring is any commutative graded ring, and the cube is built from Khovanov's algebra with `X² = 0` and `Δ 1 = 1 ⊗ X + X ⊗ 1`; moving a complex by `s` places changes no sign. -/
noncomputable def gradedComplex (𝒜 : ℤ → σ) [GradedRing 𝒜] (D : PD) (o : D.Orientation) :
    CochainComplex (GradedModuleCatB 𝒜) ℤ :=
  gradedComplex.shifted 𝒜 D
    (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card
    (2 * (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card -
      (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card)

end KhovanovB
