import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# The augmentation ideal of a group algebra

For a commutative ring `k` and a group `G`, the augmentation of the group algebra `k[G]` is the
ring map `k[G] → k` that sends every element of `G` to `1`, so that a finite sum `∑ a_g g` goes
to the sum `∑ a_g` of its coefficients. Its kernel is the augmentation ideal. The powers of the
augmentation ideal form a descending filtration of the group algebra, which is the algebraic
counterpart of the filtration by the number of double points in the theory of Vassiliev
invariants of braids.

## Main definition

* `MonoidAlgebra.augmentationIdealB k G`: the augmentation ideal of `k[G]`.
-/

/-- The augmentation ideal of the group algebra `k[G]`: the kernel of the augmentation, the
algebra map `k[G] → k` that sends every element of the group `G` to `1`. Its elements are the
finite sums `∑ a_g g` whose coefficients add up to zero.

See more: cdm-vassiliev-book p.350
Convention: the coefficients lie in an arbitrary commutative ring `k`, where the source takes the integers. -/
noncomputable def MonoidAlgebra.augmentationIdealB (k : Type*) [CommRing k] (G : Type*) [Group G] :
    Ideal (MonoidAlgebra k G) :=
  RingHom.ker (MonoidAlgebra.lift k k G (1 : G →* k))
