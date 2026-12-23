/-
The gradings of Khovanov's universal rank two Frobenius system.
-/
import Canon.Khovanov.RankTwoFrobenius
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The gradings of the universal rank two system

The ground ring `ℤ[h, t]` of the universal rank two Frobenius system is graded by `deg h = 2` and
`deg t = 4`, and its algebra `A` by moreover `deg X = 2`.

## Main definitions

* `KhovanovB.universalGrading`: the grading of `ℤ[h, t]`.
* `KhovanovB.universalAlgebraGrading`: the grading of `A`.
-/

namespace KhovanovB

/-- The grading of the ground ring `ℤ[h, t]` of the universal rank two system in which `h` has
degree `2` and `t` degree `4`: the part of degree `n` is spanned by the monomials `h ^ a * t ^ b`
with `2 a + 4 b = n`.

See more: khovanov-link-homology-frobenius p.4
Convention: the degrees are integers; those below zero and the odd ones have zero parts. -/
noncomputable def universalGrading : ℤ → Submodule ℤ (MvPolynomial (Fin 2) ℤ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℤ ![(2 : ℤ), 4]

/-- The parts of `universalGrading` make `ℤ[h, t]` a graded algebra over `ℤ`. -/
noncomputable instance universalGrading.gradedAlgebra : GradedAlgebra universalGrading :=
  MvPolynomial.weightedGradedAlgebra ℤ _

/-- The grading of the algebra `A = R[X]/(X² - hX - t)` of the universal rank two system,
`R = ℤ[h, t]`, in which moreover `X` has degree `2`: an element `r + s X` is homogeneous of
degree `n` when `r` has degree `n` and `s` degree `n - 2`.

See more: khovanov-link-homology-frobenius p.4
Convention: `X` has degree `2`, as for the system `F₄` on the same page; `A` is `QuadraticAlgebra R universalT universalH` with `X = ω`. -/
noncomputable def universalAlgebraGrading (n : ℤ) :
    Submodule ℤ (QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH) where
  carrier := {a | a.re ∈ universalGrading n ∧ a.im ∈ universalGrading (n - 2)}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' k _ ha := ⟨Submodule.smul_mem _ k ha.1, Submodule.smul_mem _ k ha.2⟩

end KhovanovB
