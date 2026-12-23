import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Canon.RingTheory.GradedAlgebra.Coalgebra
import Canon.AlgebraicTopology.CharacteristicClass.StiefelWhitney

universe u

open PowerSeries

namespace GradedAlgebra

variable {A R : Type*} [CommRing A] [Ring R] [Algebra A R] (𝒜 : ℕ → Submodule A R)
  [SetLike.GradedMonoid 𝒜]

/-- The ring `Â*` of formal sums `a₀ + a₁ + a₂ + ⋯` with `aᵢ ∈ Aⁱ` of a graded `A`-algebra
`A* = (A⁰, A¹, …)`, multiplied by the Cauchy product `(ab)ₙ = ∑_{i+j=n} aᵢ bⱼ`. It is the
`A`-subalgebra of `R⟦X⟧` of the series `∑ aᵢ Xⁱ` whose `i`-th coefficient lies in `Aⁱ`; the
variable `X` only records degrees. For `A* = H*(B; ℤ/2)` it is Milnor–Stasheff's `H^Π(B; ℤ/2)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §19.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-con-the-ring-of-formal-sums-in-a-graded-a-algebra. -/
def formalSums : Subalgebra A R⟦X⟧ where
  carrier := {f | ∀ n, coeff n f ∈ 𝒜 n}
  mul_mem' {f g} hf hg n := by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have h := SetLike.mul_mem_graded (hf p.1) (hg p.2)
    rwa [Finset.mem_antidiagonal.1 hp] at h
  add_mem' {f g} hf hg n := by
    rw [map_add]
    exact add_mem (hf n) (hg n)
  algebraMap_mem' a n := by
    rw [PowerSeries.algebraMap_apply, coeff_C]
    split_ifs with h
    · subst h
      exact SetLike.algebraMap_mem_graded 𝒜 a
    · exact zero_mem _

/-- The group of elements `a = 1 + a₁ + a₂ + ⋯` of `Â*` (leading term the unit `1 ∈ A⁰`) under the
multiplication of `Â*`: the subgroup of the units of `Â*` whose degree-`0` term is `1`. Every
element of `Â*` with leading term `1` is a unit, so this is the whole set `{1 + a₁ + a₂ + ⋯}`;
multiplicative sequences `K` act on it.
Original citation: Milnor, Stasheff, Characteristic Classes, §19.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-con-the-group-of-elements-1-a-1-a-2-in. -/
def formalSumsPrincipalUnits : Subgroup (formalSums 𝒜)ˣ where
  carrier := {u | constantCoeff ((u : formalSums 𝒜) : R⟦X⟧) = 1}
  mul_mem' {u v} (hu : constantCoeff _ = 1) (hv : constantCoeff _ = 1) := by
    change constantCoeff _ = 1
    simp only [Units.val_mul, Subalgebra.coe_mul, map_mul]
    rw [hu, hv, one_mul]
  one_mem' := by
    change constantCoeff _ = 1
    simp only [Units.val_one, OneMemClass.coe_one, map_one]
  inv_mem' {u} (hu : constantCoeff _ = 1) := by
    have h := congrArg (fun w : (formalSums 𝒜)ˣ => constantCoeff ((w : formalSums 𝒜) : R⟦X⟧))
      (inv_mul_cancel u)
    simp only [Units.val_mul, Subalgebra.coe_mul, map_mul, Units.val_one, OneMemClass.coe_one,
      map_one] at h
    change constantCoeff _ = 1
    rwa [hu, mul_one] at h

end GradedAlgebra
