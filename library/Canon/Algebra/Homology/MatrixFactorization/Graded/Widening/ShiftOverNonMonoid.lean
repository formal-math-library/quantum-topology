import Canon.Algebra.Homology.MatrixFactorization.Graded

namespace ShiftWidth

open CategoryTheory GradedMatrixFactorization

/-- The constant family `n ↦ 2ℤ` of ideals of `ℤ`: a `ℤ`-indexed family of subgroups that is no
grading of `ℤ` (it misses `1`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
def evenFamily : ℤ → Ideal ℤ := fun _ => Ideal.span {2}

/-- A factorization of `6` over `ℤ`, built explicitly: `M⁰ = M¹ = ℤ` on one basis vector each, both of
degree `0`, `d₀ = 2·`, `d₁ = 3·`, homogeneous of degree `1` for the family `n ↦ 2ℤ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
noncomputable def evenFactorization : GradedMatrixFactorization.{0} evenFamily 1 (6 : ℤ) :=
  ⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, LinearMap.mulLeft ℤ 2, LinearMap.mulLeft ℤ 3,
    LinearMap.ext fun x => show (3 : ℤ) * (2 * x) = 6 * x by ring,
    LinearMap.ext fun x => show (2 : ℤ) * (3 * x) = 6 * x by ring⟩,
    PUnit, PUnit, Module.Basis.singleton PUnit ℤ, Module.Basis.singleton PUnit ℤ,
    fun _ => 0, fun _ => 0,
    fun n x hx i => by
      have hx' := hx PUnit.unit
      simp only [Module.Basis.singleton_repr] at hx' ⊢
      exact Ideal.mul_mem_left _ 2 hx',
    fun n x hx i => by
      have hx' := hx PUnit.unit
      simp only [Module.Basis.singleton_repr] at hx' ⊢
      exact Ideal.mul_mem_left _ 3 hx'⟩

/-- The grading shift `{5}` of `{2, 3}` over the family `n ↦ 2ℤ` raises the degree of both basis
vectors from `0` to `5`, and `d⁰` still sends `1` to `2`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem gradingShift_evenFactorization :
    ((gradingShift 5).obj evenFactorization).deg₀ PUnit.unit = 5 ∧
      ((gradingShift 5).obj evenFactorization).deg₁ PUnit.unit = 5 ∧
      ((gradingShift 5).obj evenFactorization).d₀ (1 : ℤ) = (2 : ℤ) :=
  ⟨rfl, rfl, show (2 : ℤ) * 1 = 2 by norm_num⟩

/-- The cohomological shift `⟨1⟩` of `{2, 3}` over the family `n ↦ 2ℤ` has `d⁰ = -3·`: it sends
`1` to `-3`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem parityShift_evenFactorization_d₀_one :
    (parityShift.obj evenFactorization).d₀ (1 : ℤ) = (-3 : ℤ) :=
  show -((3 : ℤ) * 1) = -3 by norm_num

/-- The family `n ↦ 2ℤ` is not a graded monoid (`1` is not in degree `0`): it is not the source's
`positiveGrading` on `k[xᵢ]`, nor any grading of `ℤ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem evenFamily_not_gradedMonoid : ¬ SetLike.GradedMonoid evenFamily := fun h => by
  have h1 : (1 : ℤ) ∈ evenFamily 0 := h.toGradedOne.one_mem
  exact absurd (Ideal.mem_span_singleton.mp h1) (by decide)

end ShiftWidth
