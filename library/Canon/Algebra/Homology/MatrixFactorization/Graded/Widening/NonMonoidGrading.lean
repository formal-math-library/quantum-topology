import Canon.Algebra.Homology.MatrixFactorization.Graded

namespace NonMonoidGradingWidth

open CategoryTheory GradedMatrixFactorization

/-- The constant family `n ↦ 2ℤ` of ideals of `ℤ`: a `ℤ`-indexed family of subgroups that is no
grading of `ℤ` (it misses `1`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
def evenFamily : ℤ → Ideal ℤ := fun _ => Ideal.span {2}

/-- The hand-built factorization `6 = 3 · 2` over `ℤ`: `M⁰ = M¹ = ℤ` on one basis vector each, both
of
degree `0`, `d₀ = 2·`, `d₁ = 3·`; both differentials are homogeneous of degree `1`, as of any degree
for the constant family `n ↦ 2ℤ`, since `2ℤ` is an ideal.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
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

/-- Homogeneity for the family `n ↦ 2ℤ`: on the rank-one free module, `4` is homogeneous of degree
`5` (as of any degree, the family being constant) and `3` is not.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem isHomogeneous_four_not_three :
    (Module.Basis.singleton PUnit ℤ).IsHomogeneous evenFamily (fun _ => 0) 5 (4 : ℤ) ∧
      ¬ (Module.Basis.singleton PUnit ℤ).IsHomogeneous evenFamily (fun _ => 0) 5 (3 : ℤ) := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · simp only [Module.Basis.singleton_repr]
    exact Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩
  · have h3 := h PUnit.unit
    simp only [Module.Basis.singleton_repr] at h3
    exact absurd (Ideal.mem_span_singleton.mp h3) (by decide)

/-- The identity of `{2, 3}` is homotopic to `0`: `1 = (-1)·2 + 3·1` on `M⁰` and `1 = 1·3 + 2·(-1)`
on `M¹`, through the homotopy `(h₀, h₁) = (1, -1)`, homogeneous of degree `-1`, as of any degree for
this constant family.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem evenFactorization_id_homotopic_zero : homotopic (𝟙 evenFactorization) 0 := by
  refine ⟨⟨LinearMap.id, -LinearMap.id, LinearMap.ext fun (x : ℤ) => ?_,
    LinearMap.ext fun (x : ℤ) => ?_⟩, fun n x hx i => ?_, fun n x hx i => ?_⟩
  · show x - 0 = -(2 * x) + 3 * x
    ring
  · show x - 0 = 3 * x + 2 * -x
    ring
  · exact hx i
  · convert neg_mem (hx i) using 1 <;>
      first | rfl | exact congrArg (fun f => f i) (map_neg evenFactorization.basis₁.repr x)

/-- The family `n ↦ 2ℤ` is not a graded monoid: `1` does not lie in its degree-`0` piece. So no
graded ring structure (`GradedRing` entails `SetLike.GradedMonoid`), and in particular not the
source's `positiveGrading` on `k[xᵢ]`, underlies
the graded factorization above.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem evenFamily_not_gradedMonoid : ¬ SetLike.GradedMonoid evenFamily := fun h => by
  have h1 : (1 : ℤ) ∈ evenFamily 0 := h.toGradedOne.one_mem
  exact absurd (Ideal.mem_span_singleton.mp h1) (by decide)

end NonMonoidGradingWidth
