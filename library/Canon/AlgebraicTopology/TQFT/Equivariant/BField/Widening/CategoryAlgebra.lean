import Canon.AlgebraicTopology.TQFT.Equivariant.BField
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory

namespace CategoryAlgebraWidening

/-- The identity morphism of `n` in the discrete category on `ℕ`, as an element of the index
set `Σ x y, x ⟶ y` of the basis `ε_f`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, unnumbered,
prose (pp. 52–53).
Catalogue: qt-def-category-algebra. -/
def idMor (n : ℕ) : Σ x y : Discrete ℕ, x ⟶ y := ⟨⟨n⟩, ⟨n⟩, 𝟙 _⟩

/-- The operator `ε_{id 0}` sends the basis vector `e_{id 0}` to itself (`id 0 ∘ id 0 = id 0`),
over any commutative ring.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, unnumbered,
prose (pp. 52–53).
Catalogue: qt-def-category-algebra. -/
theorem pathAlgebraOp_idMor_single (K : Type*) [CommRing K] :
    pathAlgebraOp K (idMor 0) (Finsupp.single (idMor 0) 1) = Finsupp.single (idMor 0) 1 := by
  simp [pathAlgebraOp, idMor]

/-- Fact (1), the declaration at `K = ℤ`: the element `ε_{id 0}` of the category algebra
`A_ℤ(Discrete ℕ)`, a named element of `categoryAlgebra ℤ (Discrete ℕ)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, unnumbered,
prose (pp. 52–53).
Catalogue: qt-def-category-algebra. -/
noncomputable def epsilonIdZero : categoryAlgebra ℤ (Discrete ℕ) :=
  ⟨pathAlgebraOp ℤ (idMor 0), NonUnitalAlgebra.subset_adjoin ℤ ⟨idMor 0, rfl⟩⟩

/-- Fact (1), not degenerate: `ε_{id 0} ≠ 0` in `A_ℤ(Discrete ℕ)` (it sends `e_{id 0}` to
itself).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, unnumbered,
prose (pp. 52–53).
Catalogue: qt-def-category-algebra. -/
theorem epsilonIdZero_ne_zero : epsilonIdZero ≠ 0 := by
  intro h
  have h' := LinearMap.congr_fun (congrArg Subtype.val h) (Finsupp.single (idMor 0) 1)
  change pathAlgebraOp ℤ (idMor 0) (Finsupp.single (idMor 0) 1) = 0 at h'
  rw [pathAlgebraOp_idMor_single, Finsupp.single_eq_zero] at h'
  exact one_ne_zero h'

/-- `ε_{id 0}` is idempotent in `A_ℤ(Discrete ℕ)`: `ε_{id 0} ε_{id 0} = ε_{id 0 ∘ id 0}`, the
printed product on a composable pair.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, unnumbered,
prose (pp. 52–53).
Catalogue: qt-def-category-algebra. -/
theorem epsilonIdZero_mul_self : epsilonIdZero * epsilonIdZero = epsilonIdZero := by
  refine Subtype.ext (Finsupp.lhom_ext fun n k => ?_)
  change pathAlgebraOp ℤ (idMor 0) (pathAlgebraOp ℤ (idMor 0) (Finsupp.single n k)) =
    pathAlgebraOp ℤ (idMor 0) (Finsupp.single n k)
  by_cases hn : n.2.1 = (idMor 0).1
  · rcases n with ⟨a, b, f⟩
    simp only at hn
    subst hn
    simp [pathAlgebraOp, idMor]
  · simp [pathAlgebraOp, hn]

/-- Not as over `ℂ`: `ε_{id 0}` is not twice any operator of `End_ℤ(ℤ[Mor])` (the
coefficient of `e_{id 0}` in `ε_{id 0} e_{id 0}` is `1`, which is odd). Over `ℂ` the operator
`ε_{id 0} / 2` would be such a half.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, unnumbered,
prose (pp. 52–53).
Catalogue: qt-def-category-algebra. -/
theorem two_smul_ne_pathAlgebraOp_idMor (T : Module.End ℤ ((Σ x y : Discrete ℕ, x ⟶ y) →₀ ℤ)) :
    (2 : ℤ) • T ≠ pathAlgebraOp ℤ (idMor 0) := by
  intro h
  have h' := congrArg (fun S : Module.End ℤ _ => S (Finsupp.single (idMor 0) 1) (idMor 0)) h
  simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at h'
  rw [pathAlgebraOp_idMor_single, Finsupp.single_eq_same] at h'
  omega

/-- Fact (2), the dropped assumption negated at the same instance: the ring of coefficients
`ℤ` is not a field (the source's coefficients are the field `ℂ`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, unnumbered,
prose (pp. 52–53).
Catalogue: qt-def-category-algebra. -/
theorem coefficients_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- At the printed coefficients `ℂ`, the generator `ε_{id 0}` lies in
`categoryAlgebra ℂ (Discrete ℕ)` (a generator in the adjoin, by the same proof over any `K`; that
this carrier is the page's algebra is not shown).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, unnumbered,
prose (pp. 52–53).
Catalogue: qt-def-category-algebra. -/
theorem pathAlgebraOp_idMor_mem_complex :
    pathAlgebraOp ℂ (idMor 0) ∈ categoryAlgebra ℂ (Discrete ℕ) :=
  NonUnitalAlgebra.subset_adjoin ℂ ⟨idMor 0, rfl⟩

end CategoryAlgebraWidening
