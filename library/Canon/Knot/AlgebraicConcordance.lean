/-
Abstract Seifert forms and algebraic concordance.
-/
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Prod

/-!
# Algebraic concordance of abstract Seifert forms

An abstract Seifert form is an integer bilinear form `V` on a finitely generated free abelian
group whose skew part `V - Vᵗ` is unimodular.  It is metabolic when it vanishes on a direct
summand that is isomorphic to a complement, and two forms `V`, `W` are algebraically concordant
when `V ⊕ -W` is metabolic.

## Main definitions

* `LinearMap.BilinForm.IsSeifertForm V`: `V` is an abstract Seifert form.
* `LinearMap.BilinForm.IsMetabolic V`: `V` is metabolic.
* `LinearMap.BilinForm.IsAlgebraicallyConcordant V W`: `V ⊕ -W` is metabolic.

The orthogonal sum `LinearMap.BilinForm.orthogonalSum` is auxiliary.
-/

namespace LinearMap.BilinForm

section Sum

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The orthogonal sum of the bilinear forms `V` on `M` and `W` on `N`, on `M × N`:
`((x, y), (x', y')) ↦ V x x' + W y y'`. -/
def orthogonalSum (V : LinearMap.BilinForm R M) (W : LinearMap.BilinForm R N) :
    LinearMap.BilinForm R (M × N) :=
  V.comp (LinearMap.fst R M N) (LinearMap.fst R M N) +
    W.comp (LinearMap.snd R M N) (LinearMap.snd R M N)

/-- The values of the orthogonal sum. -/
@[simp]
theorem orthogonalSum_apply (V : LinearMap.BilinForm R M) (W : LinearMap.BilinForm R N)
    (p q : M × N) : orthogonalSum V W p q = V p.1 q.1 + W p.2 q.2 :=
  rfl

end Sum

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- An **abstract Seifert form**: an integer bilinear form `V` on a finitely generated free
`ℤ`-module whose skew part `V - Vᵗ`, `Vᵗ (x, y) = V (y, x)`, is unimodular, that is, its Gram
matrix in some finite `ℤ`-basis has determinant `1` or `-1`.  The form on the zero module is
one.

See more: livingston-survey-knot-concordance p.5
Convention: unimodular means determinant `±1` of the Gram matrix in a finite basis; the empty determinant is `1`, so the form on the zero module is included, as the source asks; finite generation and freeness are part of the predicate. -/
def IsSeifertForm (V : LinearMap.BilinForm ℤ M) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℤ M),
    IsUnit (LinearMap.BilinForm.toMatrix b (V - V.flip)).det

/-- An integer bilinear form `V` on `M` is **metabolic** if `M` is the direct sum of two
isomorphic submodules `M₁` and `M₂` with `V x y = 0` for all `x` and `y` in `M₁`; such an `M₁`
is a metabolizer of `V`.

See more: livingston-survey-knot-concordance p.5
Convention: the predicate is stated for every integer bilinear form, the source's case being abstract Seifert forms; the form on the zero module is metabolic. -/
def IsMetabolic (V : LinearMap.BilinForm ℤ M) : Prop :=
  ∃ M₁ M₂ : Submodule ℤ M, IsCompl M₁ M₂ ∧ Nonempty (M₁ ≃ₗ[ℤ] M₂) ∧
    ∀ x ∈ M₁, ∀ y ∈ M₁, V x y = 0

/-- The integer bilinear forms `V` on `M` and `W` on `N` are **algebraically concordant** if the
orthogonal sum `V ⊕ -W` on `M × N` is metabolic.

See more: livingston-survey-knot-concordance p.5
Convention: used for abstract Seifert forms, on which it is an equivalence relation; stated for every pair of integer bilinear forms. -/
def IsAlgebraicallyConcordant (V : LinearMap.BilinForm ℤ M) (W : LinearMap.BilinForm ℤ N) :
    Prop :=
  (orthogonalSum V (-W)).IsMetabolic

end LinearMap.BilinForm
