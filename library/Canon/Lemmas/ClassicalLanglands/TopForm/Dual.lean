/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.FormOperators
import Canon.ClassicalLanglands.VectorBundle.DualDet
import Canon.Lemmas.ClassicalLanglands.TopForm.Sheaf

/-!
# The dual of the canonical bundle

The sections of `ω_X⁻¹` over an open `U` are the compatible families of linear functionals on the
top forms of the opens inside `U`. Vector fields act on them by the Lie derivative, so that
`θ (l η) = (θ l) η + l (θ η)`.

## Main definitions

* `ClassicalLanglands.FormDual X U`: the sections of `ω_X⁻¹` over `U`.
* `ClassicalLanglands.FormDual.lieDerivative`: the Lie derivative.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The sections over `U` of the dual `ω_X⁻¹` of the canonical bundle. -/
abbrev FormDual (U : X.left.Opens) : Type u :=
  Scheme.Modules.functionals (topFormSheaf X) U

namespace FormDual

variable {X} {U : X.left.Opens}

/-- The value of a section of `ω_X⁻¹` at a top form on a smaller open. -/
def eval (l : FormDual X U) {V : X.left.Opens} (h : V ≤ U) :
    TopForm X V →ₗ[Γ(X.left, V)] Γ(X.left, V) :=
  l.1 ⟨V, h⟩

@[ext]
theorem ext {l l' : FormDual X U}
    (h : ∀ (V : X.left.Opens) (hV : V ≤ U) (η : TopForm X V), l.eval hV η = l'.eval hV η) :
    l = l' :=
  Subtype.ext (funext fun V => LinearMap.ext (h V.1 V.2))

theorem restrict_eval (l : FormDual X U) {V W : X.left.Opens} (hV : V ≤ U) (h : W ≤ V)
    (η : TopForm X V) :
    restrictSections X h (l.eval hV η) = l.eval (h.trans hV) (TopForm.restrict h η) :=
  l.2 V W hV h η

theorem smul_eval (a : Γ(X.left, U)) (l : FormDual X U) {V : X.left.Opens} (hV : V ≤ U)
    (η : TopForm X V) : (a • l).eval hV η = restrictSections X hV a * l.eval hV η :=
  rfl

/-- The Lie derivative `η ↦ θ (l η) - l (θ η)` of a linear functional on top forms. -/
def lieFunctional {V : X.left.Opens} (θ : vectorFields X V)
    (l : TopForm X V →ₗ[Γ(X.left, V)] Γ(X.left, V)) :
    TopForm X V →ₗ[Γ(X.left, V)] Γ(X.left, V) where
  toFun η := vectorFieldApply θ (l η) - l (TopForm.lieDerivative θ η)
  map_add' η ζ := by
    rw [map_add, map_add, TopForm.lieDerivative_add, map_add]
    abel
  map_smul' a η := by
    rw [map_smul, smul_eq_mul, vectorFieldApply_mul, TopForm.lieDerivative_smul, map_add, map_smul,
      map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- The **Lie derivative** of a section of `ω_X⁻¹` along a vector field: its value at a form `η` is
`θ (l η) - l (θ η)`. -/
def lieDerivative (θ : vectorFields X U) (l : FormDual X U) : FormDual X U :=
  ⟨fun V => lieFunctional (restrictVectorField V.2 θ) (l.eval V.2), fun _ _ hV h η =>
    (map_sub (restrictSections X h) _ _).trans (congrArg₂ (· - ·)
      ((restrictSections_vectorFieldApply h _ _).trans
        (congrArg (vectorFieldApply _) (l.restrict_eval hV h η)))
      (l.restrict_eval hV h _))⟩

end FormDual

end ClassicalLanglands
