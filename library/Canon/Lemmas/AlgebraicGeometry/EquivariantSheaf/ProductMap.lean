/-
Products of morphisms of diagrams of graded rings.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor

/-!
# Products of morphisms of diagrams of graded rings

Morphisms of diagrams of graded rings have products, which act on pure tensors factor by factor,
commute with the projections and through which every morphism commutes with the diagonals.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Map.prodMap`: the product of two morphisms.
* `AlgebraicGeometry.GradedRingDiagram.Map.comp_diagonal`: morphisms commute with diagonals.
-/

open TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Map

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {X' : GradedRingDiagram P'}
  {Y' : GradedRingDiagram Q'}

/-- Morphisms are equal if their maps of opens and their pullbacks of functions are. -/
theorem ext_of_app {φ ψ : Map X Y} (hb : φ.base = ψ.base)
    (ha : ∀ U, HEq (φ.app U) (ψ.app U)) : φ = ψ := by
  obtain ⟨b, m, a, n, e⟩ := φ
  obtain ⟨b', m', a', n', e'⟩ := ψ
  obtain rfl := hb
  obtain rfl : a = a' := funext fun U => eq_of_heq (ha U)
  rfl

/-- The product of two morphisms. -/
def prodMap (φ : Map X X') (ψ : Map Y Y') : Map (X.prod Y) (X'.prod Y') :=
  lift ((fst X Y).comp φ) ((snd X Y).comp ψ)

theorem prodMap_app_tmul (φ : Map X X') (ψ : Map Y Y') (U : P × Q) (a : X'.ring (φ.base U.1))
    (b : Y'.ring (ψ.base U.2)) :
    (prodMap φ ψ).app U (a ⊗ₜ[ℂ] b) = φ.app U.1 a ⊗ₜ[ℂ] ψ.app U.2 b := by
  show (φ.app U.1 a ⊗ₜ[ℂ] (1 : Y.ring U.2)) * ((1 : X.ring U.1) ⊗ₜ[ℂ] ψ.app U.2 b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The first projection commutes with products of morphisms. -/
theorem prodMap_comp_fst (φ : Map X X') (ψ : Map Y Y') :
    (prodMap φ ψ).comp (fst X' Y') = (fst X Y).comp φ :=
  ext_of_app rfl fun U => heq_of_eq <| AlgHom.ext fun a : X'.ring (φ.base U.1) =>
    (prodMap_app_tmul φ ψ U a 1).trans (congrArg (φ.app U.1 a ⊗ₜ[ℂ] ·) (map_one _))

/-- The second projection commutes with products of morphisms. -/
theorem prodMap_comp_snd (φ : Map X X') (ψ : Map Y Y') :
    (prodMap φ ψ).comp (snd X' Y') = (snd X Y).comp ψ :=
  ext_of_app rfl fun U => heq_of_eq <| AlgHom.ext fun b : Y'.ring (ψ.base U.2) =>
    (prodMap_app_tmul φ ψ U 1 b).trans (congrArg (· ⊗ₜ[ℂ] ψ.app U.2 b) (map_one _))

/-- Morphisms commute with the diagonals. -/
theorem comp_diagonal (φ : Map X X') :
    φ.comp (diagonal X') = (diagonal X).comp (prodMap φ φ) :=
  ext_of_app rfl fun U => heq_of_eq <| Algebra.TensorProduct.ext'
    fun (a : X'.ring (φ.base U)) (b : X'.ring (φ.base U)) => by
    show φ.app U (a * b) =
      (diagonal X).app U ((prodMap φ φ).app (U, U) (a ⊗ₜ[ℂ] b))
    rw [prodMap_app_tmul φ φ (U, U) a b]
    exact map_mul _ _ _

end AlgebraicGeometry.GradedRingDiagram.Map
