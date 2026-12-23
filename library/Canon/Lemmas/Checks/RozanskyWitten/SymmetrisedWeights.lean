/-
The weight system of a holomorphic symplectic manifold, computed with any connection.
-/
import Canon.Lemmas.Checks.RozanskyWitten.SymmetrisedCurvature
import Canon.Lemmas.RozanskyWitten.Existence
import Canon.Lemmas.RozanskyWitten.Ihx

/-!
# The weight system from the curvature of a connection

A holomorphic symplectic manifold whose tangent bundle has a connection of type `(1, 0)` has exactly
one weight system.  It sends a trivalent graph to the class of the form that the graph makes of the
curvature of the connection, with its vector index lowered and then symmetrised.

## Main results

* `Checks.SymmetrisedCurvature.existsUnique_isWeightSystem`: there is exactly one weight system.
* `Checks.SymmetrisedCurvature.isWeightSystem_iff_symmetrise`: its values from the curvature of one
  connection.
-/

open Manifold RozanskyWitten
open scoped Manifold ContDiff DirectSum

namespace Checks.SymmetrisedCurvature

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

/-- The linear map `W` is the weight system if and only if it sends every trivalent graph to the
class of the form of the graph for the symmetrised curvature of one connection of type `(1, 0)`. -/
theorem isWeightSystem_iff_symmetrise (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ)
    {W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology (Coord m) X (2 * k)} :
    IsWeightSystem σ W ↔
      ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D),
        ∃ a, DolbeaultCohomology.IsClassOf (weightForm σ (symmetrise (thetaForm σ Γ)) D c) a ∧
          W (Jacobi.Space.of ℂ (2 * k) D) = DirectSum.lof ℂ ℕ _ k a := by
  have hs := isThetaRepresentative_symmetrise hσ (isThetaRepresentative_thetaForm hσ hΓ)
  refine ⟨fun hW k D c => hW k D _ c hs, fun hW k D Φ c hΦ => ?_⟩
  obtain ⟨Γ', hΓ', hsym⟩ := exists_symmetric_representative hσ hΓ
  obtain ⟨a, ha, hWa⟩ := hW k D c
  obtain ⟨b, hb⟩ := exists_class_weightForm hσ hΦ c
  obtain rfl := class_weightForm_unique_of_symmetric hσ hΓ' hsym (isIsomorphicTo_refl D) hΦ hs c c
    hb ha
  exact ⟨b, hb, hWa⟩

/-- A holomorphic symplectic manifold with a connection of type `(1, 0)` has exactly one weight
system. -/
theorem existsUnique_isWeightSystem (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) : ∃! W, IsWeightSystem σ W := by
  obtain ⟨Γ', hΓ', hsym⟩ := exists_symmetric_representative hσ hΓ
  obtain ⟨W, hW⟩ := exists_isWeightSystem_of_symmetric hσ hΓ' hsym
    fun {_} D {_ _} hvw h c c' c'' => orderedField_ihx hσ hΓ' hsym D hvw h c c' c''
  refine ⟨W, hW, fun W' hW' => Jacobi.Space.hom_ext fun n D => ?_⟩
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D)
  obtain ⟨c⟩ := nonempty_choices D
  have hΦ := isThetaRepresentative_thetaForm hσ hΓ'
  obtain ⟨a, ha, hWa⟩ := hW k D _ c hΦ
  obtain ⟨b, hb, hWb⟩ := hW' k D _ c hΦ
  rw [hWa, hWb, class_weightForm_unique_of_symmetric hσ hΓ' hsym (isIsomorphicTo_refl D) hΦ hΦ c c
    hb ha]

end Checks.SymmetrisedCurvature
