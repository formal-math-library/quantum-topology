/-
Positivity at connected surfaces from connected fillings of the standard surfaces.
-/
import Canon.Bridge.Proofs.Manifold.FillingSplit
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.HandlebodyDomain
import Canon.Bridge.Proofs.TQFT.Reconstruction.Classification
import Canon.Bridge.Proofs.TQFT.Reconstruction.PositivityClosure
import Canon.Bridge.Proofs.TQFT.Reconstruction.SurfaceTheory

/-!
# Positivity at connected surfaces

A multiplicative number of closed classes that the dagger conjugates, positive on connected
fillings of the surfaces of the standard handlebodies, is positive on all morphisms from the unit
to every connected extended surface: the closed components of a filling give scalars, and a
connected surface is unitarily isomorphic to a standard one.

## Main results

* `Canon.ExtendedSurface.isPositive_of_connected`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ComplexConjugate

namespace Canon.ExtendedSurface

/-- Positivity on connected fillings of the standard surfaces gives positivity at every connected
surface. -/
theorem isPositive_of_connected {τ : (𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) → ℂ}
    (hcomp : ∀ f g, τ (f ≫ g) = τ f * τ g) (hdag : ∀ f, τ (dag f) = conj (τ f))
    (hstd : ∀ (T : ExtendedSurface) (g : ℕ), T.surface = DoubleModel.boundarySurface g →
      ∀ (t : ℕ) (X : Fin t → WeightedBordism ExtendedSurface.empty T),
        (∀ i, ConnectedSpace (X i).bordism.carrier) → ∀ z : Fin t → ℂ,
          0 ≤ (∑ i, ∑ j, z i * conj (z j) * τ ((X i).homMk ≫ dag (X j).homMk)).re)
    (F : ExtendedSurface) [ConnectedSpace F.surface.carrier] : reversal.IsPositive τ F := by
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology F.surface
  obtain ⟨g, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface F.surface
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology
    (DoubleModel.boundarySurface g)
  obtain ⟨Λ, hΛ⟩ := Canon.exists_isLagrangian (DoubleModel.boundarySurface g).cupForm_isAlt
  obtain ⟨φ, hφ⟩ := StandardSurface.exists_diffeomorph_of_hasEulerChar (S := F.surface)
    (S' := DoubleModel.boundarySurface g)
    ((StandardSurface.hasEulerChar_surface g).of_homeomorph e.toHomeomorph.symm)
    (StandardSurface.hasEulerChar_surface g)
  obtain ⟨a, ha⟩ := exists_unitary_iso_of_diffeomorph (S := F)
    (T := ⟨DoubleModel.boundarySurface g, Λ, hΛ⟩) φ hφ
  refine TensorReconstruction.Reversal.IsPositive.of_isUnitary ha fun t x z => ?_
  have : ConnectedSpace
      (⟨DoubleModel.boundarySurface g, Λ, hΛ⟩ : ExtendedSurface).surface.carrier :=
    inferInstanceAs (ConnectedSpace (DoubleModel.boundarySurface g).carrier)
  choose s X hX hx using fun i => exists_scalar_comp_connected (x i)
  have h := hstd _ g rfl t X hX fun i => z i * τ (s i)
  refine h.trans (le_of_eq (congrArg Complex.re ?_))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hx i, hx j]
  show _ = _ * τ ((s i ≫ (X i).homMk) ≫ dag (s j ≫ (X j).homMk))
  rw [dag_comp, Category.assoc, ← Category.assoc (X i).homMk, hcomp, hcomp, hdag, map_mul]
  ring

end Canon.ExtendedSurface

end
