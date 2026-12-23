import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RepExtension.Basis
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SurfaceDiscs

/-!
# Smooth discs form a basis

In a small copy of a surface without boundary the unions of smooth discs form a basis of the
unions of discs in the sense needed to restrict bicolimits to them.
-/

open TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

universe u w

variable {M : Surface.{u} false} {M₀ : Type w} [TopologicalSpace M₀] (e : M ≃ₜ M₀)

/-- In a copy of a surface without boundary the unions of smooth discs are a basis for finite
subsets. -/
theorem isFiniteSubsetBasis_smoothDiscs [BoundarylessManifold M.corners M] :
    IsFiniteSubsetBasis (fun U : Canon.DiscOpens 2 M₀ =>
      (M.restrict (pullOpens e U.1)).IsDiskUnion false) := fun S hS O h =>
  let ⟨W, hSW, hWO⟩ := exists_smoothDiscs_subset e S hS O h
  ⟨W.1, W.2, hSW, hWO⟩

end FactorizationHomology.Bridge

end
