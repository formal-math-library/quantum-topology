/-
The space of a connected surface without marked points is no bigger than the state space.
-/
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.HandleCount
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Recursion

/-!
# The dimension of the space of a connected surface

In a theory of Reshetikhin–Turaev type the space of a connected surface of genus `h` without
marked points has dimension at most that of the state space of genus `h`.

## Main results

* `DefectTQFT.HandlebodyModel.finrank_obj_le`.

Route: in the universal construction fillings counted by colourings span beside every surface; the
bound passes to every theory by the uniqueness of the theory.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory DGGPR DGGPR.Universal

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [Preadditive C] [Linear ℂ C] [TensorCat.IsFusion ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsModular ℂ θ) {D : ℂ}
  (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) (Z : RTTheory ℂ θ D)

include hθ hD in
/-- **The space of a closed connected surface is no bigger than the state space.** -/
theorem finrank_obj_le (S : DecoratedSurface C) (hS : S.marks = ∅) {h : ℕ}
    (hh : Surface.IsOfType S.surface.carrier h 0 0) :
    Module.Finite ℂ (Z.obj S) ∧
      Module.finrank ℂ (Z.obj S) ≤
        Module.finrank ℂ (ReshetikhinTuraev.stateSpace ℂ C h) := by
  obtain ⟨d⟩ := RT.nonempty_surgeryData (k := ℂ) hθ
  obtain ⟨Z₀, hZ₀, obj, map, μ, u, hRT, -, hrank⟩ := RT.exists_isGraphTQFT_rank hθ d hD
  obtain ⟨Φ, -⟩ := RT.exists_monoidalIso hθ hD ⟨obj, map, μ, u, hRT⟩ Z
  obtain ⟨n, g, hg, hn⟩ := RT.exists_spansBeside_unit_count d hD hZ₀ S hS hh
  refine ⟨RT.finite_obj hθ hD Z S, ?_⟩
  calc Module.finrank ℂ (Z.obj S) = Module.finrank ℂ (obj S) := (Φ S).toLinearEquiv.finrank_eq.symm
    _ ≤ n := hrank S n g hg
    _ ≤ _ := hn
    _ = _ := RT.colourCount_unit_pair ℂ h

end DefectTQFT.HandlebodyModel

end
