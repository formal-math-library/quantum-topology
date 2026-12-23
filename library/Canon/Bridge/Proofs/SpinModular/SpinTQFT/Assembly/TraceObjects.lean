/-
Every spin surface is a trace object once the connected ones are.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Components
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Flips
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ObjectIso
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.TraceObject
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# All spin surfaces are trace objects

Spin surfaces are built from connected ones by disjoint union, and under all closings a disjoint
union of two connected ones passes through connected ones.  So the trace formula and finiteness
of the spaces pass from connected spin surfaces with duals to all spin surfaces.

## Main results

* `BordismB.ExtendedSpinSurface.isTraceObject_of_connected`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon.SpinTQFT Canon.SpinTQFT.Space

namespace BordismB.ExtendedSpinSurface

variable {τ : (𝟙_ ExtendedSpinSurface ⟶ 𝟙_ ExtendedSpinSurface) → ℂ}

/-- Every spin surface is decomposed into connected spin surfaces and copies of the empty one, if
disjoint unions of two connected ones are decomposed into connected ones. -/
theorem isDecomposed_of_pairs
    (hR : ∀ P Q : ExtendedSpinSurface, ConnectedSpace P.toExtendedSurface.surface.carrier →
      ConnectedSpace Q.toExtendedSurface.surface.carrier →
        IsDecomposed τ (fun T => ConnectedSpace T.toExtendedSurface.surface.carrier) (P ⊗ Q))
    (S : ExtendedSpinSurface) :
    IsDecomposed τ (fun T => ConnectedSpace T.toExtendedSurface.surface.carrier ∨
      Nonempty (T ≅ 𝟙_ ExtendedSpinSurface)) S := by
  refine induction_on_components
    (P := fun S => IsDecomposed τ (fun T => ConnectedSpace T.toExtendedSurface.surface.carrier ∨
      Nonempty (T ≅ 𝟙_ ExtendedSpinSurface)) S) (fun _ _ g h => h.of_iso (isoMk g))
    (fun S L hL h => h.of_iso (S.nonempty_iso_withLagrangian L hL).some)
    (IsDecomposed.of_prop (Or.inr ⟨Iso.refl _⟩)) (fun C S hC hS => ?_) S
  refine (IsDecomposed.tensor (IsDecomposed.of_prop (τ := τ)
    (P := fun T => ConnectedSpace T.toExtendedSurface.surface.carrier) hC) hS).trans ?_
  rintro _ ⟨A, B, hA, hB | ⟨⟨e⟩⟩, rfl⟩
  · exact (hR A B hA hB).trans fun T hT => IsDecomposed.of_prop (Or.inl hT)
  · exact (IsDecomposed.of_prop (τ := τ)
      (P := fun T => ConnectedSpace T.toExtendedSurface.surface.carrier ∨
        Nonempty (T ≅ 𝟙_ ExtendedSpinSurface)) (Or.inl hA)).of_iso
      ((ρ_ A).symm ≪≫ whiskerLeftIso A e.symm)

/-- The empty spin surface is a trace object. -/
theorem isTraceObject_unit (hone : τ (𝟙 _) = 1) (hmul : ∀ f g, τ (f ≫ g) = τ f * τ g) :
    IsTraceObject τ flips (𝟙_ ExtendedSpinSurface) := by
  refine isTraceObject_of_mem_span hone hmul _ (𝟙_ ExtendedSpinSurface) ?_
  rw [flips.app_unit, id_whiskerRight, Space.map_id, LinearMap.id_apply]
  refine Submodule.add_mem _ ?_ ?_ <;>
    refine Submodule.subset_span ⟨(𝟙 _, 𝟙 _), ?_⟩ <;>
    exact congrArg (Space.vector τ) (show side (𝟙 _) (𝟙 _) = (ρ_ (𝟙_ ExtendedSpinSurface)).inv by
      simp [side, unitors_inv_equal])

/-- Every spin surface is a trace object if every one has a dual, the connected ones are trace
objects and disjoint unions of two connected ones are decomposed into connected ones. -/
theorem isTraceObject_of_connected (hone : τ (𝟙 _) = 1) (hmul : ∀ f g, τ (f ≫ g) = τ f * τ g)
    (hdual : ∀ S : ExtendedSpinSurface, ∃ S', Nonempty (ExactPairing S S'))
    (hJ : ∀ S : ExtendedSpinSurface, ConnectedSpace S.toExtendedSurface.surface.carrier →
      IsTraceObject τ flips S)
    (hR : ∀ P Q : ExtendedSpinSurface, ConnectedSpace P.toExtendedSurface.surface.carrier →
      ConnectedSpace Q.toExtendedSurface.surface.carrier →
        IsDecomposed τ (fun T => ConnectedSpace T.toExtendedSurface.surface.carrier) (P ⊗ Q))
    (S : ExtendedSpinSurface) : IsTraceObject τ flips S := by
  refine ((isDecomposed_of_pairs hR S).trans fun T hT => ?_).isTraceObject
  rcases hT with hT | ⟨⟨e⟩⟩
  · exact IsDecomposed.of_prop ⟨hJ T hT, hdual T⟩
  · exact (IsDecomposed.of_prop
      (P := fun U => IsTraceObject τ flips U ∧ ∃ U', Nonempty (ExactPairing U U'))
      ⟨isTraceObject_unit hone hmul, hdual _⟩).of_iso e.symm

end BordismB.ExtendedSpinSurface

end
