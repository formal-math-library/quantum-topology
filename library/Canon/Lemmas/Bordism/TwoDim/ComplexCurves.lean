/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Checks.Cases.HyperellipticCurve
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.Points
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Surface.TypeCompact

/-!
# Complex structures on closed surfaces

## Main results

* `BordismB.exists_isOfType_analyticPoints`: the points of a complex curve are a closed surface.
* `BordismB.exists_curves`: a closed oriented surface is a disjoint union of complex curves.
-/

open scoped Manifold ContDiff
open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open BordismB.ClosedOrientedManifold

/-- The points of a smooth projective curve are a closed surface of some genus. -/
theorem exists_isOfType_analyticPoints (X : Over (Spec (CommRingCat.of ℂ)))
    [IsSmoothProjectiveCurve X.hom] : ∃ g, Surface.IsOfType (analyticPoints X) g 0 0 :=
  (StableMappingClass.Moduli.exists_isOfType
    (CurveField.Complex.Surface (StackVerlinde.Bridge.RationalFunctions X))).imp fun _ h =>
      h.of_homeomorph (StackVerlinde.Bridge.surfaceHomeo X)

/-- **A closed oriented surface has a complex structure**: it is homeomorphic to a disjoint union of
smooth projective curves. -/
theorem exists_curves (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ _)) :
    ∃ (r : ℕ) (X : Fin r → Over (Spec (CommRingCat.of ℂ))),
      (∀ i, IsSmoothProjectiveCurve (X i).hom) ∧
        Nonempty ((Σ i, analyticPoints (X i)) ≃ₜ W.carrier) := by
  let e := Fintype.equivFin (ConnectedComponents W.carrier)
  have h0 (c) : endCount W c = 0 := by
    have : IsEmpty (ConnectedComponents (𝟙_ (ClosedOrientedManifold 1)).carrier) :=
      ⟨fun c => by
        obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c
        exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) y⟩
    rw [endCount]
    exact Nat.card_of_isEmpty
  have hS (i) := h0 (e.symm i) ▸ isTyped W (e.symm i)
  choose X hX hφ using fun i => Checks.HyperellipticCurve.exists_isSmoothProjectiveCurve (hS i)
  let φ (i) := (hφ i).some
  have := fun i => ((hS i).of_homeomorph (φ i).symm).compactSpace
  let f : (Σ i, analyticPoints (X i)) → W.carrier := fun p => (φ p.1 p.2).1
  have hf : Function.Bijective f := by
    refine ⟨?_, fun x => ⟨⟨e (.mk x), (φ _).symm ⟨x, (e.symm_apply_apply _).symm⟩⟩, ?_⟩⟩
    · rintro ⟨i, p⟩ ⟨j, q⟩ h
      obtain rfl : i = j := e.symm.injective <| (φ i p).2.symm.trans <|
        (congrArg ConnectedComponents.mk h).trans (φ j q).2
      exact congrArg _ ((φ i).injective (Subtype.ext h))
    · exact congrArg Subtype.val ((φ _).apply_symm_apply _)
  exact ⟨_, X, hX, ⟨Continuous.homeoOfEquivCompactToT2 (f := .ofBijective f hf)
    (continuous_sigma fun i => continuous_subtype_val.comp (φ i).continuous)⟩⟩

end BordismB

end
