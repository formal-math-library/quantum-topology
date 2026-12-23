import Canon.Lemmas.Checks.Trisection.CurveSystems
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Curves and discs in moves of trisection diagrams

A diffeomorphism of trisection diagrams is asked to carry the union of the curves of each colour to
that of the same colour; it then carries every curve to a curve.  In a stabilisation the surfaces
are glued along discs by `z ↦ z⁻¹`, with maps to the new surface that preserve orientation; so the
two discs have the same orientation in their surfaces, as the inversion of the plane preserves it.

## Main results

* `Checks.Trisection.isDiffeomorphic_iff`: curves go to curves.
* `Checks.Trisection.preservesAt_disc_iff`: the discs of a stabilisation.
-/

open Set Module
open scoped Manifold ContDiff Topology

namespace Checks.Trisection

open _root_.Trisection

/-- **Diffeomorphic diagrams**: an orientation preserving diffeomorphism carries the curves of each
colour to those of the same colour, one by one. -/
theorem isDiffeomorphic_iff {T T' : Diagram} : IsDiffeomorphic T T' ↔
    ∃ φ : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier,
      T.surface.orientation.Preserves T'.surface.orientation φ ∧
        ∀ c, ∃ e : Fin T.genus ≃ Fin T'.genus,
          ∀ i, φ '' range (T.curve c i) = range (T'.curve c (e i)) := by
  refine exists_congr fun φ => and_congr_right fun _ => forall_congr' fun c =>
    ⟨exists_equiv_image_range_curve φ.toHomeomorph, fun ⟨e, he⟩ => ?_⟩
  rw [Diagram.system, image_iUnion]
  exact (iUnion_congr he).trans (e.surjective.iUnion_comp fun j => range (T'.curve c j))

variable {S S₀ S' : Manifold.OrientedManifold.{0} (𝓡 2)} {e : ℂ → S.carrier} {e₀ : ℂ → S₀.carrier}
  {f : S.carrier → S'.carrier} {f₀ : S₀.carrier → S'.carrier}

/-- **The discs of a connected sum have the same orientation** when the surfaces are glued by the
inversion between them and keep their orientations, as for the stabilisation of a diagram. -/
theorem preservesAt_disc_iff (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e)
    (he₀ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e₀) {z : ℂ} (hz : z ≠ 0)
    (hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (e z))
    (hf₀ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f₀ (e₀ z⁻¹))
    (ho : S.orientation.PreservesAt S'.orientation f (e z))
    (ho₀ : S₀.orientation.PreservesAt S'.orientation f₀ (e₀ z⁻¹))
    (h : ∀ᶠ y in 𝓝 z, f (e y) = f₀ (e₀ y⁻¹)) (w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).PreservesAt S.orientation e z ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).PreservesAt S₀.orientation e₀ z⁻¹ := by
  have d := (he z).mdifferentiableAt (by simp)
  have d₀ := (he₀ z⁻¹).mdifferentiableAt (by simp)
  have D := hf.mdifferentiableAt (by simp)
  have D₀ := hf₀.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z⁻¹) z :=
    ((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).differentiableAt.mdifferentiableAt
  constructor
  · intro H
    have h₁ := (ho.comp H D d).congr_of_eventuallyEq h
    have h₂ := (preservesAt_inv w hz).of_comp_right (ψ := f₀ ∘ e₀) h₁ (D₀.comp _ d₀) hi
    exact ho₀.of_comp_left h₂ D₀ d₀
  · intro H
    have h₁ := (ho₀.comp H D₀ d₀).comp (f := fun z : ℂ => z⁻¹) (preservesAt_inv w hz)
      (D₀.comp _ d₀) hi
    exact ho.of_comp_left (h₁.congr_of_eventuallyEq (h.mono fun _ h => h.symm)) D d

end Checks.Trisection
