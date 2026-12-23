import Canon.Bridge.Proofs.CGP.State.Pants.Differ
import Canon.Bridge.Proofs.CGP.State.Recolour.Composite
import Canon.Bridge.Proofs.CGP.State.Recolour.Picture

/-!
# Recoloured cobordisms that differ in a cube

Recoloured cobordisms that differ in one cube as two diagrams differ there as the recoloured
diagrams.

## Main results

* `Canon.DecoratedCobordism.DifferInCube.recolour`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

namespace Skein

universe u u' v v'

/-- A picture that can be turned over still can with new colours. -/
theorem IsTurnable.mapColours {κ : Type u} {κ' : Type u'}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} {f : κ → κ'}
    {g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
      Coupon' (s.map (Prod.map f id)) (t.map (Prod.map f id))}
    {P : SpacePicture κ Coupon} (h : IsTurnable P) : IsTurnable (P.mapColours f g) := by
  obtain ⟨n, e, lo, hi, γ, hγ, hne⟩ := h
  exact ⟨n, fun i ↦ Prod.map f id (e i), lo, hi, γ,
    hγ.mapEnds (T := Prod.map f id) (gT := g) (fun _ ↦ rfl) (Equiv.refl _) (fun _ ↦ rfl)
      (fun _ ↦ rfl) fun _ ↦ rfl, hne⟩

end Skein

namespace DecoratedCobordism

open UnrolledWeightModule (Recolouring)
open Skein (RibbonPicture)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {K₀ K₁ : DecoratedCobordism S T}
  {s t : List (TangleEnd (UnrolledWeightModule r))}
  {d₀ d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}

/-- Recolouring takes cobordisms that differ in a cube as two diagrams to two that differ there
as the recoloured diagrams. -/
theorem DifferInCube.recolour (h : K₀.DifferInCube K₁ d₀ d₁) (θ : Recolouring r) :
    (K₀.recolour θ).DifferInCube (K₁.recolour θ) (d₀.mapColours θ.colour θ.coupon)
      (d₁.mapColours θ.colour θ.coupon) := by
  obtain ⟨M₀, M₁, ψ, φ, δ, x, x', P₀, P₁, ⟨hφ, hvar, h₀, h₁⟩, ⟨ht₀, ht₁⟩, hδ, ⟨e, he, hp⟩,
    hM₀, hM₁, hK₀, hK₁⟩ := h
  refine ⟨M₀.recolour θ, M₁.recolour θ, ψ, φ, δ, x ∘ Fin.cast (List.length_map _),
    x' ∘ Fin.cast (List.length_map _), P₀.mapColours θ.colour θ.coupon,
    P₁.mapColours θ.colour θ.coupon, ⟨hφ, hvar.recolour θ, h₀.recolour, h₁.recolour⟩, ⟨?_, ?_⟩,
    hδ, ⟨(θ.colour e.1, e.2), ?_, Projective.of_iso (θ.iso _) hp⟩,
    ⟨hM₀.1.recolour θ, hM₀.2.recolour θ⟩, ⟨hM₁.1.recolour θ, hM₁.2.recolour θ⟩,
    hK₀.recolour θ, hK₁.recolour θ⟩
  · rw [RibbonPicture.restrict_mapColours]
    exact ht₀.mapColours
  · rw [RibbonPicture.restrict_mapColours]
    exact ht₁.mapColours
  · rw [← List.map_append]
    exact List.mem_map.2 ⟨e, he, rfl⟩

end DecoratedCobordism

end Canon

end
