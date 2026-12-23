/-
The surface of a setting as the common part of its two sides in the sphere.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.Splitting
import Canon.Lemmas.WRT.HeegaardSplitting

/-!
# The level of a setting in the sphere

The surface of a setting is the common part of the two closed sides into which it splits the
sphere: its collar sends a point to the level zero.

## Main definitions

* `ConjectureProofs.Semiclassical.levelHomeomorph`: the surface as the common part of the two
  closed sides.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace ConjectureProofs.Semiclassical

open Canon

variable {g : ℕ} (s : LayeredSetting g)

/-- The surface of a setting is the common part of its two closed sides in the sphere. -/
def levelHomeomorph :
    s.surface.carrier ≃ₜ (closure (sphereSide s) ∩ (sphereSide s)ᶜ : Set SphereThree) :=
  Classical.choose (WRT.exists_homeomorph_inter_of_bicollar
    (U₁ := (settingSplitting s).lower) (U₂ := (settingSplitting s).upper)
    (settingSplitting s).isLocalDiffeomorph
    (settingSplitting s).injective (settingSplitting s).image_zero) |>.trans
      (Homeomorph.setCongr (by
        show ((closure (sphereSide s))ᶜ)ᶜ ∩ (sphereSide s)ᶜ = _
        rw [compl_compl]))

/-- A point of the surface is sent to its level zero. -/
theorem coe_levelHomeomorph (p : s.surface.carrier) :
    (levelHomeomorph s p : SphereThree) = toSphereThree (s.collar.toFun (p, 0)) :=
  Classical.choose_spec (WRT.exists_homeomorph_inter_of_bicollar
    (U₁ := (settingSplitting s).lower) (U₂ := (settingSplitting s).upper)
    (settingSplitting s).isLocalDiffeomorph
    (settingSplitting s).injective (settingSplitting s).image_zero) p

end ConjectureProofs.Semiclassical

end
