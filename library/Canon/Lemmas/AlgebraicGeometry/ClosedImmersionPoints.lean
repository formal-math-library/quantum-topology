import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Closed immersions detected on affine points

A map over `Y` from a proper scheme to a separated one is a closed immersion as soon as it is
injective on points with values in rings.

## Main results

* `AlgebraicGeometry.mono_of_injective_points`
* `AlgebraicGeometry.isClosedImmersion_of_injective_points`
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {Z Z' Y : Scheme.{u}}

/-- A map that is injective on affine points is a monomorphism. -/
theorem mono_of_injective_points (f : Z ⟶ Z')
    (hf : ∀ (R : CommRingCat.{u}) (a b : Spec R ⟶ Z), a ≫ f = b ≫ f → a = b) : Mono f := by
  refine ⟨fun {T} a b h => T.affineCover.hom_ext _ _ fun i => ?_⟩
  exact hf _ _ _ ((Category.assoc _ _ _).trans ((congrArg _ h).trans (Category.assoc _ _ _).symm))

/-- **A map of proper schemes over `Y` injective on affine points is a closed immersion.** -/
theorem isClosedImmersion_of_injective_points (f : Z ⟶ Z') (q : Z' ⟶ Y) [IsSeparated q]
    [IsProper (f ≫ q)]
    (hf : ∀ (R : CommRingCat.{u}) (a b : Spec R ⟶ Z), a ≫ f = b ≫ f → a = b) :
    IsClosedImmersion f := by
  have := mono_of_injective_points f hf
  exact (IsClosedImmersion.iff_isProper_and_mono f).2 ⟨IsProper.of_comp f q, inferInstance⟩

end AlgebraicGeometry
