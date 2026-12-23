import Canon.Export.Higher.RightAnodyne
import Canon.InfinityCat.Colimit
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Colimit cones restrict along right anodyne maps
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace Export

/-- For a right anodyne monomorphism `i : A ⟶ B` and a cone `k : B ⊗ Δ[1] ⟶ X` over `z` in a
quasicategory, the restricted cone ends at `z` as well, and it is a colimit cone exactly when
`k` is one.

Catalogue: qt-thm-w-export-iscolimitcylinder-precomp-iff-rightanodyne -/
theorem isColimitCylinder_precomp_iff_rightAnodyne {A B X : SSet.{u}} [SSet.Quasicategory X]
    (i : A ⟶ B) [Mono i] (hi : rightAnodyne i) (k : B ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌)
    (hk : ι₁ ≫ k = const z) :
    ι₁ ≫ i ▷ Δ[1] ≫ k = const z ∧
      (InfinityCat.IsColimitCocone (i ▷ Δ[1] ≫ k) z ↔ InfinityCat.IsColimitCocone k z) :=
  sorry

end Export
