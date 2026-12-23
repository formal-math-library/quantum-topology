import Canon.Bridge.Proofs.Export.Higher.RightAnodyne
import Canon.Export.Higher.IsColimitCylinderPrecompIffRightAnodyne.Statements

/-!
# Colimit cones restrict along right anodyne maps: proof
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace Export

-- the instance paths of the statements file
attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver

/-- A cone restricted along a right anodyne monomorphism is colimit exactly when the cone is.

Route: `SSet.IsColimitCylinder.precomp_iff_rightAnodyne` (restriction of cocones along a right
anodyne map is a trivial fibration) through
`InfinityCat.isColimitCocone_iff_isColimitCylinder`. -/
theorem isColimitCylinder_precomp_iff_rightAnodyne_proved {A B X : SSet.{u}}
    [SSet.Quasicategory X] (i : A ⟶ B) [Mono i] (hi : rightAnodyne i) (k : B ⊗ Δ[1] ⟶ X)
    (z : X _⦋0⦌) (hk : ι₁ ≫ k = const z) :
    ι₁ ≫ i ▷ Δ[1] ≫ k = const z ∧
      (InfinityCat.IsColimitCocone (i ▷ Δ[1] ≫ k) z ↔ InfinityCat.IsColimitCocone k z) :=
  ⟨by rw [ι₁_comp_assoc, hk, comp_const],
    isColimitCocone_precomp_iff hk i ((rightAnodyne_iff_o i).1 hi)⟩

end Export
