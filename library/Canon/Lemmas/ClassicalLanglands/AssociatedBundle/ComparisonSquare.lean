import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame

/-!
# Comparisons of associated bundles along a commuting square

The comparisons of associated bundles along the two ways round a commuting square of maps of
torsors agree.

## Main results

* `AlgebraicGeometry.SchemeTorsor.bundleComparison_square`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y₁ Y₂ Z : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q₁ : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y₁}
  {Q₂ : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y₂}
  {R : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Z}
  {a₁ : Y₁ ⟶ Y} {a₂ : Y₂ ⟶ Y} {b₁ : Z ⟶ Y₁} {b₂ : Z ⟶ Y₂}

/-- The comparisons along the two ways round a square of maps of torsors agree on every open
lying over both preimages. -/
theorem bundleComparison_square (m₁ : MapOver a₁ Q₁ P) (n₁ : MapOver b₁ R Q₁)
    (m₂ : MapOver a₂ Q₂ P) (n₂ : MapOver b₂ R Q₂) (h : n₁.hom ≫ m₁.hom = n₂.hom ≫ m₂.hom)
    (V : FDComod.{u, u} k H) (U : Y.left.Opens) {W : Z.left.Opens}
    (h₁ : W ≤ b₁.left ⁻¹ᵁ a₁.left ⁻¹ᵁ U) (h₂ : W ≤ b₂.left ⁻¹ᵁ a₂.left ⁻¹ᵁ U)
    (s : Γ(P.associatedBundle V, U)) :
    (R.associatedBundle V).presheaf.map (homOfLE h₁).op
        ((bundleComparison n₁ V).app (a₁.left ⁻¹ᵁ U) ((bundleComparison m₁ V).app U s)) =
      (R.associatedBundle V).presheaf.map (homOfLE h₂).op
        ((bundleComparison n₂ V).app (a₂.left ⁻¹ᵁ U) ((bundleComparison m₂ V).app U s)) := by
  refine Subtype.ext ?_
  have hl : n₁.hom.left ≫ m₁.hom.left = n₂.hom.left ≫ m₂.hom.left := by
    rw [← Over.comp_left, ← Over.comp_left, h]
  have key : ∀ x : totalSections Y.hom P.proj.left U,
      totalRes Z.hom R.proj.left h₁
        (totalPullback Y₁.hom Z.hom Q₁.proj.left R.proj.left b₁.left (Over.w b₁) n₁.hom.left
          (congrArg CommaMorphism.left n₁.isPullback.w) (a₁.left ⁻¹ᵁ U)
          (totalPullback Y.hom Y₁.hom P.proj.left Q₁.proj.left a₁.left (Over.w a₁) m₁.hom.left
            (congrArg CommaMorphism.left m₁.isPullback.w) U x)) =
      totalRes Z.hom R.proj.left h₂
        (totalPullback Y₂.hom Z.hom Q₂.proj.left R.proj.left b₂.left (Over.w b₂) n₂.hom.left
          (congrArg CommaMorphism.left n₂.isPullback.w) (a₂.left ⁻¹ᵁ U)
          (totalPullback Y.hom Y₂.hom P.proj.left Q₂.proj.left a₂.left (Over.w a₂) m₂.hom.left
            (congrArg CommaMorphism.left m₂.isPullback.w) U x)) := fun x => by
    simp only [totalPullback, totalRes]
    refine ((congrArg _ (overMap_comp _ _ _ _ _ _ x)).trans (overMap_comp _ _ _ _ _ _ x)).trans
      ((overMap_congr ?_ _ _ _ _ x).trans ((congrArg _ (overMap_comp _ _ _ _ _ _ x)).trans
        (overMap_comp _ _ _ _ _ _ x)).symm)
    rw [hl]
  exact (congrArg _ (LinearMap.rTensor_comp_apply V _ _ _).symm).trans
    ((LinearMap.rTensor_comp_apply V _ _ _).symm.trans
      ((LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext key)) s.1).trans
        ((LinearMap.rTensor_comp_apply V _ _ _).trans
          (congrArg _ (LinearMap.rTensor_comp_apply V _ _ _)))))

end AlgebraicGeometry.SchemeTorsor

end
