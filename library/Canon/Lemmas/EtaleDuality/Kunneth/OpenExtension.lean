import Canon.Lemmas.EtaleDuality.Kunneth.Basic
import Canon.Lemmas.EtaleDuality.Kunneth.Shriek

/-!
# Exterior products of extensions of the constant sheaf

Let `j` and `j'` be the inclusions of two open subschemes of a scheme. We study the complex
`j'_! j'^* j_* κ`, for the constant étale sheaf `κ`. For smooth schemes over an algebraically closed
field, the exterior product of two such complexes is again such a complex.

## Main definitions

* `EtaleDuality.EtaleComplex.openExtension κ V V'`: the complex `j'_! j'^* j_* κ`.

## Main results

* `EtaleDuality.EtaleComplex.nonempty_openExtension_tensor_iso`: exterior products.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleComplex

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

section Field

variable (κ : Type u) [Field κ] {X Y : Scheme.{u}}

/-- Let `j` and `j'` be the inclusions of two open subschemes. This is the complex `j'_! j'^* j_* κ`
for the constant étale sheaf `κ` on the first one. -/
def openExtension (V V' : X.Opens) : EtaleComplex κ X :=
  (shriek κ V'.ι).obj ((pull κ V'.ι).obj ((push κ V.ι).obj (𝟙_ _)))

/-- The complex `j'_! j'^* j_* κ` is the tensor product of `j_* κ` and `j'_! κ`. -/
theorem nonempty_openExtension_iso (V V' : X.Opens) : Nonempty (openExtension κ V V' ≅
    (push κ V.ι).obj (𝟙_ _) ⊗ (shriek κ V'.ι).obj (𝟙_ _)) := by
  obtain ⟨e⟩ := nonempty_tensor_shriek_iso V'.ι ((push κ V.ι).obj (𝟙_ _)) (𝟙_ _)
  exact ⟨(shriek κ V'.ι).mapIso (ρ_ _).symm ≪≫ e.symm⟩

/-- Every complex is a direct image along an isomorphism. -/
theorem isIso_unit_of_isIso (j : Y ⟶ X) [IsIso j] : IsIso (pullPushAdj κ j).unit := by
  have (K : EtaleComplex κ X) : IsIso ((pullPushAdj κ j).unit.app K) :=
    (pullPushAdj κ j).isIso_unit_app_iff_mem_essImage.2 ⟨(push κ (inv j)).obj K,
      ⟨(pushComp (IsIso.inv_hom_id j)).app K ≪≫ (pushId κ).app K⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- Every complex is the extension by zero of its restriction to the whole scheme. -/
theorem nonempty_shriek_pull_top_iso (K : EtaleComplex κ X) :
    Nonempty ((shriek κ (⊤ : X.Opens).ι).obj ((pull κ (⊤ : X.Opens).ι).obj K) ≅ K) := by
  have : IsIso (⊤ : X.Opens).ι := inferInstanceAs (IsIso (Scheme.topIso X).hom)
  have := isIso_unit_of_isIso κ (⊤ : X.Opens).ι
  have h := (pullPushAdj κ (⊤ : X.Opens).ι).fullyFaithfulLOfIsIsoUnit
  have := h.full
  have := h.faithful
  exact ⟨(asIso (shriekPullAdj κ (⊤ : X.Opens).ι).counit).app K⟩

/-- The direct image of the constant sheaf from the whole scheme. -/
theorem nonempty_push_top_iso : Nonempty ((push κ (⊤ : X.Opens).ι).obj (𝟙_ _) ≅ 𝟙_ _) := by
  have : IsIso (⊤ : X.Opens).ι := inferInstanceAs (IsIso (Scheme.topIso X).hom)
  have := isIso_unit_of_isIso κ (⊤ : X.Opens).ι
  exact ⟨(push κ _).mapIso (pullUnitIso _).symm ≪≫
    (asIso (pullPushAdj κ (⊤ : X.Opens).ι).unit).symm.app _⟩

end Field

variable {F : Type u} [Field F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0)
  (κ : Type u) [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ] {X₁ X₂ W : Scheme.{u}} [IsNoetherian X₁]
  [IsNoetherian X₂] {s₁ : X₁ ⟶ Spec (.of F)} [Smooth s₁] {s₂ : X₂ ⟶ Spec (.of F)} [Smooth s₂]
  {p₁ : W ⟶ X₁} {p₂ : W ⟶ X₂} (sq : IsPullback p₁ p₂ s₁ s₂)

include hℓ sq

/-- The exterior product of two extensions of the constant sheaf is the extension of the constant
sheaf from the product of the open subschemes. -/
theorem nonempty_openExtension_tensor_iso (V₁ V₁' : X₁.Opens) (V₂ V₂' : X₂.Opens) :
    Nonempty ((pull κ p₁).obj (openExtension κ V₁ V₁') ⊗ (pull κ p₂).obj (openExtension κ V₂ V₂') ≅
      openExtension κ (p₁ ⁻¹ᵁ V₁ ⊓ p₂ ⁻¹ᵁ V₂) (p₁ ⁻¹ᵁ V₁' ⊓ p₂ ⁻¹ᵁ V₂')) := by
  have := isNoetherian_of_isOpenImmersion V₁.ι
  have := isNoetherian_of_isOpenImmersion V₂.ι
  obtain ⟨a₁⟩ := nonempty_openExtension_iso κ V₁ V₁'
  obtain ⟨a₂⟩ := nonempty_openExtension_iso κ V₂ V₂'
  obtain ⟨b₁⟩ := nonempty_pull_shriek_iso κ p₁ V₁'
  obtain ⟨b₂⟩ := nonempty_pull_shriek_iso κ p₂ V₂'
  obtain ⟨c⟩ := nonempty_shriek_tensor_shriek_iso κ (p₁ ⁻¹ᵁ V₁') (p₂ ⁻¹ᵁ V₂')
  obtain ⟨d⟩ := nonempty_push_tensor_push_iso hℓ sq (isConstructible_unit κ V₁)
    (isConstructible_unit κ V₂) (isPullback_morphismRestrict p₁ V₁)
      (isPullback_morphismRestrict p₂ V₂) (isPullback_opens_inf _ _)
  obtain ⟨e⟩ := nonempty_openExtension_iso κ (p₁ ⁻¹ᵁ V₁ ⊓ p₂ ⁻¹ᵁ V₂) (p₁ ⁻¹ᵁ V₁' ⊓ p₂ ⁻¹ᵁ V₂')
  rw [Scheme.homOfLE_ι] at d
  exact ⟨(((pull κ p₁).mapIso a₁ ≪≫ pullTensorIso _ _ _) ⊗ᵢ
    ((pull κ p₂).mapIso a₂ ≪≫ pullTensorIso _ _ _)) ≪≫
      ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩ ≪≫
        ((d ≪≫ (push κ _).mapIso ((pullUnitIso _ ⊗ᵢ pullUnitIso _) ≪≫ λ_ _)) ⊗ᵢ
          ((b₁ ⊗ᵢ b₂) ≪≫ c)) ≪≫ e.symm⟩

end EtaleDuality.EtaleComplex
