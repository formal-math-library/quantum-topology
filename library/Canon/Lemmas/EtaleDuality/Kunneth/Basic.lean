import Canon.Lemmas.EtaleDuality.Kunneth.Locality
import Canon.Lemmas.EtaleDuality.OpenConstructible

/-!
# The Künneth formula for open immersions

Let `κ` be a finite field of characteristic `ℓ`, and `F` an algebraically closed field in which `ℓ`
is invertible. Let `U₁` and `U₂` be open subschemes of smooth noetherian schemes `X₁` and `X₂` over
`F`. The exterior product of the derived direct images of constructible complexes on `U₁` and `U₂`
is the direct image of their exterior product on `U₁ × U₂`.

## Main results

* `EtaleDuality.EtaleComplex.nonempty_kunneth_iso`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open DerivedCategory ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleComplex

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

/-- The product of morphisms to `X₁` and `X₂` is the intersection of their base changes to the
product of `X₁` and `X₂`. -/
theorem exists_isPullback_of_product {𝒞 : Type*} [Category* 𝒞] [HasPullbacks 𝒞]
    {S X₁ X₂ U₁ U₂ V W : 𝒞} {s₁ : X₁ ⟶ S} {s₂ : X₂ ⟶ S} {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} {p₁ : W ⟶ X₁}
    {p₂ : W ⟶ X₂} (sq : IsPullback p₁ p₂ s₁ s₂) {q₁ : V ⟶ U₁} {q₂ : V ⟶ U₂}
    (sq' : IsPullback q₁ q₂ (j₁ ≫ s₁) (j₂ ≫ s₂)) {j : V ⟶ W} (h₁ : j ≫ p₁ = q₁ ≫ j₁)
    (h₂ : j ≫ p₂ = q₂ ≫ j₂) :
    ∃ (V₁ V₂ : 𝒞) (a₁ : V₁ ⟶ U₁) (J₁ : V₁ ⟶ W) (a₂ : V₂ ⟶ U₂) (J₂ : V₂ ⟶ W) (i₁ : V ⟶ V₁)
      (i₂ : V ⟶ V₂), IsPullback a₁ J₁ j₁ p₁ ∧ IsPullback a₂ J₂ j₂ p₂ ∧ IsPullback i₁ i₂ J₁ J₂ ∧
        i₁ ≫ J₁ = j ∧ i₁ ≫ a₁ = q₁ ∧ i₂ ≫ a₂ = q₂ := by
  have sq₁ := IsPullback.of_hasPullback j₁ p₁
  have sq₂ := IsPullback.of_hasPullback j₂ p₂
  obtain ⟨i₁, e₁, e₁'⟩ := pullback.lift' q₁ j h₁.symm
  obtain ⟨i₂, e₂, e₂'⟩ := pullback.lift' q₂ j h₂.symm
  refine ⟨_, _, _, _, _, _, i₁, i₂, sq₁, sq₂, ?_, e₁', e₁, e₂⟩
  have h₃ : IsPullback i₁ q₂ (pullback.snd j₁ p₁ ≫ p₂) j₂ :=
    .of_right (e₁ ▸ sq') (by rw [← Category.assoc, e₁', h₂]) (sq₁.paste_vert sq)
  exact (IsPullback.of_right (e₂ ▸ h₃.flip) (e₂'.trans e₁'.symm) sq₂).flip

variable {F : Type u} [Field F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0)
  {κ : Type u} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ] {X₁ X₂ U₁ U₂ V W : Scheme.{u}}

include hℓ

variable [IsNoetherian X₁] [IsNoetherian X₂] {s₁ : X₁ ⟶ Spec (.of F)} [Smooth s₁]
  {s₂ : X₂ ⟶ Spec (.of F)} [Smooth s₂] {j₁ : U₁ ⟶ X₁} [IsOpenImmersion j₁] {j₂ : U₂ ⟶ X₂}
  [IsOpenImmersion j₂] {p₁ : W ⟶ X₁} {p₂ : W ⟶ X₂} (sq : IsPullback p₁ p₂ s₁ s₂)
  {K₁ : EtaleComplex κ U₁} (hK₁ : K₁.IsConstructible) {K₂ : EtaleComplex κ U₂}
  (hK₂ : K₂.IsConstructible)

include sq hK₁ hK₂

/-- The exterior product of two direct images from open subschemes is a direct image from the
intersection of their preimages. -/
theorem nonempty_push_tensor_push_iso {V₁ V₂ : Scheme.{u}} {a₁ : V₁ ⟶ U₁} {J₁ : V₁ ⟶ W}
    {a₂ : V₂ ⟶ U₂} {J₂ : V₂ ⟶ W} {i₁ : V ⟶ V₁} {i₂ : V ⟶ V₂} (sq₁ : IsPullback a₁ J₁ j₁ p₁)
    (sq₂ : IsPullback a₂ J₂ j₂ p₂) (sq₃ : IsPullback i₁ i₂ J₁ J₂) :
    Nonempty ((pull κ p₁).obj ((push κ j₁).obj K₁) ⊗ (pull κ p₂).obj ((push κ j₂).obj K₂) ≅
      (push κ (i₁ ≫ J₁)).obj ((pull κ (i₁ ≫ a₁)).obj K₁ ⊗ (pull κ (i₂ ≫ a₂)).obj K₂)) := by
  have hj₁ := hK₁.push_of_smooth hℓ s₁ j₁
  have hj₂ := hK₂.push_of_smooth hℓ s₂ j₂
  have : IsOpenImmersion J₁ := MorphismProperty.of_isPullback sq₁ ‹_›
  have : IsOpenImmersion J₂ := MorphismProperty.of_isPullback sq₂ ‹_›
  have : IsOpenImmersion i₁ := MorphismProperty.of_isPullback sq₃.flip ‹_›
  have k₁ := isConstructible_le_externalLocal (s := s₂) hℓ ⟨K₁, ⟨Iso.refl _⟩⟩ _ hj₂ sq sq₁
  have k₂ := isConstructible_le_externalLocal (s := s₁) hℓ ⟨K₂, ⟨Iso.refl _⟩⟩ _ hj₁ sq.flip sq₂
  have := (pullPushAdj κ (i₁ ≫ J₁)).isIso_unit_app_iff_mem_essImage.2 (essImage_push_of_isPullback
    sq₃ (ObjectProperty.prop_of_iso _ (β_ _ _) k₁) k₂)
  have h₁ : (i₁ ≫ J₁) ≫ p₁ = (i₁ ≫ a₁) ≫ j₁ := by rw [Category.assoc, ← sq₁.w, Category.assoc]
  have h₂ : (i₁ ≫ J₁) ≫ p₂ = (i₂ ≫ a₂) ≫ j₂ := by
    rw [sq₃.w, Category.assoc, ← sq₂.w, Category.assoc]
  exact ⟨asIso ((pullPushAdj κ (i₁ ≫ J₁)).unit.app _) ≪≫ (push κ (i₁ ≫ J₁)).mapIso
    (pullTensorIso _ _ _ ≪≫
      ((((pullComp h₁).symm ≪≫ pullComp rfl).app _ ≪≫
          (pull κ (i₁ ≫ a₁)).mapIso (asIso ((pullPushAdj κ j₁).counit.app K₁))) ⊗ᵢ
        (((pullComp h₂).symm ≪≫ pullComp rfl).app _ ≪≫
          (pull κ (i₂ ≫ a₂)).mapIso (asIso ((pullPushAdj κ j₂).counit.app K₂)))))⟩

/-- **The Künneth formula** for open immersions. -/
theorem nonempty_kunneth_iso {q₁ : V ⟶ U₁} {q₂ : V ⟶ U₂}
    (sq' : IsPullback q₁ q₂ (j₁ ≫ s₁) (j₂ ≫ s₂)) {j : V ⟶ W} (h₁ : j ≫ p₁ = q₁ ≫ j₁)
    (h₂ : j ≫ p₂ = q₂ ≫ j₂) :
    Nonempty ((pull κ p₁).obj ((push κ j₁).obj K₁) ⊗ (pull κ p₂).obj ((push κ j₂).obj K₂) ≅
      (push κ j).obj ((pull κ q₁).obj K₁ ⊗ (pull κ q₂).obj K₂)) := by
  obtain ⟨V₁, V₂, a₁, J₁, a₂, J₂, i₁, i₂, sq₁, sq₂, sq₃, rfl, rfl, rfl⟩ :=
    exists_isPullback_of_product sq sq' h₁ h₂
  exact nonempty_push_tensor_push_iso hℓ sq hK₁ hK₂ sq₁ sq₂ sq₃

end EtaleDuality.EtaleComplex
