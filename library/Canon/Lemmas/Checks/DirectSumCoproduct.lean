/-
In a locally additive 2-category direct sums are coproducts.
-/
import Canon.Lemmas.Bicategory.DirectSum.Coproduct

/-!
# Finite direct sums are finite coproducts

Douglas and Reutter call a linear 2-category additive when it is locally additive and has a zero
object and direct sums; direct sums are given by inclusions and projections with equations up to
isomorphism.  They remark that zero objects and direct sums are colimits.  This file proves it for
the definition of the library: restriction along the two inclusions of a direct sum is an
equivalence from the 1-morphisms out of the sum to the pairs of 1-morphisms out of the summands,
and a locally additive 2-category has finite direct sums exactly when it has finite coproducts.

## Main results

* `isEquivalence_restrict`: a direct sum is a coproduct.
* `hasFiniteDirectSums_iff`: finite direct sums are finite coproducts.
-/

universe w v u

namespace Checks.DirectSumCoproduct

open CategoryTheory Bicategory Limits

variable {B : Type u} [Bicategory.{w, v} B]

/-- Restriction of 1-morphisms out of `P` along two 1-morphisms into `P`. -/
def restrict {X₁ X₂ P : B} (ι₁ : X₁ ⟶ P) (ι₂ : X₂ ⟶ P) (Y : B) :
    (P ⟶ Y) ⥤ (X₁ ⟶ Y) × (X₂ ⟶ Y) :=
  (precomp Y ι₁).prod' (precomp Y ι₂)

/-- Composition with `π` before is faithful on 2-morphisms when some `ι ≫ π` is isomorphic to an
identity. -/
theorem eq_of_whiskerLeft_eq {X P Y : B} {ι : X ⟶ P} {π : P ⟶ X} (e : ι ≫ π ≅ 𝟙 X)
    {h h' : X ⟶ Y} {ψ ψ' : h ⟶ h'} (hψ : π ◁ ψ = π ◁ ψ') : ψ = ψ' := by
  have h1 : (ι ≫ π) ◁ ψ = (ι ≫ π) ◁ ψ' := by
    rw [comp_whiskerLeft, comp_whiskerLeft, hψ]
  have h2 : 𝟙 X ◁ ψ = 𝟙 X ◁ ψ' := by
    rw [← cancel_epi (e.hom ▷ h), ← whisker_exchange, ← whisker_exchange, h1]
  simpa [id_whiskerLeft] using h2

variable [∀ a b : B, Preadditive (a ⟶ b)]

section Sum

variable {X₁ X₂ : B} (S : BinaryDirectSum X₁ X₂) {Y : B} {g g' : S.pt ⟶ Y}

/-- Two 2-morphisms between the restrictions of `g` and `g'` to the summands, put together on the
direct sum of the two composites `πᵢ ≫ ιᵢ`. -/
def glue (φ₁ : S.ι₁ ≫ g ⟶ S.ι₁ ≫ g') (φ₂ : S.ι₂ ≫ g ⟶ S.ι₂ ≫ g') :
    S.bicone.pt ≫ g ⟶ S.bicone.pt ≫ g' :=
  S.bicone.fst ▷ g ≫ ((α_ _ _ _).hom ≫ S.π₁ ◁ φ₁ ≫ (α_ _ _ _).inv) ≫ S.bicone.inl ▷ g' +
    S.bicone.snd ▷ g ≫ ((α_ _ _ _).hom ≫ S.π₂ ◁ φ₂ ≫ (α_ _ _ _).inv) ≫ S.bicone.inr ▷ g'

variable [IsLocallyAdditive B]

/-- The restrictions of a 2-morphism glue to it. -/
theorem glue_whiskerLeft (θ : g ⟶ g') :
    glue S (S.ι₁ ◁ θ) (S.ι₂ ◁ θ) = S.bicone.pt ◁ θ := by
  have hr := @IsLocallyAdditive.add_whiskerRight B _ _ _
  have h₁ : (α_ S.π₁ S.ι₁ g).hom ≫ S.π₁ ◁ S.ι₁ ◁ θ ≫ (α_ S.π₁ S.ι₁ g').inv =
      (S.π₁ ≫ S.ι₁) ◁ θ := by simp
  have h₂ : (α_ S.π₂ S.ι₂ g).hom ≫ S.π₂ ◁ S.ι₂ ◁ θ ≫ (α_ S.π₂ S.ι₂ g').inv =
      (S.π₂ ≫ S.ι₂) ◁ θ := by simp
  rw [glue, h₁, h₂, ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← Preadditive.comp_add,
    ← comp_whiskerRight, ← comp_whiskerRight, ← hr, IsBilimit.binary_total S.isBilimit,
    id_whiskerRight, Category.comp_id]

/-- Gluing is injective. -/
theorem eq_of_glue_eq {φ₁ φ₁' : S.ι₁ ≫ g ⟶ S.ι₁ ≫ g'} {φ₂ φ₂' : S.ι₂ ≫ g ⟶ S.ι₂ ≫ g'}
    (h : glue S φ₁ φ₂ = glue S φ₁' φ₂') : φ₁ = φ₁' ∧ φ₂ = φ₂' := by
  have hz := @zero_whiskerRight_of_add B _ _ (@IsLocallyAdditive.add_whiskerRight B _ _ _)
  have key : ∀ (φ₁ : S.ι₁ ≫ g ⟶ S.ι₁ ≫ g') (φ₂ : S.ι₂ ≫ g ⟶ S.ι₂ ≫ g'),
      S.bicone.inl ▷ g ≫ glue S φ₁ φ₂ ≫ S.bicone.fst ▷ g' =
          (α_ _ _ _).hom ≫ S.π₁ ◁ φ₁ ≫ (α_ _ _ _).inv ∧
        S.bicone.inr ▷ g ≫ glue S φ₁ φ₂ ≫ S.bicone.snd ▷ g' =
          (α_ _ _ _).hom ≫ S.π₂ ◁ φ₂ ≫ (α_ _ _ _).inv := by
    intro φ₁ φ₂
    constructor <;>
      simp [glue, ← comp_whiskerRight, ← comp_whiskerRight_assoc, hz]
  constructor
  · refine eq_of_whiskerLeft_eq S.ιπ₁ ?_
    have := (key φ₁ φ₂).1.symm.trans ((congrArg (fun t => S.bicone.inl ▷ g ≫ t ≫
      S.bicone.fst ▷ g') h).trans (key φ₁' φ₂').1)
    simpa using this
  · refine eq_of_whiskerLeft_eq S.ιπ₂ ?_
    have := (key φ₁ φ₂).2.symm.trans ((congrArg (fun t => S.bicone.inr ▷ g ≫ t ≫
      S.bicone.snd ▷ g') h).trans (key φ₁' φ₂').2)
    simpa using this

/-- The 2-morphism with given restrictions to the summands. -/
def lift (φ₁ : S.ι₁ ≫ g ⟶ S.ι₁ ≫ g') (φ₂ : S.ι₂ ≫ g ⟶ S.ι₂ ≫ g') : g ⟶ g' :=
  (λ_ g).inv ≫ S.biconeIso.inv ▷ g ≫ glue S φ₁ φ₂ ≫ S.biconeIso.hom ▷ g' ≫ (λ_ g').hom

/-- A 2-morphism is the lift of its restrictions. -/
theorem lift_whiskerLeft (θ : g ⟶ g') : lift S (S.ι₁ ◁ θ) (S.ι₂ ◁ θ) = θ := by
  rw [lift, glue_whiskerLeft, whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id]
  simp

/-- **A direct sum is a coproduct**: restriction along the two inclusions is an equivalence from the
1-morphisms out of the sum to the pairs of 1-morphisms out of the summands. -/
theorem isEquivalence_restrict (Y : B) : (restrict S.ι₁ S.ι₂ Y).IsEquivalence := by
  have hl := @IsLocallyAdditive.whiskerLeft_add B _ _ _
  have hr := @IsLocallyAdditive.add_whiskerRight B _ _ _
  have (a b : B) : HasBinaryBiproducts (a ⟶ b) := hasBinaryBiproducts_of_finite_biproducts _
  refine { faithful := ⟨fun {g g'} θ θ' h => ?_⟩, full := ⟨fun {g g'} φ => ?_⟩, essSurj := ⟨?_⟩ }
  · rw [← lift_whiskerLeft S θ, ← lift_whiskerLeft S θ']
    exact congrArg₂ (lift S) (congrArg Prod.fst h) (congrArg Prod.snd h)
  · obtain ⟨θ, hθ⟩ : ∃ θ, θ = lift S φ.1 φ.2 := ⟨_, rfl⟩
    have h := (lift_whiskerLeft S θ).trans hθ
    simp only [lift, cancel_epi, ← Category.assoc, cancel_mono] at h
    obtain ⟨h₁, h₂⟩ := eq_of_glue_eq S h
    exact ⟨θ, Prod.ext h₁ h₂⟩
  · rintro ⟨f₁, f₂⟩
    have k₁ : S.ι₁ ≫ ((S.π₁ ≫ f₁) ⊞ (S.π₂ ≫ f₂)) ≅ f₁ :=
      whiskerLeftBiprodIso hl S.ι₁ _ _ ≪≫
        (isoBiprodZero ((isZero_comp_left_of_add hr S.isZero_ι₁_π₂ f₂).of_iso
          (α_ _ _ _).symm)).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso S.ιπ₁ f₁ ≪≫ λ_ _
    have k₂ : S.ι₂ ≫ ((S.π₁ ≫ f₁) ⊞ (S.π₂ ≫ f₂)) ≅ f₂ :=
      whiskerLeftBiprodIso hl S.ι₂ _ _ ≪≫ biprod.braiding _ _ ≪≫
        (isoBiprodZero ((isZero_comp_left_of_add hr S.isZero_ι₂_π₁ f₁).of_iso
          (α_ _ _ _).symm)).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso S.ιπ₂ f₂ ≪≫ λ_ _
    exact ⟨_, ⟨Iso.prod k₁ k₂⟩⟩

end Sum

/-- **Finite direct sums are finite coproducts.**  A locally additive 2-category has a zero object
and direct sums exactly when it has an object with just one 1-morphism to every object, up to unique
isomorphism, and coproducts of any two objects. -/
theorem hasFiniteDirectSums_iff [IsLocallyAdditive B] :
    HasFiniteDirectSums B ↔
      (∃ Z : B, ∀ Y : B, Nonempty ((Z ⟶ Y) ≌ Discrete PUnit.{1})) ∧
        ∀ X₁ X₂ : B, ∃ (P : B) (ι₁ : X₁ ⟶ P) (ι₂ : X₂ ⟶ P),
          ∀ Y, (restrict ι₁ ι₂ Y).IsEquivalence := by
  have hr := @IsLocallyAdditive.add_whiskerRight B _ _ _
  refine ⟨fun h => ⟨?_, fun X₁ X₂ => ?_⟩, fun ⟨⟨Z, hZ⟩, h⟩ => ⟨⟨Z, ?_⟩, fun X₁ X₂ => ?_⟩⟩
  · obtain ⟨Z, hZ⟩ := h.exists_isZero
    have hz : ∀ {Y : B} (g : Z ⟶ Y), IsZero g := fun g =>
      (isZero_comp_left_of_add hr hZ g).of_iso (λ_ g).symm
    refine ⟨Z, fun Y => (equiv_punit_iff_unique _).2 ⟨?_, fun g g' => (hz g).unique_to g'⟩⟩
    obtain ⟨g, -⟩ := Limits.HasZeroObject.zero (C := Z ⟶ Y)
    exact ⟨g⟩
  · obtain ⟨S⟩ := h.nonempty_binaryDirectSum X₁ X₂
    exact ⟨S.pt, S.ι₁, S.ι₂, isEquivalence_restrict S⟩
  · have hu := ((equiv_punit_iff_unique _).1 (hZ Z)).2 (𝟙 Z) (𝟙 Z)
    exact (IsZero.iff_id_eq_zero _).2 ((hu.some.eq_default _).trans (hu.some.eq_default _).symm)
  · obtain ⟨P, ι₁, ι₂, hP⟩ := h X₁ X₂
    refine nonempty_binaryDirectSum_of_coproduct ι₁ ι₂ (fun {Y} f₁ f₂ => ?_)
      fun {Y} g g' ⟨k₁⟩ ⟨k₂⟩ => ?_
    · have := hP Y
      let e := (restrict ι₁ ι₂ Y).objObjPreimageIso (f₁, f₂)
      exact ⟨_, ⟨(CategoryTheory.Prod.fst _ _).mapIso e⟩, ⟨(CategoryTheory.Prod.snd _ _).mapIso e⟩⟩
    · have := hP Y
      exact ⟨(restrict ι₁ ι₂ Y).preimageIso (Iso.prod k₁ k₂)⟩

end Checks.DirectSumCoproduct
