/-
The inclusion of a summand of a direct sum of objects of a bicategory is fully faithful.
-/
import Canon.Lemmas.Bicategory.DirectSum.ZeroComposite
import Canon.Lemmas.Bicategory.Presemisimple.Simple

/-!
# The inclusions of a direct sum are fully faithful

Let `ι : Y ⟶ X` and `π : X ⟶ Y` be 1-morphisms of a bicategory with `ι ≫ π` isomorphic to the
identity of `Y`, and let `π ≫ ι` be a summand of the identity 1-morphism of `X` whose complement
is killed by composition with `ι`.  Then `ι` is fully faithful.  This applies to the inclusions
of a direct sum of two objects of a bicategory whose compositions are additive: the first one is
fully faithful, so that a direct sum of two objects that are not zero is not a simple object.

## Main results

* `CategoryTheory.Bicategory.isFullyFaithful_of_retract`: the criterion.
* `CategoryTheory.Bicategory.BinaryDirectSum.isFullyFaithful_ι₁`: the first inclusion of a
  direct sum is fully faithful.
* `CategoryTheory.Bicategory.BinaryDirectSum.not_isSimple_pt`: a direct sum of two objects
  that are not zero is not simple.
-/

namespace CategoryTheory.Bicategory

open Limits

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section Retract

variable {X Y : B} {ι : Y ⟶ X} {π : X ⟶ Y}

/-- A 2-morphism between composites with `ι` is determined by its composite with `π`, when
`π ≫ ι` is a retract of the identity 1-morphism of `X` by maps `p` and `q` and composition with
`ι` takes the idempotent `p ≫ q` to an identity. -/
theorem eq_of_whiskerRight_eq (p : 𝟙 X ⟶ π ≫ ι) (q : π ≫ ι ⟶ 𝟙 X)
    (h : ∀ {a : B} (g : a ⟶ Y), (g ≫ ι) ◁ (p ≫ q) = 𝟙 _) {a : B} {g g' : a ⟶ Y}
    {σ σ' : g ≫ ι ⟶ g' ≫ ι} (hσ : σ ▷ π = σ' ▷ π) : σ = σ' := by
  have key : ∀ τ : g ≫ ι ⟶ g' ≫ ι, τ = (ρ_ _).inv ≫ (g ≫ ι) ◁ p ≫ (α_ _ _ _).inv ≫
      (τ ▷ π) ▷ ι ≫ (α_ _ _ _).hom ≫ (g' ≫ ι) ◁ q ≫ (ρ_ _).hom := by
    intro τ
    calc τ = (ρ_ _).inv ≫ τ ▷ 𝟙 X ≫ (ρ_ _).hom := whiskerRight_id_symm τ
      _ = (ρ_ _).inv ≫ (τ ▷ 𝟙 X ≫ (g' ≫ ι) ◁ p) ≫ (g' ≫ ι) ◁ q ≫ (ρ_ _).hom := by
        rw [Category.assoc, ← whiskerLeft_comp_assoc, h, Category.id_comp]
      _ = (ρ_ _).inv ≫ (g ≫ ι) ◁ p ≫ (α_ _ _ _).inv ≫
          (τ ▷ π) ▷ ι ≫ (α_ _ _ _).hom ≫ (g' ≫ ι) ◁ q ≫ (ρ_ _).hom := by
        rw [← whisker_exchange, whiskerRight_comp]
        simp only [Category.assoc]
  rw [key σ, key σ', hσ]

/-- If `ι ≫ π` is isomorphic to an identity 1-morphism, `π ≫ ι` is a retract of the identity
1-morphism of `X` and composition with `ι` takes the corresponding idempotent to an identity,
then `ι` is fully faithful. -/
theorem isFullyFaithful_of_retract (e : ι ≫ π ≅ 𝟙 Y) (p : 𝟙 X ⟶ π ≫ ι) (q : π ≫ ι ⟶ 𝟙 X)
    (h : ∀ {a : B} (g : a ⟶ Y), (g ≫ ι) ◁ (p ≫ q) = 𝟙 _) : IsFullyFaithful ι := fun a => by
  have hfull : (postcomp a ι ⋙ postcomp a π).Full :=
    Functor.Full.of_iso (associatorNatIsoLeft a ι π ≪≫ (postcomposing a Y Y).mapIso e ≪≫
      rightUnitorNatIso a Y).symm
  refine ⟨⟨fun {g g'} β => ?_⟩, faithful_postcomp_of_iso e a⟩
  obtain ⟨α, hα⟩ := (postcomp a ι ⋙ postcomp a π).map_surjective ((postcomp a π).map β)
  exact ⟨α, eq_of_whiskerRight_eq p q h hα⟩

end Retract

variable [∀ a b : B, Preadditive (a ⟶ b)]
  (hl : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h), f ◁ (η + θ) = f ◁ η + f ◁ θ)
  (hr : ∀ {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c), (η + θ) ▷ h = η ▷ h + θ ▷ h)

namespace BinaryDirectSum

variable {X₁ X₂ : B} (S : BinaryDirectSum X₁ X₂)

include hl hr

/-- If the compositions of a bicategory are additive, the first inclusion of a direct sum of two
objects is fully faithful. -/
theorem isFullyFaithful_ι₁ : IsFullyFaithful S.ι₁ := by
  refine isFullyFaithful_of_retract S.ιπ₁ (S.biconeIso.inv ≫ S.bicone.fst)
    (S.bicone.inl ≫ S.biconeIso.hom) fun {a} g => ?_
  have htot : (S.biconeIso.inv ≫ S.bicone.fst) ≫ S.bicone.inl ≫ S.biconeIso.hom +
      (S.biconeIso.inv ≫ S.bicone.snd) ≫ S.bicone.inr ≫ S.biconeIso.hom = 𝟙 (𝟙 S.pt) := by
    have h := IsBilimit.binary_total S.isBilimit
    calc _ = S.biconeIso.inv ≫ (S.bicone.fst ≫ S.bicone.inl + S.bicone.snd ≫ S.bicone.inr) ≫
          S.biconeIso.hom := by
          simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = 𝟙 (𝟙 S.pt) := by rw [h, Category.id_comp, Iso.inv_hom_id]
  have hZ : IsZero ((g ≫ S.ι₁) ≫ S.π₂ ≫ S.ι₂) :=
    (isZero_comp_right_of_add hl g (isZero_comp_left_of_add hr S.isZero_ι₁_π₂ S.ι₂)).of_iso
      (α_ g S.ι₁ (S.π₂ ≫ S.ι₂) ≪≫ whiskerLeftIso g (α_ S.ι₁ S.π₂ S.ι₂).symm)
  have h0 : (g ≫ S.ι₁) ◁ ((S.biconeIso.inv ≫ S.bicone.snd) ≫ S.bicone.inr ≫ S.biconeIso.hom) =
      0 := by
    rw [whiskerLeft_comp, hZ.eq_of_tgt ((g ≫ S.ι₁) ◁ (S.biconeIso.inv ≫ S.bicone.snd)) 0,
      zero_comp]
  have h1 := hl (g ≫ S.ι₁) ((S.biconeIso.inv ≫ S.bicone.fst) ≫ S.bicone.inl ≫ S.biconeIso.hom)
    ((S.biconeIso.inv ≫ S.bicone.snd) ≫ S.bicone.inr ≫ S.biconeIso.hom)
  rw [htot, whiskerLeft_id, h0, add_zero] at h1
  exact h1.symm

/-- If the compositions of a bicategory are additive, a direct sum of an object that is not a
zero object and of an object whose identity 1-morphism is not zero is not a simple object. -/
theorem not_isSimple_pt (h₁ : ¬IsZeroObject X₁) (h₂ : ¬IsZero (𝟙 X₂)) : ¬IsSimple S.pt := by
  intro hS
  rw [isSimple_iff_isEquivalence] at hS
  rcases hS.2 X₁ S.ι₁ (S.isFullyFaithful_ι₁ hl hr) with h | ⟨g, -, ⟨ε⟩⟩
  · exact h₁ h
  · have hZ : IsZero ((S.ι₂ ≫ g) ≫ S.ι₁ ≫ S.π₂) := isZero_comp_right_of_add hl _ S.isZero_ι₁_π₂
    exact h₂ (hZ.of_iso (S.ιπ₂.symm ≪≫
      whiskerRightIso ((ρ_ S.ι₂).symm ≪≫ whiskerLeftIso S.ι₂ ε.symm ≪≫ (α_ _ _ _).symm) S.π₂ ≪≫
        α_ _ _ _))

end BinaryDirectSum

end CategoryTheory.Bicategory
