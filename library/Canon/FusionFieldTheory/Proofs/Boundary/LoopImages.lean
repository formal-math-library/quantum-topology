/-
Two images of a cell into a composite across a change of the middle object.
-/
import Canon.FusionFieldTheory.Proofs.Extension.MatesArrows

/-!
# Cells into composites with two images

A pseudofunctor carries a cell `k ⟶ g ≫ g'` to one between named images. If the middle object of
the composite is changed along a 1-morphism `η`, the named image changes by the images of the two
comparisons. So when two pseudofunctors give a cell and its change equal named images and the first
carries `η` to the identity, the image absorbs the second image of `η`: it is fixed by letting it
out of the second factor and absorbing it in the first. Two different images differ by this.

## Main definitions and results

* `FusionFieldTheory.Boundary.imageInto`: the named image.
* `FusionFieldTheory.Boundary.imageInto_changeMiddle`: the change of the middle object.
* `FusionFieldTheory.Boundary.exists_absorption`: two images give an absorption.
-/

open CategoryTheory Bicategory
open FusionFieldTheory.Extension (homImage homImageComp)

noncomputable section

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace FusionFieldTheory.Boundary

variable {L : Type u₁} [Bicategory.{w₁, v₁} L] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  (F : Pseudofunctor L B) {a b b' c : L} {a₀ b₀ b₀' c₀ : B} (ha : F.obj a = a₀)
  (hb : F.obj b = b₀) (hb' : F.obj b' = b₀') (hc : F.obj c = c₀)

/-- The image of a cell into a composite, between named images. -/
def imageInto {k : a ⟶ c} {g : a ⟶ b} {g' : b ⟶ c} {k₀ : a₀ ⟶ c₀} {g₀ : a₀ ⟶ b₀}
    {g₀' : b₀ ⟶ c₀} (ik : (homImage F ha hc).obj k ≅ k₀) (ig : (homImage F ha hb).obj g ≅ g₀)
    (ig' : (homImage F hb hc).obj g' ≅ g₀') (Θ : k ⟶ g ≫ g') : k₀ ⟶ g₀ ≫ g₀' :=
  ik.inv ≫ (homImage F ha hc).map Θ ≫ (homImageComp F ha hb hc g g').hom ≫
    ig.hom ▷ (homImage F hb hc).obj g' ≫ g₀ ◁ ig'.hom

/-- Every cell between named images is one, when the images of cells are all of them. -/
theorem imageInto_surjective {k : a ⟶ c} {g : a ⟶ b} {g' : b ⟶ c} {k₀ : a₀ ⟶ c₀}
    {g₀ : a₀ ⟶ b₀} {g₀' : b₀ ⟶ c₀} (ik : (homImage F ha hc).obj k ≅ k₀)
    (ig : (homImage F ha hb).obj g ≅ g₀) (ig' : (homImage F hb hc).obj g' ≅ g₀')
    [(homImage F ha hc).Full] : Function.Surjective (imageInto F ha hb hc ik ig ig') := fun ξ ↦ by
  obtain ⟨Θ, hΘ⟩ := (homImage F ha hc).map_surjective (ik.hom ≫ ξ ≫
    (homImageComp F ha hb hc g g' ≪≫ whiskerRightIso ig _ ≪≫ whiskerLeftIso g₀ ig').inv)
  exact ⟨Θ, by simp [imageInto, hΘ]⟩

variable {η : b' ⟶ b} {f : b₀' ⟶ b₀} (iη : (homImage F hb' hb).obj η ≅ f)

/-- The image of a cell which absorbs `η` from the right. -/
def imageAbsorbRight {v : a ⟶ b'} {g : a ⟶ b} {v₀ : a₀ ⟶ b₀'} {g₀ : a₀ ⟶ b₀}
    (iv : (homImage F ha hb').obj v ≅ v₀) (ig : (homImage F ha hb).obj g ≅ g₀) (φ : v ≫ η ≅ g) :
    v₀ ≫ f ≅ g₀ :=
  whiskerLeftIso v₀ iη.symm ≪≫ whiskerRightIso iv.symm _ ≪≫
    (homImageComp F ha hb' hb v η).symm ≪≫ (homImage F ha hb).mapIso φ ≪≫ ig

/-- The image of a cell which lets `η` out on the left. -/
def imageAbsorbLeft {w : b' ⟶ c} {g' : b ⟶ c} {w₀ : b₀' ⟶ c₀} {g₀' : b₀ ⟶ c₀}
    (iw : (homImage F hb' hc).obj w ≅ w₀) (ig' : (homImage F hb hc).obj g' ≅ g₀')
    (ψ : w ≅ η ≫ g') : w₀ ≅ f ≫ g₀' :=
  iw.symm ≪≫ (homImage F hb' hc).mapIso ψ ≪≫ homImageComp F hb' hb hc η g' ≪≫
    whiskerRightIso iη _ ≪≫ whiskerLeftIso f ig'

private theorem changeMiddle_aux {η : b' ⟶ b} {k : a ⟶ c} {g : a ⟶ b} {g' : b ⟶ c}
    {v : a ⟶ b'} {w : b' ⟶ c} {f : F.obj b' ⟶ F.obj b} (iη : F.map η ≅ f)
    {k₀ : F.obj a ⟶ F.obj c} {g₀ : F.obj a ⟶ F.obj b} {g₀' : F.obj b ⟶ F.obj c}
    {v₀ : F.obj a ⟶ F.obj b'} {w₀ : F.obj b' ⟶ F.obj c} (ik : F.map k ≅ k₀) (ig : F.map g ≅ g₀)
    (ig' : F.map g' ≅ g₀') (iv : F.map v ≅ v₀) (iw : F.map w ≅ w₀) (φ : v ≫ η ≅ g)
    (ψ : w ≅ η ≫ g') (Θ : k ⟶ g ≫ g') :
    ik.inv ≫ F.map₂ (Θ ≫ φ.inv ▷ g' ≫ (α_ v η g').hom ≫ v ◁ ψ.inv) ≫ (F.mapComp v w).hom ≫
        iv.hom ▷ F.map w ≫ v₀ ◁ iw.hom =
      (ik.inv ≫ F.map₂ Θ ≫ (F.mapComp g g').hom ≫ ig.hom ▷ F.map g' ≫ g₀ ◁ ig'.hom) ≫
        (whiskerLeftIso v₀ iη.symm ≪≫ whiskerRightIso iv.symm (F.map η) ≪≫ (F.mapComp v η).symm ≪≫
            F.map₂Iso φ ≪≫ ig).inv ▷ g₀' ≫
          (α_ v₀ f g₀').hom ≫
            v₀ ◁ (iw.symm ≪≫ F.map₂Iso ψ ≪≫ F.mapComp η g' ≪≫ whiskerRightIso iη (F.map g') ≪≫
              whiskerLeftIso f ig').inv := by
  simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator,
    Category.assoc, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_inv, comp_whiskerRight, whiskerLeft_comp]
  simp [whisker_exchange_assoc]
  rw [← whiskerLeft_comp_assoc v₀ (iη.hom ▷ g₀'), ← whisker_exchange]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_whiskerRight_assoc]
  rw [← associator_naturality_right_assoc (F.map v), Iso.hom_inv_id_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc v₀,
    whiskerLeft_whiskerLeft_hom_inv_assoc]

/-- **The change of the middle object** carries named images as the images of its two
comparisons do. -/
theorem imageInto_changeMiddle {k : a ⟶ c} {g : a ⟶ b} {g' : b ⟶ c} {v : a ⟶ b'} {w : b' ⟶ c}
    {k₀ : a₀ ⟶ c₀} {g₀ : a₀ ⟶ b₀} {g₀' : b₀ ⟶ c₀} {v₀ : a₀ ⟶ b₀'} {w₀ : b₀' ⟶ c₀}
    (ik : (homImage F ha hc).obj k ≅ k₀) (ig : (homImage F ha hb).obj g ≅ g₀)
    (ig' : (homImage F hb hc).obj g' ≅ g₀') (iv : (homImage F ha hb').obj v ≅ v₀)
    (iw : (homImage F hb' hc).obj w ≅ w₀) (φ : v ≫ η ≅ g) (ψ : w ≅ η ≫ g') (Θ : k ⟶ g ≫ g') :
    imageInto F ha hb' hc ik iv iw (Θ ≫ φ.inv ▷ g' ≫ (α_ v η g').hom ≫ v ◁ ψ.inv) =
      imageInto F ha hb hc ik ig ig' Θ ≫
        (imageAbsorbRight F ha hb hb' iη iv ig φ).inv ▷ g₀' ≫ (α_ v₀ f g₀').hom ≫
          v₀ ◁ (imageAbsorbLeft F hb hb' hc iη iw ig' ψ).inv := by
  subst ha hb hb' hc
  exact changeMiddle_aux F iη ik ig ig' iv iw φ ψ Θ

/-- **Two images give an absorption.** If the changes of two named images along the two images of
`η` are equal and the first image of `η` is the identity, then the second named image is the first
followed by letting the second image of `η` out of the second factor and absorbing it in the
first, through cells which only depend on the comparisons. -/
theorem exists_absorption {a₀ b₀ c₀ : B} {u₀ : a₀ ⟶ b₀} {u₀' : b₀ ⟶ c₀} {e f : b₀ ⟶ b₀}
    (φ₀ : u₀ ≫ e ≅ u₀) (φ₁ : u₀ ≫ f ≅ u₀) (ψ₀ : u₀' ≅ e ≫ u₀') (ψ₁ : u₀' ≅ f ≫ u₀')
    (he : e ≅ 𝟙 b₀) :
    ∃ (φ : u₀ ≫ f ≅ u₀) (ψ : u₀' ≅ f ≫ u₀'), ∀ {k₀ : a₀ ⟶ c₀} (θ θ' : k₀ ⟶ u₀ ≫ u₀'),
      θ ≫ φ₀.inv ▷ u₀' ≫ (α_ u₀ e u₀').hom ≫ u₀ ◁ ψ₀.inv =
          θ' ≫ φ₁.inv ▷ u₀' ≫ (α_ u₀ f u₀').hom ≫ u₀ ◁ ψ₁.inv →
        θ ≫ u₀ ◁ ψ.hom ≫ (α_ u₀ f u₀').inv ≫ φ.hom ▷ u₀' = θ' := by
  let a : u₀ ≅ u₀ := φ₀.symm ≪≫ whiskerLeftIso u₀ he ≪≫ ρ_ u₀
  let b : u₀' ≅ u₀' := (λ_ u₀').symm ≪≫ whiskerRightIso he.symm u₀' ≪≫ ψ₀.symm
  refine ⟨whiskerRightIso a f ≪≫ φ₁, b ≪≫ ψ₁, fun {k₀} θ θ' h ↦ ?_⟩
  have h₀ : φ₀.inv ▷ u₀' ≫ (α_ u₀ e u₀').hom ≫ u₀ ◁ ψ₀.inv = a.hom ▷ u₀' ≫ u₀ ◁ b.hom := by
    simp [a, b]
  have h₁ : a.hom ▷ u₀' ≫ u₀ ◁ b.hom ≫ u₀ ◁ ψ₁.hom ≫ (α_ u₀ f u₀').inv ≫ φ₁.hom ▷ u₀' =
      u₀ ◁ (b.hom ≫ ψ₁.hom) ≫ (α_ u₀ f u₀').inv ≫ (a.hom ▷ f ≫ φ₁.hom) ▷ u₀' := by
    rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  rw [h₀] at h
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  rw [← h₁, reassoc_of% h]
  simp

end FusionFieldTheory.Boundary
