import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.Framed.CellUnion
import Canon.Lemmas.CobordismLow.Sum
import Canon.Lemmas.CobordismLow.WhiskerLeft
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Disjoint union as a pseudofunctor

Disjoint union commutes strictly with composition once the summands have equal lengths, and two
bordisms with one surface are isomorphic, so disjoint union is a pseudofunctor in two variables.

## Main definitions

* `CobordismLow.FramedTwoCell.disjUnionIso`: disjoint union of invertible 2-cells.
* `CobordismLow.FramedPoints.compDisjUnionIso`: disjoint union commutes with composition.
* `CobordismLow.FramedPoints.tensorFunctor`: disjoint union as a pseudofunctor.
-/

open CategoryTheory

noncomputable section

namespace CobordismLow

variable {X X' Y Y' Z Z' W W' : FramedPoints}

namespace FramedTwoCell

variable {M N P : FramedBordism X Y} {M' N' P' : FramedBordism X' Y'}

/-- Disjoint union respects vertical composition. -/
theorem disjUnion_comp (x : M ⟶ N) (y : N ⟶ P) (x' : M' ⟶ N') (y' : N' ⟶ P') :
    disjUnion (x ≫ y) (x' ≫ y') =
      disjUnion x x' ≫ disjUnion y y' := by
  obtain ⟨S, rfl⟩ := exists_rep x
  obtain ⟨T, rfl⟩ := exists_rep y
  obtain ⟨S', rfl⟩ := exists_rep x'
  obtain ⟨T', rfl⟩ := exists_rep y'
  obtain ⟨U, U', hU, hU', hUU⟩ := FramedTwoBordism.exists_isVertComp_disjUnion S T S' T'
  show ((mk S).vcomp (mk T)).disjUnion ((mk S').vcomp (mk T')) =
    ((mk S).disjUnion (mk S')).vcomp ((mk T).disjUnion (mk T'))
  simp only [disjUnion_mk, vcomp_mk hU, vcomp_mk hU', vcomp_mk hUU]

/-- The disjoint union of invertible 2-cells. -/
def disjUnionIso (e : M ≅ N) (e' : M' ≅ N') : M.disjUnion M' ≅ N.disjUnion N' where
  hom := disjUnion e.hom e'.hom
  inv := disjUnion e.inv e'.inv
  hom_inv_id := (disjUnion_comp _ _ _ _).symm.trans
    (by rw [e.hom_inv_id, e'.hom_inv_id, id_disjUnion_id])
  inv_hom_id := (disjUnion_comp _ _ _ _).symm.trans
    (by rw [e.inv_hom_id, e'.inv_hom_id, id_disjUnion_id])

end FramedTwoCell

namespace FramedPoints

open Bicategory

/-- Horizontal composition of two isomorphisms, the first acting first. -/
def horizIso {B : Type*} [Bicategory B] {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (p : f ≅ f')
    (q : g ≅ g') : f ≫ g ≅ f' ≫ g' :=
  whiskerRightIso p g ≪≫ whiskerLeftIso f' q

/-- The disjoint union of two 1-morphisms of the bordism bicategory. -/
abbrev sumHom (f : X ⟶ Y) (f' : X' ⟶ Y') : X.disjUnion X' ⟶ Y.disjUnion Y' :=
  FramedBordism.disjUnion f f'

/-- The disjoint union of two 2-morphisms of the bordism bicategory. -/
abbrev sumHom₂ {f f₁ : X ⟶ Y} {f' f₁' : X' ⟶ Y'} (a : f ⟶ f₁) (a' : f' ⟶ f₁') :
    (sumHom f f') ⟶ (sumHom f₁ f₁') :=
  FramedTwoCell.disjUnion a a'

/-- The disjoint union of two invertible 2-morphisms of the bordism bicategory. -/
abbrev sumIso {f f₁ : X ⟶ Y} {f' f₁' : X' ⟶ Y'} (a : f ≅ f₁) (a' : f' ≅ f₁') :
    (sumHom f f') ≅ (sumHom f₁ f₁') :=
  FramedTwoCell.disjUnionIso a a'

/-- Disjoint union respects vertical composition. -/
theorem sumHom₂_comp {f f₁ f₂ : X ⟶ Y} {f' f₁' f₂' : X' ⟶ Y'} (a : f ⟶ f₁) (b : f₁ ⟶ f₂)
    (a' : f' ⟶ f₁') (b' : f₁' ⟶ f₂') :
    sumHom₂ (a ≫ b) (a' ≫ b') = sumHom₂ a a' ≫ sumHom₂ b b' :=
  FramedTwoCell.disjUnion_comp a b a' b'

/-- Disjoint union respects identities of 1-morphisms. -/
theorem sumHom₂_id (f : X ⟶ Y) (f' : X' ⟶ Y') : sumHom₂ (𝟙 f) (𝟙 f') = 𝟙 (sumHom f f') :=
  FramedTwoCell.id_disjUnion_id f f'

/-- Composition distributes over disjoint union where the first summands have equal lengths. -/
theorem disjUnion_comp_eq (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z')
    (h : FramedBordism.length f = FramedBordism.length f') :
    (sumHom f f') ≫ (sumHom g g') = (sumHom (f ≫ g) (f' ≫ g')) :=
  FramedBordism.disjUnion_comp f f' g g' h

variable {f f₁ : X ⟶ Y} {f' f₁' : X' ⟶ Y'} {g g₁ : Y ⟶ Z} {g' g₁' : Y' ⟶ Z'}

/-- The disjoint union of 2-morphisms, whiskered on the right where the lengths of the summands
agree. -/
theorem disjUnion_whiskerRight (a : f ⟶ f₁) (a' : f' ⟶ f₁')
    (h : FramedBordism.length f = FramedBordism.length f')
    (h₁ : FramedBordism.length f₁ = FramedBordism.length f₁') :
    (sumHom₂ a a') ▷ (sumHom g g') =
      eqToHom (disjUnion_comp_eq f f' g g' h) ≫ sumHom₂ (a ▷ g) (a' ▷ g') ≫
        eqToHom (disjUnion_comp_eq f₁ f₁' g g' h₁).symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep a
  obtain ⟨S', rfl⟩ := FramedTwoCell.exists_rep a'
  obtain ⟨U, U', W, hU, hU', hW, e⟩ :=
    FramedTwoBordism.exists_isWhiskerRight_disjUnion S S' g g' h h₁
  show (FramedTwoCell.whiskerRight (FramedTwoCell.mk (S.disjUnion S')) (sumHom g g') :
      (sumHom f f') ≫ (sumHom g g') ⟶ (sumHom f₁ f₁') ≫ (sumHom g g')) = eqToHom _ ≫
    FramedTwoCell.disjUnion (FramedTwoCell.whiskerRight (FramedTwoCell.mk S) g)
      (FramedTwoCell.whiskerRight (FramedTwoCell.mk S') g') ≫ eqToHom _
  rw [FramedTwoCell.whiskerRight_mk hW, FramedTwoCell.whiskerRight_mk hU,
    FramedTwoCell.whiskerRight_mk hU']
  exact FramedTwoCell.mk_eq_eqToHom_comp _ _ (e ▸ FramedSurface.IsEquivalent.refl _)

/-- The disjoint union of 2-morphisms, whiskered on the left by bordisms of equal lengths. -/
theorem disjUnion_whiskerLeft (b : g ⟶ g₁) (b' : g' ⟶ g₁')
    (h : FramedBordism.length f = FramedBordism.length f') :
    (sumHom f f') ◁ (sumHom₂ b b') =
      eqToHom (disjUnion_comp_eq f f' g g' h) ≫ sumHom₂ (f ◁ b) (f' ◁ b') ≫
        eqToHom (disjUnion_comp_eq f f' g₁ g₁' h).symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep b
  obtain ⟨S', rfl⟩ := FramedTwoCell.exists_rep b'
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerLeft f S
  obtain ⟨U', hU'⟩ := FramedTwoBordism.exists_isWhiskerLeft f' S'
  have hW := hU.disjUnion hU' h (W := (U.disjUnion U').copy (disjUnion_comp_eq f f' g g' h).symm
    (disjUnion_comp_eq f f' g₁ g₁' h).symm) (FramedTwoBordism.copy_toSurface _ _ _)
  show (FramedTwoCell.whiskerLeft (sumHom f f') (FramedTwoCell.mk (S.disjUnion S')) :
      (sumHom f f') ≫ (sumHom g g') ⟶ (sumHom f f') ≫ (sumHom g₁ g₁')) = eqToHom _ ≫
    FramedTwoCell.disjUnion (FramedTwoCell.whiskerLeft f (FramedTwoCell.mk S))
      (FramedTwoCell.whiskerLeft f' (FramedTwoCell.mk S')) ≫ eqToHom _
  rw [FramedTwoCell.whiskerLeft_mk hW, FramedTwoCell.whiskerLeft_mk hU,
    FramedTwoCell.whiskerLeft_mk hU']
  exact FramedTwoCell.mk_eq_eqToHom_comp _ _
    (by rw [FramedTwoBordism.copy_toSurface]; exact .refl _)

/-- A bordism lengthened to the larger of its length and that of another. -/
def padFst (f : X ⟶ Y) (f' : X' ⟶ Y') : X ⟶ Y :=
  FramedBordism.withLength f (max (FramedBordism.length f) (FramedBordism.length f')) (le_max_left _ _)

/-- The second of two bordisms lengthened to the larger of their lengths. -/
def padSnd (f : X ⟶ Y) (f' : X' ⟶ Y') : X' ⟶ Y' :=
  FramedBordism.withLength f' (max (FramedBordism.length f) (FramedBordism.length f'))
    (le_max_right _ _)

/-- A bordism is isomorphic to its lengthening. -/
def padFstIso (f : X ⟶ Y) (f' : X' ⟶ Y') : f ≅ padFst f f' := FramedTwoCell.shapeIso _ _ rfl

/-- The second of two bordisms is isomorphic to its lengthening. -/
def padSndIso (f : X ⟶ Y) (f' : X' ⟶ Y') : f' ≅ padSnd f f' := FramedTwoCell.shapeIso _ _ rfl

/-- The two lengthened bordisms have equal lengths. -/
theorem length_pad (f : X ⟶ Y) (f' : X' ⟶ Y') :
    FramedBordism.length (padFst f f') = FramedBordism.length (padSnd f f') :=
  rfl

/-- Disjoint union commutes with composition at bordisms isomorphic to ones of which the first
two have equal lengths. -/
def lengthenedIso {f f₁ : X ⟶ Y} {f' f₁' : X' ⟶ Y'} {g g₁ : Y ⟶ Z} {g' g₁' : Y' ⟶ Z'} (p : f ≅ f₁)
    (p' : f' ≅ f₁') (q : g ≅ g₁) (q' : g' ≅ g₁')
    (h : FramedBordism.length f₁ = FramedBordism.length f₁') :
    (sumHom (f ≫ g) (f' ≫ g')) ≅ (sumHom f f') ≫ (sumHom g g') :=
  sumIso (horizIso p q) (horizIso p' q') ≪≫ eqToIso (disjUnion_comp_eq _ _ _ _ h).symm ≪≫
    (horizIso (sumIso p p') (sumIso q q')).symm

/-- Disjoint union commutes with composition: lengthen the summands to equal lengths, where it
does so strictly, and shorten again. -/
def compDisjUnionIso (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') :
    (sumHom (f ≫ g) (f' ≫ g')) ≅ (sumHom f f') ≫ (sumHom g g') :=
  lengthenedIso (padFstIso f f') (padSndIso f f') (padFstIso g g') (padSndIso g g')
      (length_pad f f')

/-- Whiskering on the right commutes with the horizontal composite of isomorphisms. -/
theorem whiskerRight_horizIso {B : Type*} [Bicategory B] {a b c : B} {u u' ū ū' : a ⟶ b}
    {v v' : b ⟶ c} (p : u ≅ ū) (p' : u' ≅ ū') (q : v ≅ v') (m : ū ⟶ ū') :
    (p.hom ≫ m ≫ p'.inv) ▷ v ≫ (horizIso p' q).hom = (horizIso p q).hom ≫ m ▷ v' := by
  simp [horizIso, whisker_exchange]

/-- Whiskering on the left commutes with the horizontal composite of isomorphisms. -/
theorem whiskerLeft_horizIso {B : Type*} [Bicategory B] {a b c : B} {u ū : a ⟶ b}
    {v v' w w' : b ⟶ c} (p : u ≅ ū) (q : v ≅ w) (q' : v' ≅ w') (m : w ⟶ w') :
    u ◁ (q.hom ≫ m ≫ q'.inv) ≫ (horizIso p q').hom = (horizIso p q).hom ≫ ū ◁ m := by
  simp only [horizIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, ← whiskerLeft_comp]
  simp

/-- Naturality of `lengthenedIso` in the first pair of bordisms. -/
theorem lengthenedIso_naturality_left {u ū : X ⟶ Y} {u' ū' : X' ⟶ Y'} {v v₁ : Y ⟶ Z}
    {v' v₁' : Y' ⟶ Z'} (p : f ≅ u) (p' : f' ≅ u') (r : f₁ ≅ ū) (r' : f₁' ≅ ū') (q : v ≅ v₁)
    (q' : v' ≅ v₁') (h : FramedBordism.length u = FramedBordism.length u')
    (h₁ : FramedBordism.length ū = FramedBordism.length ū') (a : f ⟶ f₁) (a' : f' ⟶ f₁') :
    sumHom₂ (a ▷ v) (a' ▷ v') ≫ (lengthenedIso r r' q q' h₁).hom =
      (lengthenedIso p p' q q' h).hom ≫ (sumHom₂ a a') ▷ (sumHom v v') := by
  obtain ⟨m, rfl⟩ : ∃ m, a = p.hom ≫ m ≫ r.inv := ⟨p.inv ≫ a ≫ r.hom, by simp⟩
  obtain ⟨m', rfl⟩ : ∃ m', a' = p'.hom ≫ m' ≫ r'.inv := ⟨p'.inv ≫ a' ≫ r'.hom, by simp⟩
  have e₁ : sumHom₂ ((p.hom ≫ m ≫ r.inv) ▷ v) ((p'.hom ≫ m' ≫ r'.inv) ▷ v') ≫
      (sumIso (horizIso r q) (horizIso r' q')).hom =
      (sumIso (horizIso p q) (horizIso p' q')).hom ≫ sumHom₂ (m ▷ v₁) (m' ▷ v₁') := by
    simp only [sumIso, FramedTwoCell.disjUnionIso]
    rw [← sumHom₂_comp, ← sumHom₂_comp, whiskerRight_horizIso, whiskerRight_horizIso]
  have e₂ : (sumHom₂ (p.hom ≫ m ≫ r.inv) (p'.hom ≫ m' ≫ r'.inv)) ▷ (sumHom v v') ≫
      (horizIso (sumIso r r') (sumIso q q')).hom =
      (horizIso (sumIso p p') (sumIso q q')).hom ≫ (sumHom₂ m m') ▷ (sumHom v₁ v₁') := by
    rw [sumHom₂_comp, sumHom₂_comp]
    exact whiskerRight_horizIso (sumIso p p') (sumIso r r') (sumIso q q') (sumHom₂ m m')
  rw [disjUnion_whiskerRight m m' h h₁] at e₂
  simp only [lengthenedIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
  rw [reassoc_of% e₁, ← cancel_mono (horizIso (sumIso r r') (sumIso q q')).hom]
  simp [e₂]

/-- Naturality of `lengthenedIso` in the second pair of bordisms. -/
theorem lengthenedIso_naturality_right {u : X ⟶ Y} {u' : X' ⟶ Y'} {v v₁ : Y ⟶ Z}
    {v' v₁' : Y' ⟶ Z'} (p : f ≅ u) (p' : f' ≅ u') (q : g ≅ v) (q' : g' ≅ v') (r : g₁ ≅ v₁)
    (r' : g₁' ≅ v₁') (h : FramedBordism.length u = FramedBordism.length u') (b : g ⟶ g₁)
    (b' : g' ⟶ g₁') :
    sumHom₂ (f ◁ b) (f' ◁ b') ≫ (lengthenedIso p p' r r' h).hom =
      (lengthenedIso p p' q q' h).hom ≫ (sumHom f f') ◁ (sumHom₂ b b') := by
  obtain ⟨m, rfl⟩ : ∃ m, b = q.hom ≫ m ≫ r.inv := ⟨q.inv ≫ b ≫ r.hom, by simp⟩
  obtain ⟨m', rfl⟩ : ∃ m', b' = q'.hom ≫ m' ≫ r'.inv := ⟨q'.inv ≫ b' ≫ r'.hom, by simp⟩
  have e₁ : sumHom₂ (f ◁ (q.hom ≫ m ≫ r.inv)) (f' ◁ (q'.hom ≫ m' ≫ r'.inv)) ≫
      (sumIso (horizIso p r) (horizIso p' r')).hom =
      (sumIso (horizIso p q) (horizIso p' q')).hom ≫ sumHom₂ (u ◁ m) (u' ◁ m') := by
    simp only [sumIso, FramedTwoCell.disjUnionIso]
    rw [← sumHom₂_comp, ← sumHom₂_comp, whiskerLeft_horizIso, whiskerLeft_horizIso]
  have e₂ : (sumHom f f') ◁ (sumHom₂ (q.hom ≫ m ≫ r.inv) (q'.hom ≫ m' ≫ r'.inv)) ≫
      (horizIso (sumIso p p') (sumIso r r')).hom =
      (horizIso (sumIso p p') (sumIso q q')).hom ≫ (sumHom u u') ◁ (sumHom₂ m m') := by
    rw [sumHom₂_comp, sumHom₂_comp]
    exact whiskerLeft_horizIso (sumIso p p') (sumIso q q') (sumIso r r') (sumHom₂ m m')
  rw [disjUnion_whiskerLeft m m' h] at e₂
  simp only [lengthenedIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
  rw [reassoc_of% e₁, ← cancel_mono (horizIso (sumIso p p') (sumIso r r')).hom]
  simp [e₂]

/-- Naturality of `compDisjUnionIso` in the first pair of bordisms. -/
theorem compDisjUnionIso_naturality_left (a : f ⟶ f₁) (a' : f' ⟶ f₁') (g : Y ⟶ Z) (g' : Y' ⟶ Z') :
    sumHom₂ (a ▷ g) (a' ▷ g') ≫ (compDisjUnionIso f₁ f₁' g g').hom =
      (compDisjUnionIso f f' g g').hom ≫
        (sumHom₂ a a') ▷ (sumHom g g') :=
  lengthenedIso_naturality_left _ _ _ _ _ _ _ _ a a'

/-- Naturality of `compDisjUnionIso` in the second pair of bordisms. -/
theorem compDisjUnionIso_naturality_right (f : X ⟶ Y) (f' : X' ⟶ Y') (b : g ⟶ g₁) (b' : g' ⟶ g₁') :
    sumHom₂ (f ◁ b) (f' ◁ b') ≫ (compDisjUnionIso f f' g₁ g₁').hom =
      (compDisjUnionIso f f' g g').hom ≫
        (sumHom f f') ◁ (sumHom₂ b b') :=
  lengthenedIso_naturality_right _ _ _ _ _ _ _ b b'

instance {a : f ⟶ f₁} {a' : f' ⟶ f₁'} [IsIso a] [IsIso a'] : IsIso (sumHom₂ a a') :=
  (sumIso (asIso a) (asIso a')).isIso_hom

/-- The disjoint union of two identifications of 1-morphisms is an identification. -/
theorem sumHom₂_eqToHom (h : f = f₁) (h' : f' = f₁') :
    sumHom₂ (eqToHom h) (eqToHom h') = eqToHom (congr_arg₂ sumHom h h') := by
  subst h h'
  exact sumHom₂_id _ _

/-- Where the first two bordisms have equal lengths `lengthenedIso` is an identification. -/
theorem lengthenedIso_hom_of_length_eq {u : X ⟶ Y} {u' : X' ⟶ Y'} {v : Y ⟶ Z} {v' : Y' ⟶ Z'}
    (p : f ≅ u) (p' : f' ≅ u') (q : g ≅ v) (q' : g' ≅ v')
    (h₁ : FramedBordism.length u = FramedBordism.length u')
    (h : FramedBordism.length f = FramedBordism.length f') :
    (lengthenedIso p p' q q' h₁).hom = eqToHom (disjUnion_comp_eq f f' g g' h).symm := by
  rw [← cancel_mono (horizIso (sumIso p p') (sumIso q q')).hom]
  simp only [lengthenedIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  simp only [horizIso, sumIso, FramedTwoCell.disjUnionIso, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  erw [disjUnion_whiskerRight p.hom p'.hom h h₁, disjUnion_whiskerLeft q.hom q'.hom h₁]
  simp
  rw [← Category.assoc (sumHom₂ _ _), ← sumHom₂_comp]

/-- Where the summands have equal lengths `compDisjUnionIso` is an identification. -/
theorem compDisjUnionIso_hom_of_length_eq
    (h : FramedBordism.length f = FramedBordism.length f') :
    (compDisjUnionIso f f' g g').hom = eqToHom (disjUnion_comp_eq f f' g g' h).symm :=
  lengthenedIso_hom_of_length_eq _ _ _ _ _ h

variable {h : Z ⟶ W} {h' : Z' ⟶ W'}

/-- The associativity of `compDisjUnionIso` at six bordisms. -/
def IsAssocAt (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') (h : Z ⟶ W) (h' : Z' ⟶ W') :
    Prop :=
  sumHom₂ (α_ f g h).hom (α_ f' g' h').hom ≫ (compDisjUnionIso f f' (g ≫ h) (g' ≫ h')).hom ≫
      (sumHom f f') ◁ (compDisjUnionIso g g' h h').hom =
    (compDisjUnionIso (f ≫ g) (f' ≫ g') h h').hom ≫
      (compDisjUnionIso f f' g g').hom ▷ (sumHom h h') ≫ (α_ _ _ _).hom

/-- Associativity passes along isomorphisms of the first pair. -/
theorem isAssocAt_congr_first (p : f ≅ f₁) (p' : f' ≅ f₁')
    (H : IsAssocAt f₁ f₁' g g' h h') : IsAssocAt f f' g g' h h' := by
  unfold IsAssocAt at H ⊢
  rw [← cancel_mono ((sumHom₂ p.hom p'.hom) ▷ ((sumHom g g') ≫ (sumHom h h')))]
  simp only [Category.assoc]
  rw [whisker_exchange]
  have n₁ := compDisjUnionIso_naturality_left p.hom p'.hom (g ≫ h) (g' ≫ h')
  have n₂ := compDisjUnionIso_naturality_left (p.hom ▷ g) (p'.hom ▷ g') h h'
  have n₃ := compDisjUnionIso_naturality_left p.hom p'.hom g g'
  have n₄ := congrArg (fun x => x ▷ (sumHom h h')) n₃
  simp only [comp_whiskerRight] at n₄
  rw [← reassoc_of% n₁, reassoc_of% (sumHom₂_comp (α_ f g h).hom (p.hom ▷ (g ≫ h))
    (α_ f' g' h').hom (p'.hom ▷ (g' ≫ h'))).symm, ← associator_naturality_left,
    ← associator_naturality_left, sumHom₂_comp, Category.assoc (sumHom₂ _ _), H, reassoc_of% n₂,
    reassoc_of% n₄, associator_naturality_left]

/-- Associativity passes along isomorphisms of the middle pair. -/
theorem isAssocAt_congr_middle (q : g ≅ g₁) (q' : g' ≅ g₁')
    (H : IsAssocAt f f' g₁ g₁' h h') : IsAssocAt f f' g g' h h' := by
  unfold IsAssocAt at H ⊢
  rw [← cancel_mono ((sumHom f f') ◁ ((sumHom₂ q.hom q'.hom) ▷ (sumHom h h')))]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp, ← compDisjUnionIso_naturality_left q.hom q'.hom h h', whiskerLeft_comp,
    ← reassoc_of% (compDisjUnionIso_naturality_right f f' (q.hom ▷ h) (q'.hom ▷ h')),
    reassoc_of% (sumHom₂_comp (α_ f g h).hom (f ◁ q.hom ▷ h) (α_ f' g' h').hom
      (f' ◁ q'.hom ▷ h')).symm,
    ← associator_naturality_middle, ← associator_naturality_middle, sumHom₂_comp,
    Category.assoc (sumHom₂ _ _),
    H, reassoc_of% (compDisjUnionIso_naturality_left (f ◁ q.hom) (f' ◁ q'.hom) h h'),
    ← associator_naturality_middle]
  have n := congrArg (fun x => x ▷ (sumHom h h'))
    (compDisjUnionIso_naturality_right f f' q.hom q'.hom)
  simp only [comp_whiskerRight] at n
  rw [reassoc_of% n]

/-- Associativity passes along isomorphisms of the last pair. -/
theorem isAssocAt_congr_last {h₁ : Z ⟶ W} {h₁' : Z' ⟶ W'} (r : h ≅ h₁) (r' : h' ≅ h₁')
    (H : IsAssocAt f f' g g' h₁ h₁') : IsAssocAt f f' g g' h h' := by
  unfold IsAssocAt at H ⊢
  rw [← cancel_mono ((sumHom f f') ◁ (sumHom g g') ◁ (sumHom₂ r.hom r'.hom))]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp, ← compDisjUnionIso_naturality_right g g' r.hom r'.hom, whiskerLeft_comp,
    ← reassoc_of% (compDisjUnionIso_naturality_right f f' (g ◁ r.hom) (g' ◁ r'.hom)),
    reassoc_of% (sumHom₂_comp (α_ f g h).hom (f ◁ g ◁ r.hom) (α_ f' g' h').hom
      (f' ◁ g' ◁ r'.hom)).symm,
    ← associator_naturality_right, ← associator_naturality_right, sumHom₂_comp,
    Category.assoc (sumHom₂ _ _),
    H, reassoc_of% (compDisjUnionIso_naturality_right (f ≫ g) (f' ≫ g') r.hom r'.hom),
    ← associator_naturality_right, whisker_exchange_assoc]

/-- `compDisjUnionIso` is associative. -/
theorem compDisjUnionIso_assoc (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') (h : Z ⟶ W)
    (h' : Z' ⟶ W') : IsAssocAt f f' g g' h h' := by
  refine isAssocAt_congr_first (padFstIso f f') (padSndIso f f') ?_
  refine isAssocAt_congr_middle (padFstIso g g') (padSndIso g g') ?_
  refine isAssocAt_congr_last (padFstIso h h') (padSndIso h h') ?_
  have e : FramedBordism.length (padFst f f' ≫ padFst g g') =
      FramedBordism.length (padSnd f f' ≫ padSnd g g') :=
    congr_arg₂ (· + ·) (length_pad f f') (length_pad g g')
  unfold IsAssocAt
  rw [compDisjUnionIso_hom_of_length_eq (length_pad g g'),
    compDisjUnionIso_hom_of_length_eq (length_pad f f'),
    compDisjUnionIso_hom_of_length_eq (length_pad f f'),
    compDisjUnionIso_hom_of_length_eq e]
  simp [Strict.associator_eqToIso, sumHom₂_eqToHom, eqToHom_whiskerRight, whiskerLeft_eqToHom]

/-- `compDisjUnionIso` with an identity on the left is a left unitor. -/
theorem compDisjUnionIso_id_left (f : X ⟶ Y) (f' : X' ⟶ Y') :
    sumHom₂ (λ_ f).hom (λ_ f').hom = (compDisjUnionIso (𝟙 X) (𝟙 X') f f').hom ≫
      eqToHom (FramedBordism.id_disjUnion_id X X') ▷ (sumHom f f') ≫ (λ_ (sumHom f f')).hom := by
  have e : FramedBordism.length (𝟙 X) = FramedBordism.length (𝟙 X') := rfl
  rw [← cancel_mono (sumHom₂ (padFstIso f f').hom (padSndIso f f').hom), Category.assoc,
    Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]
  rw [← reassoc_of% (compDisjUnionIso_naturality_right (𝟙 X) (𝟙 X') (padFstIso f f').hom
    (padSndIso f f').hom), compDisjUnionIso_hom_of_length_eq e,
    ← sumHom₂_comp, ← leftUnitor_naturality, ← leftUnitor_naturality,
    sumHom₂_comp]
  simp [Strict.leftUnitor_eqToIso, sumHom₂_eqToHom, eqToHom_whiskerRight]

/-- `compDisjUnionIso` with an identity on the right is a right unitor. -/
theorem compDisjUnionIso_id_right (f : X ⟶ Y) (f' : X' ⟶ Y') :
    sumHom₂ (ρ_ f).hom (ρ_ f').hom = (compDisjUnionIso f f' (𝟙 Y) (𝟙 Y')).hom ≫
      (sumHom f f') ◁ eqToHom (FramedBordism.id_disjUnion_id Y Y') ≫ (ρ_ (sumHom f f')).hom := by
  rw [← cancel_mono (sumHom₂ (padFstIso f f').hom (padSndIso f f').hom), Category.assoc,
    Category.assoc, ← rightUnitor_naturality]
  erw [whisker_exchange_assoc]
  rw [
    ← reassoc_of% (compDisjUnionIso_naturality_left (padFstIso f f').hom (padSndIso f f').hom
      (𝟙 Y) (𝟙 Y')), compDisjUnionIso_hom_of_length_eq (length_pad f f'),
    ← sumHom₂_comp, ← rightUnitor_naturality, ← rightUnitor_naturality, sumHom₂_comp]
  simp [Strict.rightUnitor_eqToIso, sumHom₂_eqToHom, whiskerLeft_eqToHom]

/-- Disjoint union as a pseudofunctor of two variables: the tensor product of the framed bordism
bicategory. It preserves identities strictly, and composition up to the isomorphisms
`compDisjUnionIso`.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: this is the product of the monoidal structure alone, its unit, constraints and symmetry being in framedBord; bordisms of different lengths are lengthened by product collars before gluing, which changes them only by the canonical cylinder isomorphism. -/
def tensorFunctor : Pseudofunctor (FramedPoints × FramedPoints) (FramedPoints) where
  obj X := X.1.disjUnion X.2
  map f := sumHom f.1 f.2
  map₂ η := sumHom₂ η.1 η.2
  map₂_id f := sumHom₂_id f.1 f.2
  map₂_comp η θ := sumHom₂_comp η.1 θ.1 η.2 θ.2
  mapId X := eqToIso (FramedBordism.id_disjUnion_id X.1 X.2)
  mapComp f g := compDisjUnionIso f.1 f.2 g.1 g.2
  map₂_whisker_left f g h η := by
    show sumHom₂ (f.1 ◁ η.1) (f.2 ◁ η.2) = _
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact compDisjUnionIso_naturality_right f.1 f.2 η.1 η.2
  map₂_whisker_right η h := by
    show sumHom₂ (η.1 ▷ h.1) (η.2 ▷ h.2) = _
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact compDisjUnionIso_naturality_left η.1 η.2 h.1 h.2
  map₂_associator f g h := by
    have H := compDisjUnionIso_assoc f.1 f.2 g.1 g.2 h.1 h.2
    unfold IsAssocAt at H
    show sumHom₂ (α_ f.1 g.1 h.1).hom (α_ f.2 g.2 h.2).hom =
      (compDisjUnionIso (f.1 ≫ g.1) (f.2 ≫ g.2) h.1 h.2).hom ≫
        (compDisjUnionIso f.1 f.2 g.1 g.2).hom ▷ (sumHom h.1 h.2) ≫
        (α_ _ _ _).hom ≫ (sumHom f.1 f.2) ◁ (compDisjUnionIso g.1 g.2 h.1 h.2).inv ≫
        (compDisjUnionIso f.1 f.2 (g.1 ≫ h.1) (g.2 ≫ h.2)).inv
    rw [← reassoc_of% H]
    simp
  map₂_left_unitor f := compDisjUnionIso_id_left f.1 f.2
  map₂_right_unitor f := compDisjUnionIso_id_right f.1 f.2

end FramedPoints

end CobordismLow
