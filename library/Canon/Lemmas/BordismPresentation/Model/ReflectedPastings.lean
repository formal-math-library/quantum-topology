/-
The two pastings of the pentagon equation of a reflected pseudomonoid carry reflections alike.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid
import Canon.Lemmas.BordismPresentation.Model.Equivariant

/-!
# Reflected pastings

Composites of structure cells with an associator which commutes with reflections commute with the
reflections.  In particular both sides of the pentagon equation carry the canonical reflection of
their common source to one reflection of their common target.
-/

open CategoryTheory Bicategory
open Function
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Model

open Oriented Oriented.CobBicat
open BordismB (mapGlue)

variable {m : ℕ} {a b c b' c' Z : CobBicat m} {ρa : a.as.carrier → a.as.carrier}
  {ρb : b.as.carrier → b.as.carrier} {ρc : c.as.carrier → c.as.carrier}
  {ρb' : b'.as.carrier → b'.as.carrier} {ρc' : c'.as.carrier → c'.as.carrier}
  {ρz : Z.as.carrier → Z.as.carrier}

/-- Tensoring a composite with an identity on the right carries reflection to reflection. -/
theorem isReflectedCell_tensorCompRight {x : a ⟶ b} {y : b ⟶ c}
    {τ : BordismB.carrier x → BordismB.carrier x} {υ : BordismB.carrier y → BordismB.carrier y}
    (hx : IsReflection x ρa ρb τ) (hy : IsReflection y ρb ρc υ) (hz : Involutive ρz) :
    IsReflectedCell ((tensorAssociator m).tensorCompRight x y Z).hom (Sum.map ρa ρz)
      (Sum.map ρc ρz) (Sum.map (mapGlue τ υ) (cylinderReflection Z.as ρz))
      (mapGlue (Sum.map τ (cylinderReflection Z.as ρz))
        (Sum.map υ (cylinderReflection Z.as ρz))) :=
  IsReflectedCell.trans
    (isReflectedCell_tensorHomIso (e := Iso.refl (x ≫ y)) (e' := (λ_ (𝟙 Z)).symm)
      (isReflectedCell_id (hx.comp hy)) (isReflectedCell_leftUnitor_inv (isReflection_id hz)))
    (isReflectedCell_tensorator hx hy (isReflection_id hz) (isReflection_id hz)).inv

/-- Tensoring a composite with an identity on the left carries reflection to reflection. -/
theorem isReflectedCell_tensorCompLeft {x : a ⟶ b} {y : b ⟶ c}
    {τ : BordismB.carrier x → BordismB.carrier x} {υ : BordismB.carrier y → BordismB.carrier y}
    (hx : IsReflection x ρa ρb τ) (hy : IsReflection y ρb ρc υ) (hz : Involutive ρz) :
    IsReflectedCell ((tensorAssociator m).tensorCompLeft Z x y).hom (Sum.map ρz ρa)
      (Sum.map ρz ρc) (Sum.map (cylinderReflection Z.as ρz) (mapGlue τ υ))
      (mapGlue (Sum.map (cylinderReflection Z.as ρz) τ)
        (Sum.map (cylinderReflection Z.as ρz) υ)) :=
  IsReflectedCell.trans
    (isReflectedCell_tensorHomIso (e := (λ_ (𝟙 Z)).symm) (e' := Iso.refl (x ≫ y))
      (isReflectedCell_leftUnitor_inv (isReflection_id hz)) (isReflectedCell_id (hx.comp hy)))
    (isReflectedCell_tensorator (isReflection_id hz) (isReflection_id hz) hx hy).inv

section Iso₂₃

variable {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ c}
  {e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃}
  {τ₁ : BordismB.carrier x₁ → BordismB.carrier x₁} {τ₂ : BordismB.carrier x₂ → BordismB.carrier x₂}
  {υ₁ : BordismB.carrier y₁ → BordismB.carrier y₁} {υ₂ : BordismB.carrier y₂ → BordismB.carrier y₂}
  {υ₃ : BordismB.carrier y₃ → BordismB.carrier y₃}

/-- A reflected cell tensored with an identity on the right is reflected. -/
theorem isReflectedCell_tensorRightIso₂₃ (hx₁ : IsReflection x₁ ρa ρb τ₁)
    (hx₂ : IsReflection x₂ ρb ρc τ₂) (hy₁ : IsReflection y₁ ρa ρb' υ₁)
    (hy₂ : IsReflection y₂ ρb' ρc' υ₂) (hy₃ : IsReflection y₃ ρc' ρc υ₃)
    (he : IsReflectedCell e.hom ρa ρc (mapGlue τ₁ τ₂) (mapGlue υ₁ (mapGlue υ₂ υ₃)))
    (hz : Involutive ρz) :
    IsReflectedCell ((tensorAssociator m).tensorRightIso₂₃ e Z).hom (Sum.map ρa ρz)
      (Sum.map ρc ρz)
      (mapGlue (Sum.map τ₁ (cylinderReflection Z.as ρz))
        (Sum.map τ₂ (cylinderReflection Z.as ρz)))
      (mapGlue (Sum.map υ₁ (cylinderReflection Z.as ρz))
        (mapGlue (Sum.map υ₂ (cylinderReflection Z.as ρz))
          (Sum.map υ₃ (cylinderReflection Z.as ρz)))) :=
  IsReflectedCell.trans (isReflectedCell_tensorCompRight hx₁ hx₂ hz).inv
    (IsReflectedCell.trans
      (isReflectedCell_tensorHomIso (e' := Iso.refl (𝟙 Z)) he
        (isReflectedCell_id (isReflection_id hz)))
      (IsReflectedCell.trans (isReflectedCell_tensorCompRight hy₁ (hy₂.comp hy₃) hz)
        (isReflectedCell_whiskerLeft (hy₁.sum (isReflection_id hz))
          (isReflectedCell_tensorCompRight hy₂ hy₃ hz))))

/-- A reflected cell tensored with an identity on the left is reflected. -/
theorem isReflectedCell_tensorLeftIso₂₃ (hx₁ : IsReflection x₁ ρa ρb τ₁)
    (hx₂ : IsReflection x₂ ρb ρc τ₂) (hy₁ : IsReflection y₁ ρa ρb' υ₁)
    (hy₂ : IsReflection y₂ ρb' ρc' υ₂) (hy₃ : IsReflection y₃ ρc' ρc υ₃)
    (he : IsReflectedCell e.hom ρa ρc (mapGlue τ₁ τ₂) (mapGlue υ₁ (mapGlue υ₂ υ₃)))
    (hz : Involutive ρz) :
    IsReflectedCell ((tensorAssociator m).tensorLeftIso₂₃ Z e).hom (Sum.map ρz ρa)
      (Sum.map ρz ρc)
      (mapGlue (Sum.map (cylinderReflection Z.as ρz) τ₁)
        (Sum.map (cylinderReflection Z.as ρz) τ₂))
      (mapGlue (Sum.map (cylinderReflection Z.as ρz) υ₁)
        (mapGlue (Sum.map (cylinderReflection Z.as ρz) υ₂)
          (Sum.map (cylinderReflection Z.as ρz) υ₃))) :=
  IsReflectedCell.trans (isReflectedCell_tensorCompLeft hx₁ hx₂ hz).inv
    (IsReflectedCell.trans
      (isReflectedCell_tensorHomIso (e := Iso.refl (𝟙 Z))
        (isReflectedCell_id (isReflection_id hz)) he)
      (IsReflectedCell.trans (isReflectedCell_tensorCompLeft hy₁ (hy₂.comp hy₃) hz)
        (isReflectedCell_whiskerLeft ((isReflection_id hz).sum hy₁)
          (isReflectedCell_tensorCompLeft hy₂ hy₃ hz))))

end Iso₂₃

/-- The interchange of two 1-cells carries reflection to reflection. -/
theorem isReflectedCell_tensorInterchange {f : a ⟶ b} {g : c ⟶ c'}
    {τ : BordismB.carrier f → BordismB.carrier f} {υ : BordismB.carrier g → BordismB.carrier g}
    (hf : IsReflection f ρa ρb τ) (hg : IsReflection g ρc ρc' υ) :
    IsReflectedCell ((tensorAssociator m).tensorInterchange f g).hom (Sum.map ρa ρc)
      (Sum.map ρb ρc')
      (mapGlue (Sum.map τ (cylinderReflection c.as ρc))
        (Sum.map (cylinderReflection b.as ρb) υ))
      (mapGlue (Sum.map (cylinderReflection a.as ρa) υ)
        (Sum.map τ (cylinderReflection c'.as ρc'))) :=
  IsReflectedCell.trans
    (isReflectedCell_tensorator hf (isReflection_id hf.involutive_out)
      (isReflection_id hg.involutive_in) hg)
    (IsReflectedCell.trans
      (isReflectedCell_tensorHomIso (e := ρ_ f ≪≫ (λ_ f).symm) (e' := λ_ g ≪≫ (ρ_ g).symm)
        ((isReflectedCell_rightUnitor hf).comp (isReflectedCell_leftUnitor_inv hf))
        ((isReflectedCell_leftUnitor hg).comp (isReflectedCell_rightUnitor_inv hg)))
      (isReflectedCell_tensorator (isReflection_id hf.involutive_in) hf hg
        (isReflection_id hg.involutive_out)).inv)

/-- The interchange of two 1-cells out of disjoint unions carries reflection to reflection. -/
theorem isReflectedCell_tensorInterchange₂ {a' d' : CobBicat m}
    {ρa' : a'.as.carrier → a'.as.carrier} {ρd' : d'.as.carrier → d'.as.carrier}
    {f : (tensorAssociator m).tensorObj a b ⟶ a'} {g : (tensorAssociator m).tensorObj c c' ⟶ d'}
    {τ : BordismB.carrier f → BordismB.carrier f} {υ : BordismB.carrier g → BordismB.carrier g}
    (ha : Involutive ρa) (hb : Involutive ρb) (hc : Involutive ρc) (hc' : Involutive ρc')
    (hf : IsReflection f (Sum.map ρa ρb) ρa' τ) (hg : IsReflection g (Sum.map ρc ρc') ρd' υ) :
    IsReflectedCell ((tensorAssociator m).tensorInterchange₂ f g).hom
      (Sum.map (Sum.map ρa ρb) (Sum.map ρc ρc')) (Sum.map ρa' ρd')
      (mapGlue
        (Sum.map τ (Sum.map (cylinderReflection c.as ρc) (cylinderReflection c'.as ρc')))
        (Sum.map (cylinderReflection a'.as ρa') υ))
      (mapGlue
        (Sum.map (Sum.map (cylinderReflection a.as ρa) (cylinderReflection b.as ρb)) υ)
        (Sum.map τ (cylinderReflection d'.as ρd'))) :=
  IsReflectedCell.trans
    (isReflectedCell_whiskerRight ((isReflection_id hf.involutive_out).sum hg)
      (isReflectedCell_tensorHomIso (e := Iso.refl f) (isReflectedCell_id hf)
        (isReflectedCell_tensorIdIso hc hc')))
    (IsReflectedCell.trans (isReflectedCell_tensorInterchange hf hg)
      (isReflectedCell_whiskerRight (hf.sum (isReflection_id hg.involutive_out))
        (isReflectedCell_tensorHomIso (e' := Iso.refl g) (isReflectedCell_tensorIdIso ha hb).inv
          (isReflectedCell_id hg))))

/-- **The pentagon from uniqueness of reflected cells.**  If the multiplication of an object has a
reflection and its associator carries reflection to reflection, then both sides of the pentagon
equation carry the reflection of the source to one reflection of the target; so the equation holds
as soon as cells with these reflections are unique. -/
theorem pentagonLaw_of_reflectedCell_unique {A : CobBicat m} {ρ : A.as.carrier → A.as.carrier}
    {mul : (tensorAssociator m).tensorObj A A ⟶ A}
    {σ : BordismB.carrier mul → BordismB.carrier mul} (hm : IsReflection mul (Sum.map ρ ρ) ρ σ)
    {α : (tensorAssociator m).tensorHom mul (𝟙 A) ≫ mul ≅
      (tensorAssociator m).assocApp A A A ≫ (tensorAssociator m).tensorHom (𝟙 A) mul ≫ mul}
    (hα : IsReflectedCell α.hom (Sum.map (Sum.map ρ ρ) ρ) ρ
      (mapGlue (Sum.map σ (cylinderReflection A.as ρ)) σ)
      (mapGlue (cylinderReflection ((tensorAssociator m).tensorObj
          ((tensorAssociator m).tensorObj A A) A).as (Sum.map (Sum.map ρ ρ) ρ))
        (mapGlue (Sum.map (cylinderReflection A.as ρ) σ) σ)))
    (huniq : ∀ {g : (tensorAssociator m).tensorObj ((tensorAssociator m).tensorObj
        ((tensorAssociator m).tensorObj A A) A) A ⟶ A}
      {η θ : (tensorAssociator m).tensorHom
          ((tensorAssociator m).tensorHom mul (𝟙 A)) (𝟙 A) ≫
        (tensorAssociator m).tensorHom mul (𝟙 A) ≫ mul ⟶ g}
      {τ' : BordismB.carrier g → BordismB.carrier g},
      IsReflectedCell η (Sum.map (Sum.map (Sum.map ρ ρ) ρ) ρ) ρ
        (mapGlue (Sum.map (Sum.map σ (cylinderReflection A.as ρ)) (cylinderReflection A.as ρ))
          (mapGlue (Sum.map σ (cylinderReflection A.as ρ)) σ)) τ' →
      IsReflectedCell θ (Sum.map (Sum.map (Sum.map ρ ρ) ρ) ρ) ρ
        (mapGlue (Sum.map (Sum.map σ (cylinderReflection A.as ρ)) (cylinderReflection A.as ρ))
          (mapGlue (Sum.map σ (cylinderReflection A.as ρ)) σ)) τ' → η = θ) :
    Pseudomonoid.PentagonLaw (pentagonator m) mul α := by
  have hρ : Involutive ρ := hm.involutive_out
  have hid : IsReflection (𝟙 A) ρ ρ (cylinderReflection A.as ρ) := isReflection_id hρ
  unfold Pseudomonoid.PentagonLaw
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have hρ₂ : Involutive (Sum.map ρ ρ) := involutive_sumMap hρ hρ
  have r1 := hm.sum hid
  have r2 := hid.sum hm
  have r3 := r1.sum hid
  have r4 := r2.sum hid
  have r5 := hid.sum r1
  have r6 := hid.sum r2
  have s1 := hm.sum (hid.sum hid)
  have s2 := (hid.sum hid).sum hm
  have a3 := isReflection_assocApp (X := A) (Y := A) (Z := A) hρ hρ hρ
  have a3r := a3.sum hid
  have a3l := hid.sum a3
  have am := isReflection_assocApp (X := A) (Y := (tensorAssociator m).tensorObj A A) (Z := A)
    hρ hρ₂ hρ
  have a1 := isReflection_assocApp (X := (tensorAssociator m).tensorObj A A) (Y := A) (Z := A)
    hρ₂ hρ hρ
  have ar := isReflection_assocApp (X := A) (Y := A) (Z := (tensorAssociator m).tensorObj A A)
    hρ hρ hρ₂
  apply huniq
  · exact
      IsReflectedCell.comp (isReflectedCell_id (r3.comp (r1.comp hm)))
      (IsReflectedCell.comp ((isReflectedCell_whiskerRight (r1.comp hm) (isReflectedCell_id
        r3)).comp (isReflectedCell_associator_inv r3 r1 hm))
      (IsReflectedCell.comp (isReflectedCell_whiskerRight hm (isReflectedCell_tensorRightIso₂₃ r1
        hm a3 r2 hm hα hρ))
      (IsReflectedCell.comp ((isReflectedCell_associator a3r (r4.comp r1) hm).comp
        ((isReflectedCell_whiskerLeft a3r ((isReflectedCell_associator r4 r1 hm).comp
        (isReflectedCell_whiskerRight (r1.comp hm) (isReflectedCell_id r4)))).comp
        (isReflectedCell_associator_inv a3r r4 (r1.comp hm))))
      (IsReflectedCell.comp (isReflectedCell_whiskerLeft (a3r.comp r4) hα)
      (IsReflectedCell.comp ((isReflectedCell_associator a3r r4 (a3.comp (r2.comp hm))).comp
        (isReflectedCell_whiskerLeft a3r ((isReflectedCell_whiskerRight (a3.comp (r2.comp hm))
        (isReflectedCell_id r4)).comp (isReflectedCell_associator_inv r4 a3 (r2.comp hm)))))
      (IsReflectedCell.comp (isReflectedCell_whiskerLeft a3r (isReflectedCell_whiskerRight
        (r2.comp hm) (isReflectedCell_assocNat hid hm hid)))
      (IsReflectedCell.comp ((isReflectedCell_whiskerLeft a3r ((isReflectedCell_associator am r5
        (r2.comp hm)).comp (isReflectedCell_whiskerLeft am ((isReflectedCell_whiskerRight (r2.comp
        hm) (isReflectedCell_id r5)).comp (isReflectedCell_associator_inv r5 r2 hm))))).comp
        (isReflectedCell_associator_inv a3r am ((r5.comp r2).comp hm)))
      (IsReflectedCell.comp (isReflectedCell_whiskerLeft (a3r.comp am)
        (isReflectedCell_whiskerRight hm (isReflectedCell_tensorLeftIso₂₃ r1 hm a3 r2 hm hα hρ)))
      (IsReflectedCell.comp ((isReflectedCell_associator a3r am ((a3l.comp (r6.comp r2)).comp
        hm)).comp ((isReflectedCell_whiskerLeft a3r ((isReflectedCell_whiskerLeft am
        ((isReflectedCell_associator a3l (r6.comp r2) hm).comp (isReflectedCell_whiskerLeft a3l
        ((isReflectedCell_associator r6 r2 hm).comp (isReflectedCell_whiskerRight (r2.comp hm)
        (isReflectedCell_id r6)))))).comp (isReflectedCell_associator_inv am a3l (r6.comp (r2.comp
        hm))))).comp (isReflectedCell_associator_inv a3r (am.comp a3l) (r6.comp (r2.comp hm)))))
      (IsReflectedCell.comp (isReflectedCell_whiskerRight (r6.comp (r2.comp hm))
        (isReflectedCell_pentagonator hρ hρ hρ hρ))
      (IsReflectedCell.comp ((isReflectedCell_associator a1 ar (r6.comp (r2.comp hm))).comp
        (isReflectedCell_whiskerRight (ar.comp (r6.comp (r2.comp hm))) (isReflectedCell_id a1)))
      (isReflectedCell_id (a1.comp (ar.comp (r6.comp (r2.comp hm))))))))))))))))
  · exact
      IsReflectedCell.comp (isReflectedCell_whiskerLeft r3 hα)
      (IsReflectedCell.comp ((isReflectedCell_whiskerRight (a3.comp (r2.comp hm))
        (isReflectedCell_id r3)).comp (isReflectedCell_associator_inv r3 a3 (r2.comp hm)))
      (IsReflectedCell.comp (isReflectedCell_whiskerRight (r2.comp hm) (isReflectedCell_assocNat
        hm hid hid))
      (IsReflectedCell.comp ((isReflectedCell_associator a1 s1 (r2.comp hm)).comp
        (isReflectedCell_whiskerLeft a1 ((isReflectedCell_whiskerRight (r2.comp hm)
        (isReflectedCell_id s1)).comp (isReflectedCell_associator_inv s1 r2 hm))))
      (IsReflectedCell.comp (isReflectedCell_whiskerLeft a1 (isReflectedCell_whiskerRight hm
        (isReflectedCell_tensorInterchange₂ hρ hρ hρ hρ hm hm)))
      (IsReflectedCell.comp ((isReflectedCell_whiskerLeft a1 ((isReflectedCell_associator s2 r1
        hm).comp (isReflectedCell_whiskerRight (r1.comp hm) (isReflectedCell_id s2)))).comp
        (isReflectedCell_associator_inv a1 s2 (r1.comp hm)))
      (IsReflectedCell.comp (isReflectedCell_whiskerLeft (a1.comp s2) hα)
      (IsReflectedCell.comp ((isReflectedCell_associator a1 s2 (a3.comp (r2.comp hm))).comp
        (isReflectedCell_whiskerLeft a1 ((isReflectedCell_whiskerRight (a3.comp (r2.comp hm))
        (isReflectedCell_id s2)).comp (isReflectedCell_associator_inv s2 a3 (r2.comp hm)))))
      (IsReflectedCell.comp (isReflectedCell_whiskerLeft a1 (isReflectedCell_whiskerRight (r2.comp
        hm) (isReflectedCell_assocNat hid hid hm)))
      (IsReflectedCell.comp (isReflectedCell_whiskerLeft a1 ((isReflectedCell_associator ar r6
        (r2.comp hm)).comp (isReflectedCell_whiskerRight (r6.comp (r2.comp hm)) (isReflectedCell_id
        ar))))
      (isReflectedCell_id (a1.comp (ar.comp (r6.comp (r2.comp hm))))))))))))))

end BordismPresentation.Model
