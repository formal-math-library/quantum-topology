/-
The crossed tube of two neighbouring tori.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Braid
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.StarAlgebra
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LinearRight
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The crossed tube

In two tori in a row the chain of the first left tube, the first loop and the joining tube has
two boundary curves: the second left tube and the crossed tube, which is `e (k + 1)` with the
handle `k` moved behind.  It misses the chain and crosses the second loop.  The crossing is seen
at the unit: with the first torus slid to an input of `m`, the crossed tube is the image of a left
tube under a homomorphism `crossHom` which sends the loop to the second loop, and it is computed
on `uΔ`, where the twist moves round the bend.

## Main definitions

* `BordismPresentation.MappingClass.crossHom`: `Aut T →* Aut (T ≫ T)` at the unit.
* `BordismPresentation.MappingClass.crossedTwist`: the fourth power of the chain over the second
  left tube.

## Main results

* `crossedTwist_commute`, `crossedTwist_chain`, `crossedTwist_braid`.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Whisker

variable {B : Type u₁} [Bicategory.{w, v} B] {a a' c d e : B}

/-- The slide of a 1-cell past `f`, followed by another 1-cell. -/
def slideIso {f : a ⟶ c} {g : c ⟶ d} {f' : a ⟶ a'} {k : a' ⟶ d} (ι : f ≫ g ≅ f' ≫ k)
    (q : d ⟶ e) : f ≫ g ≫ q ≅ f' ≫ k ≫ q :=
  (α_ f g q).symm ≪≫ whiskerRightIso ι q ≪≫ α_ f' k q

/-- A slide carries the cells of the 1-cell after it. -/
theorem carryHom_slideIso_beforeHom {f : a ⟶ c} {g : c ⟶ d} {f' : a ⟶ a'} {k : a' ⟶ d}
    (ι : f ≫ g ≅ f' ≫ k) (q : d ⟶ e) (z : Aut q) :
    carryHom (slideIso ι q) (beforeHom f (g ≫ q) (beforeHom g q z)) =
      beforeHom f' (k ≫ q) (beforeHom k q z) :=
  Iso.ext (by
    simp only [slideIso, carryHom_hom, beforeHom_hom, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
    generalize z.hom = Z
    calc _ = 𝟙 _ ⊗≫ ι.inv ▷ q ⊗≫ ((f ≫ g) ◁ Z ≫ ι.hom ▷ q) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (ι.inv ≫ ι.hom) ▷ q ⊗≫ (f' ≫ k) ◁ Z ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory)

variable {m : c ⟶ a} {p : a ⟶ c} (i : p ≫ m ≅ 𝟙 a)

/-- A cell of the last 1-cell but one, brought down by a section. -/
theorem unitHom_slideIso {t : a ⟶ a'} {t' : c ⟶ d} {n : d ⟶ a'} {g : a' ⟶ d} {k : d ⟶ e}
    (ι : t' ≫ n ≅ m ≫ t) (Z : Aut (n ≫ g)) :
    unitHom i (t ≫ g ≫ k) (carryHom (slideIso ι (g ≫ k))
        (beforeHom t' (n ≫ g ≫ k) (carryHom (α_ n g k) (afterHom (n ≫ g) k Z)))) =
      carryHom (α_ t g k) (afterHom (t ≫ g) k
        (unitHom i (t ≫ g) (carryHom (slideIso ι g) (beforeHom t' (n ≫ g) Z)))) :=
  Iso.ext (by
    simp only [unitHom, MonoidHom.coe_comp, Function.comp_apply, slideIso, carryHom_hom,
      beforeHom_hom, afterHom_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
    generalize Z.hom = Z'
    bicategory)

omit i in
/-- Whiskered conjugates of cells which agree after `t` agree. -/
theorem whiskerLeft_conj_congr {k : a' ⟶ c} {t : c ⟶ d} {f f' : d ⟶ e} {g : d ⟶ a} {n : a ⟶ e}
    {X X' : g ⟶ g} (A : f ⟶ g ≫ n) (C : g ≫ n ⟶ f') (hX : t ◁ X = t ◁ X') :
    (k ≫ t) ◁ (A ≫ X ▷ n ≫ C) = (k ≫ t) ◁ (A ≫ X' ▷ n ≫ C) := by
  have h : (k ≫ t) ◁ (X ▷ n) = (k ≫ t) ◁ (X' ▷ n) := by
    rw [comp_whiskerLeft, comp_whiskerLeft]
    calc _ = (α_ k t (g ≫ n)).hom ≫ k ◁ ((α_ t g n).inv ≫ (t ◁ X) ▷ n ≫ (α_ t g n).hom) ≫
          (α_ k t (g ≫ n)).inv := by bicategory
      _ = _ := by rw [hX]; bicategory
  simp only [whiskerLeft_comp, h]

end Whisker

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.IsRibbon)

/-- An automorphism of `T` at the second torus of two, seen through the first one slid to the
unit's side. -/
def crossHom : Aut (torus D) →* Aut (torus D ≫ torus D) :=
  (unitHom (unitIso' D) (torus D ≫ torus D)).comp <|
    (carryHom (slideIso (iotaL h).symm (torus D))).comp <|
      (beforeHom (N.monoidal.tensorHom (torus D) (𝟙 D.obj)) (D.mul ≫ torus D)).comp <|
        (carryHom (iotaR h).symm).comp (onRight D)

/-- Carrying along an isomorphism and back. -/
theorem carryHom_symm_eq {B : Type*} [Bicategory B] {a c : B} {f g : a ⟶ c} (i : f ≅ g)
    {x : Aut f} {y : Aut g} (e : carryHom i x = y) : carryHom i.symm y = x :=
  e ▸ Iso.ext (by simp)

/-- `crossHom` sends a loop carried to the second input to the loop of the second torus. -/
theorem crossHom_of_mem {b : Aut (torus D)} (hb : b ∈ carriedRight h) :
    crossHom h b = beforeHom (torus D) (torus D) b := by
  have e : carryHom (iotaR h).symm (onRight D b) = beforeHom D.mul (torus D) b :=
    carryHom_symm_eq _ hb
  show unitHom (unitIso' D) _ (carryHom (slideIso (iotaL h).symm (torus D))
    (beforeHom _ _ (carryHom (iotaR h).symm (onRight D b)))) = _
  rw [e, carryHom_slideIso_beforeHom]
  exact unitHom_beforeHom _ _ _

/-- The last segment of `T ≫ Δ` at the unit. -/
def crossedCell : Aut (torus D ≫ D.comul) :=
  unitHom (unitIso' D) (torus D ≫ D.comul) (carryHom (slideIso (iotaL h).symm D.comul)
    (beforeHom (N.monoidal.tensorHom (torus D) (𝟙 D.obj)) (D.mul ≫ D.comul) (segmentTwist D h)))

variable (D) in
/-- Automorphisms of `T ≫ Δ` on two tori. -/
def firstPart : Aut (torus D ≫ D.comul) →* Aut (torus D ≫ torus D) :=
  (carryHom (α_ (torus D) D.comul D.mul)).comp (afterHom (torus D ≫ D.comul) D.mul)

/-- `crossHom` sends the left tube to the segment at the unit. -/
theorem crossHom_leftTube : crossHom h (leftTube D) = firstPart D (crossedCell h) := by
  show unitHom (unitIso' D) _ (carryHom (slideIso (iotaL h).symm (torus D))
    (beforeHom _ _ (carryHom (iotaR h).symm (onRight D (leftTube D))))) = _
  rw [carryHom_symm_eq _ (carryHom_iotaR_segmentTwist h)]
  exact unitHom_slideIso (unitIso' D) (iotaL h).symm (segmentTwist D h)

/-- `(T ≫ Δ) ⊗ 1`, merged on the right, is `m ≫ T ≫ Δ`. -/
def mergeIso : N.monoidal.tensorHom (torus D ≫ D.comul) (𝟙 D.obj) ≫
      N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul ≅
    D.mul ≫ torus D ≫ D.comul :=
  whiskerRightIso (N.monoidal.tensorCompRight (torus D) D.comul D.obj) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)) ≪≫
      slideIso (iotaL h).symm D.comul

/-- An automorphism of `T ≫ Δ` at the first input. -/
def mergeHom : Aut (torus D ≫ D.comul) →* Aut (D.mul ≫ torus D ≫ D.comul) :=
  (carryHom (mergeIso h)).comp <| (afterHom _ _).comp <|
    (tensorAut N.monoidal.toTensorAssociator).comp (MonoidHom.inl _ (Aut (𝟙 D.obj)))

/-- An automorphism of `T ≫ Δ` at the unit. -/
def atUnitHom : Aut (torus D ≫ D.comul) →* Aut (torus D ≫ D.comul) :=
  (unitHom (unitIso' D) _).comp (mergeHom h)

/-- `atUnitHom` fixes the cells which `mergeHom` fixes. -/
theorem atUnitHom_of_merge {z : Aut (torus D ≫ D.comul)}
    (e : mergeHom h z = beforeHom D.mul _ z) : atUnitHom h z = z := by
  show unitHom (unitIso' D) _ (mergeHom h z) = z
  rw [e]
  exact unitHom_beforeHom _ _ _

/-- `atUnitHom` sees a cell only after the unit. -/
theorem atUnitHom_congr {z z' : Aut (torus D ≫ D.comul)}
    (e : beforeHom D.unit _ z = beforeHom D.unit _ z') : atUnitHom h z = atUnitHom h z' := by
  have hu : ∀ w : Aut (torus D ≫ D.comul),
      N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ tensorMap₂ N.monoidal.tensor w.hom (𝟙 (𝟙 D.obj)) =
        (N.monoidal.tensorCompRight D.unit _ D.obj).inv ≫
          tensorMap₂ N.monoidal.tensor (D.unit ◁ w.hom) (𝟙 (𝟙 D.obj)) ≫
            (N.monoidal.tensorCompRight D.unit _ D.obj).hom := fun w => by
    rw [tensorMap₂_whiskerLeft_left]; simp
  refine congrArg (carryHom _) (Iso.ext ?_)
  refine whiskerLeft_conj_congr (mergeIso h).inv (mergeIso h).hom ?_
  show N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ tensorMap₂ N.monoidal.tensor z.hom (𝟙 (𝟙 D.obj)) =
    N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ tensorMap₂ N.monoidal.tensor z'.hom (𝟙 (𝟙 D.obj))
  rw [hu, hu, show D.unit ◁ z.hom = D.unit ◁ z'.hom from congrArg Iso.hom e]

/-- A loop carried to the first input is fixed. -/
theorem mergeHom_afterHom {x : Aut (torus D)} (hx : x ∈ carriedLeft h) :
    mergeHom h (afterHom (torus D) D.comul x) =
      beforeHom D.mul _ (afterHom (torus D) D.comul x) := by
  refine Iso.ext ?_
  have hx' := (mem_carriedLeft h).1 hx
  have hx'' : (iotaL h).hom ≫ tensorMap₂ N.monoidal.tensor x.hom (𝟙 (𝟙 D.obj)) ▷ D.mul ≫
      (iotaL h).inv = D.mul ◁ x.hom := by rw [← reassoc_of% hx']; simp
  simp only [mergeHom, mergeIso, slideIso, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.inl_apply, carryHom_hom, beforeHom_hom, afterHom_hom, tensorAut_hom,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [show (1 : Aut (𝟙 D.obj)).hom = 𝟙 _ from rfl, tensorMap₂_whiskerRight_left]
  set X := tensorMap₂ N.monoidal.tensor x.hom (𝟙 (𝟙 D.obj))
  set C := N.monoidal.tensorCompRight (torus D) D.comul D.obj
  set F := frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)
  calc _ = 𝟙 _ ⊗≫ (iotaL h).hom ▷ D.comul ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.inv ⊗≫
        ((C.inv ≫ C.hom) ≫ X ▷ N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ C.inv ≫ C.hom) ▷
          (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.hom ⊗≫
        (iotaL h).inv ▷ D.comul ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (iotaL h).hom ▷ D.comul ⊗≫
        (N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.inv ≫ X ▷ _) ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.hom ⊗≫
        (iotaL h).inv ▷ D.comul ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Category.comp_id, Category.id_comp]; bicategory
    _ = 𝟙 _ ⊗≫ (iotaL h).hom ▷ D.comul ⊗≫ X ▷ (D.mul ≫ D.comul) ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ (F.inv ≫ F.hom) ⊗≫
        (iotaL h).inv ▷ D.comul ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((iotaL h).hom ≫ X ▷ D.mul ≫ (iotaL h).inv) ▷ D.comul ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [hx'']; generalize x.hom = x'; bicategory

/-- A segment linear on the right at the middle of `T ≫ Δ` is fixed. -/
theorem mergeHom_segment {z : Aut (D.mul ≫ D.comul)} (hz : IsLinearRight D z.hom) :
    mergeHom h (carryHom (α_ D.comul D.mul D.comul).symm (beforeHom D.comul _ z)) =
      beforeHom D.mul _ (carryHom (α_ D.comul D.mul D.comul).symm (beforeHom D.comul _ z)) := by
  refine Iso.ext ?_
  simp only [mergeHom, mergeIso, slideIso, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.inl_apply, carryHom_hom, beforeHom_hom, afterHom_hom, tensorAut_hom,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [show (1 : Aut (𝟙 D.obj)).hom = 𝟙 _ from rfl]
  have ht : tensorMap₂ N.monoidal.tensor ((α_ D.comul D.mul D.comul).hom ≫ D.comul ◁ z.hom ≫
      (α_ D.comul D.mul D.comul).inv) (𝟙 (𝟙 D.obj)) =
    (N.monoidal.tensorCompRight (torus D) D.comul D.obj).hom ≫
      (N.monoidal.tensorCompRight D.comul D.mul D.obj).hom ▷
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ (α_ _ _ _).hom ≫
      N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁
        ((N.monoidal.tensorCompRight D.mul D.comul D.obj).inv ≫
          tensorMap₂ N.monoidal.tensor z.hom (𝟙 (𝟙 D.obj)) ≫
            (N.monoidal.tensorCompRight D.mul D.comul D.obj).hom) ≫
      (α_ _ _ _).inv ≫ (N.monoidal.tensorCompRight D.comul D.mul D.obj).inv ▷
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫
      (N.monoidal.tensorCompRight (torus D) D.comul D.obj).inv := by
    let S := N.monoidal.toTensorAssociator
    let E := S.tensorCompRight (D.comul ≫ D.mul) D.comul D.obj ≪≫
      whiskerRightIso (S.tensorCompRight D.comul D.mul D.obj) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (S.tensorCompRight D.mul D.comul D.obj).symm ≪≫
          (S.tensorCompRight D.comul (D.mul ≫ D.comul) D.obj).symm
    have he : tensorMap₂ S.tensor (α_ D.comul D.mul D.comul).hom (𝟙 (𝟙 D.obj)) = E.hom := by
      rw [tensorMap₂_associator_left]; simp [E]
    have he' := tensorMap₂_inv_left S (X := D.obj) (α_ D.comul D.mul D.comul) E he
    simp only [tensorMap₂_comp_id, tensorMap₂_whiskerLeft_left]
    erw [he, he']
    simp [E, S]
  rw [ht]
  set Y := (N.monoidal.tensorCompRight D.mul D.comul D.obj).inv ≫
    tensorMap₂ N.monoidal.tensor z.hom (𝟙 (𝟙 D.obj)) ≫
      (N.monoidal.tensorCompRight D.mul D.comul D.obj).hom with hY
  simp only [iotaL, slide, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  set C := N.monoidal.tensorCompRight (torus D) D.comul D.obj
  set C' := N.monoidal.tensorCompRight D.comul D.mul D.obj
  set F := frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)
  have hF : F.hom = D.frobeniusatorRight := rfl
  have hF' : F.inv = D.frobeniusatorRightInv := rfl
  have hz' := hz
  unfold IsLinearRight at hz'
  rw [← hF, ← hF', ← hY] at hz'
  generalize z.hom = X at hz'
  calc _ = 𝟙 _ ⊗≫ F.inv ▷ (D.mul ≫ D.comul) ⊗≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.inv ▷ D.comul ⊗≫
        (C'.inv ▷ (D.mul ≫ D.comul) ≫
          N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.inv) ⊗≫
        ((C.inv ≫ C.hom) ≫ C'.hom ▷ N.monoidal.tensorHom D.comul (𝟙 D.obj)) ▷
          (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ Y ▷
          (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
        (C'.inv ▷ N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ C.inv ≫ C.hom) ▷
          (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
        (N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.hom ≫ C'.hom ▷ (D.mul ≫ D.comul)) ⊗≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.hom ▷ D.comul ⊗≫
        F.hom ▷ (D.mul ≫ D.comul) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F.inv ▷ (D.mul ≫ D.comul) ⊗≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.inv ▷ D.comul ⊗≫
        (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ F.inv ⊗≫
        (C'.inv ≫ C'.hom) ▷ (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫
          N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ Y ▷
          (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
        (C'.inv ≫ C'.hom) ▷ (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫
          N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
        (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ F.hom ⊗≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.hom ▷ D.comul ⊗≫
        F.hom ▷ (D.mul ≫ D.comul) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Category.id_comp, Category.comp_id, ← whisker_exchange,
          whisker_exchange C'.hom F.hom]
        bicategory
    _ = 𝟙 _ ⊗≫ F.inv ▷ (D.mul ≫ D.comul) ⊗≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁
          (𝟙 ((N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
              D.mul ≫ D.comul) ⊗≫ D.assoc.inv ▷ D.comul ⊗≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ F.inv ⊗≫
            Y ▷ (N.monoidal.assocApp D.obj D.obj D.obj ≫
              N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ F.hom ⊗≫
            𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul)) ⊗≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.hom ▷ D.comul ⊗≫
        F.hom ▷ (D.mul ≫ D.comul) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ F.inv ▷ (D.mul ≫ D.comul) ⊗≫
        ((N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.assocApp D.obj D.obj D.obj ≫
          N.monoidal.tensorHom (𝟙 D.obj) D.mul) ◁ X ≫ F.hom ▷ (D.mul ≫ D.comul)) ⊗≫ 𝟙 _ := by
        rw [← hz']
        calc _ = 𝟙 _ ⊗≫ F.inv ▷ (D.mul ≫ D.comul) ⊗≫
            (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.assocApp D.obj D.obj D.obj ≫
              N.monoidal.tensorHom (𝟙 D.obj) D.mul) ◁ X ⊗≫
            N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ (D.assoc.inv ≫ D.assoc.hom) ▷ D.comul ⊗≫
            F.hom ▷ (D.mul ≫ D.comul) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (F.inv ≫ F.hom) ▷ (D.mul ≫ D.comul) ⊗≫ (D.mul ≫ D.comul) ◁ X ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The loop at the second output of `T ≫ Δ` is the last segment. -/
theorem atUnitHom_target_second :
    atUnitHom h (targetHom (torus D ≫ D.comul) (factorAut D 1 D.twist)) = crossedCell h := by
  refine congrArg (unitHom (unitIso' D) _) (Iso.ext ?_)
  let n := N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul
  let W : 𝟙 _ ⟶ 𝟙 _ := pairLoop N.monoidal.toTensorAssociator
    (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) D.twist.hom) (𝟙 (𝟙 D.obj))
  show (mergeIso h).inv ≫ tensorMap₂ N.monoidal.tensor
      (outLoop (torus D ≫ D.comul) (pairLoop _ (𝟙 (𝟙 D.obj)) D.twist.hom)) (𝟙 (𝟙 D.obj)) ▷ n ≫
        (mergeIso h).hom =
    (slideIso (iotaL h).symm D.comul).inv ≫
      N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ D.dehnTwistII ≫
        (slideIso (iotaL h).symm D.comul).hom
  rw [tensorMap₂_outLoop_left, outLoop_whiskerRight,
    (dehnTwistII_eq D).trans (segmentLoopLeft_eq_right h).1]
  show _ = _ ≫ _ ◁ ((frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)).inv ≫ _ ◁ inLoop W n ≫
    (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)).hom) ≫ _
  simp only [mergeIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  set C := N.monoidal.tensorCompRight (torus D) D.comul D.obj
  set J := slideIso (iotaL h).symm D.comul
  set F := frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)
  calc _ = J.inv ⊗≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.inv ⊗≫
        (C.inv ▷ n ≫ N.monoidal.tensorHom (torus D ≫ D.comul) (𝟙 D.obj) ◁ inLoop W n) ⊗≫
        C.hom ▷ n ⊗≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.hom ⊗≫ J.hom := by bicategory
    _ = J.inv ⊗≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.inv ⊗≫
        (N.monoidal.tensorHom (torus D) (𝟙 D.obj) ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj)) ◁
          inLoop W n ⊗≫
        (C.inv ≫ C.hom) ▷ n ⊗≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.hom ⊗≫ J.hom := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The loop at the first output of `T ≫ Δ` is fixed. -/
theorem mergeHom_target_first :
    mergeHom h (targetHom (torus D ≫ D.comul) (factorAut D D.twist 1)) =
      beforeHom D.mul _ (targetHom (torus D ≫ D.comul) (factorAut D D.twist 1)) := by
  refine Iso.ext ?_
  show (mergeIso h).inv ≫ tensorMap₂ N.monoidal.tensor
      (outLoop (torus D ≫ D.comul) (pairLoop _ D.twist.hom (𝟙 (𝟙 D.obj)))) (𝟙 (𝟙 D.obj)) ▷
        (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
        (mergeIso h).hom =
    D.mul ◁ outLoop (torus D ≫ D.comul) (pairLoop _ D.twist.hom (𝟙 (𝟙 D.obj)))
  rw [tensorMap₂_outLoop_left, outLoop_whiskerRight, inLoop_comp₁, inLoop_assocApp, pairLoop_id,
    outLoop_whiskerRight, ← outLoop_tensor_first, ← outLoop_comp₂, ← outLoop_comp₂,
    outLoop_natural, Iso.inv_hom_id_assoc, outLoop_comp₂]

/-- The chain of `e`, `b` and II on `T ≫ Δ`, from the chain of the torus. -/
def comulHom : Aut (torus D) →* Aut (torus D ≫ D.comul) :=
  (carryHom (torusComul D h).symm).comp <| (beforeHom D.comul _).comp <|
    (tensorAut N.monoidal.toTensorAssociator).comp (MonoidHom.inl _ (Aut (𝟙 D.obj)))

/-- The twist at the output of the torus becomes the loop at the first output. -/
theorem comulHom_target :
    comulHom h (targetHom (torus D) D.twist) =
      targetHom (torus D ≫ D.comul) (factorAut D D.twist 1) := by
  refine Iso.ext ?_
  show (torusComul D h).hom ≫ D.comul ◁ tensorMap₂ N.monoidal.tensor
      (outLoop (torus D) D.twist.hom) (𝟙 (𝟙 D.obj)) ≫ (torusComul D h).inv =
    outLoop (torus D ≫ D.comul) (pairLoop _ D.twist.hom (𝟙 _))
  rw [tensorMap₂_outLoop_left, ← outLoop_comp₂, outLoop_natural, Iso.hom_inv_id_assoc]

/-- After the unit the twist at the input of the torus is the loop at the second output. -/
theorem beforeHom_comulHom_source :
    beforeHom D.unit _ (comulHom h (sourceHom (torus D) D.twist)) =
      beforeHom D.unit _ (targetHom (torus D ≫ D.comul) (factorAut D 1 D.twist)) := by
  refine Iso.ext ?_
  show D.unit ◁ ((torusComul D h).hom ≫ D.comul ◁ tensorMap₂ N.monoidal.tensor
      (inLoop D.twist.hom (torus D)) (𝟙 (𝟙 D.obj)) ≫ (torusComul D h).inv) =
    D.unit ◁ outLoop (torus D ≫ D.comul) (pairLoop _ (𝟙 _) D.twist.hom)
  have hk : ∀ (x : 𝟙 (N.monoidal.tensorObj D.obj D.obj) ⟶ 𝟙 _)
      (G : N.monoidal.tensorObj D.obj D.obj ⟶ N.monoidal.tensorObj D.obj D.obj),
      D.unit ◁ D.comul ◁ inLoop x G =
        (α_ D.unit D.comul G).inv ≫ outLoop (D.unit ≫ D.comul) x ▷ G ≫
          (α_ D.unit D.comul G).hom := fun x G => by
    simp only [inLoop, outLoop]; bicategory
  have e : outLoop (torus D ≫ D.comul) (pairLoop _ (𝟙 _) D.twist.hom) =
      (torusComul D h).hom ≫ D.comul ◁ inLoop (pairLoop _ (𝟙 _) D.twist.hom)
        (N.monoidal.tensorHom (torus D) (𝟙 D.obj)) ≫ (torusComul D h).inv := by
    rw [← outLoop_tensor_second, ← outLoop_comp₂, outLoop_natural, Iso.hom_inv_id_assoc]
  rw [e, tensorMap₂_inLoop_left]
  simp only [whiskerLeft_comp, hk, outLoop_unit_comul D (ribbonLaw_of_isRibbon h)
      (biadjointLaw_of_isRibbon h)]

/-- The fourth power of the chain at the first of two tori, over the second left tube. -/
def crossedTwist (b : Aut (torus D)) : Aut (torus D ≫ torus D) :=
  (afterHom (torus D) (torus D) (leftTube D) * afterHom (torus D) (torus D) b *
      joinTube D h) ^ 4 *
    (beforeHom (torus D) (torus D) (leftTube D))⁻¹

/-- `comulHom` sends a loop carried to the first input to that loop before `Δ`. -/
theorem comulHom_of_mem {x : Aut (torus D)} (hx : x ∈ carriedLeft h) :
    comulHom h x = afterHom (torus D) D.comul x :=
  carryHom_symm_eq _ (carryHom_torusComul_afterHom h hx)

/-- `comulHom` sends the right tube to II. -/
theorem comulHom_rightTube :
    comulHom h (rightTube D) = carryHom (α_ D.comul D.mul D.comul).symm
      (beforeHom D.comul (D.mul ≫ D.comul) (segmentTwist D h)) :=
  carryHom_symm_eq _ (carryHom_torusComul_segmentTwist h)

variable {b : Aut (torus D)}

/-- The chain on `T ≫ Δ` is the last segment at the unit times the loop at the first output. -/
theorem chain_crossedCell (hbL : b ∈ carriedLeft h)
    (hchain : (leftTube D * b * rightTube D) ^ 4 =
      sourceHom (torus D) D.twist * targetHom (torus D) D.twist) :
    (afterHom (torus D) D.comul (leftTube D) * afterHom (torus D) D.comul b *
        carryHom (α_ D.comul D.mul D.comul).symm
          (beforeHom D.comul (D.mul ≫ D.comul) (segmentTwist D h))) ^ 4 =
      crossedCell h * targetHom (torus D ≫ D.comul) (factorAut D D.twist 1) := by
  have e := congrArg (comulHom h) hchain
  simp only [map_pow, map_mul, comulHom_of_mem h hbL,
    comulHom_of_mem h (leftTube_mem_carriedLeft h), comulHom_rightTube, comulHom_target] at e
  have hlin : IsLinearRight D (segmentTwist D h).hom := isLinearRight_dehnTwistII h
  have e' := congrArg (atUnitHom h) e
  simp only [map_pow, map_mul, atUnitHom_congr h (beforeHom_comulHom_source h),
    atUnitHom_target_second h,
    atUnitHom_of_merge h (mergeHom_afterHom h hbL),
    atUnitHom_of_merge h (mergeHom_afterHom h (leftTube_mem_carriedLeft h)),
    atUnitHom_of_merge h (mergeHom_segment h hlin),
    atUnitHom_of_merge h (mergeHom_target_first h)] at e'
  exact e'

/-- The parts of `T ≫ Δ` on two tori. -/
theorem firstPart_afterHom (x : Aut (torus D)) :
    firstPart D (afterHom (torus D) D.comul x) = afterHom (torus D) (torus D) x :=
  Iso.ext (by
    simp only [firstPart, MonoidHom.coe_comp, Function.comp_apply, carryHom_hom, afterHom_hom]
    generalize x.hom = X
    bicategory)

/-- II at the middle of `T ≫ Δ` is the joining tube. -/
theorem firstPart_segment :
    firstPart D (carryHom (α_ D.comul D.mul D.comul).symm
      (beforeHom D.comul (D.mul ≫ D.comul) (segmentTwist D h))) = joinTube D h :=
  Iso.ext (by simp [firstPart, joinTube, joinHom])

/-- The loop at the first output is the second left tube. -/
theorem firstPart_target :
    firstPart D (targetHom (torus D ≫ D.comul) (factorAut D D.twist 1)) =
      beforeHom (torus D) (torus D) (leftTube D) :=
  Iso.ext (by
    show (α_ _ _ _).inv ≫ outLoop (torus D ≫ D.comul) (factorAut D D.twist 1).hom ▷ D.mul ≫
        (α_ _ _ _).hom =
      torus D ◁ D.comul ◁ ((λ_ D.mul).inv ≫ (factorAut D D.twist 1).hom ▷ D.mul ≫ (λ_ D.mul).hom)
    simp only [outLoop]
    generalize (factorAut D D.twist 1).hom = X
    bicategory)

variable (hbR : b ∈ carriedRight h) (hbL : b ∈ carriedLeft h)
  (hd : rightTube D * b * rightTube D = b * rightTube D * b)

include hbL hd in
/-- **The crossed tube misses** the first left tube, the first loop, the joining tube and the
second left tube. -/
theorem crossedTwist_commute :
    Commute (crossedTwist h b) (afterHom (torus D) (torus D) (leftTube D)) ∧
      Commute (crossedTwist h b) (joinTube D h) ∧
        Commute (crossedTwist h b) (afterHom (torus D) (torus D) b) ∧
          Commute (crossedTwist h b) (beforeHom (torus D) (torus D) (leftTube D)) := by
  have he := leftTube_braid h hbL hd
  have he₁ : afterHom (torus D) (torus D) (leftTube D) * afterHom (torus D) (torus D) b *
      afterHom (torus D) (torus D) (leftTube D) = afterHom (torus D) (torus D) b *
        afterHom (torus D) (torus D) (leftTube D) * afterHom (torus D) (torus D) b := by
    rw [← map_mul, ← map_mul, he, map_mul, map_mul]
  have hea : Commute (afterHom (torus D) (torus D) (leftTube D)) (joinTube D h) := by
    rw [← firstPart_afterHom, ← firstPart_segment]
    rw [← comulHom_of_mem h (leftTube_mem_carriedLeft h), ← comulHom_rightTube]
    exact ((commute_leftTube_rightTube D).map (comulHom h)).map (firstPart D)
  have hm : Commute (joinTube D h) (beforeHom (torus D) (torus D) (leftTube D)) := by
    rw [← firstPart_segment, ← firstPart_target]
    refine Commute.map ?_ _
    refine Iso.ext ?_
    simp only [aut_mul_hom, targetHom_hom]
    exact outLoop_natural _ _
  have hb₁ := joinTube_braid h hbL hd
  have hs : Commute ((afterHom (torus D) (torus D) (leftTube D) * afterHom (torus D) (torus D) b *
      joinTube D h) ^ 4) (beforeHom (torus D) (torus D) (leftTube D)) :=
    (((commute_afterHom_beforeHom _ _ _ _).mul_left
      (commute_afterHom_beforeHom _ _ _ _)).mul_left hm).pow_left 4
  obtain ⟨c1, c2, c3⟩ := half_sq_commute he₁ hb₁ hea
  rw [pow_four_chain he₁ hb₁ hea] at hs
  rw [crossedTwist, pow_four_chain he₁ hb₁ hea]
  exact ⟨c1.mul_left (commute_afterHom_beforeHom _ _ _ _).symm.inv_left,
    c3.mul_left hm.symm.inv_left, c2.mul_left (commute_afterHom_beforeHom _ _ _ _).symm.inv_left,
    hs.mul_left (Commute.refl _).inv_left⟩

/-- **The chain relation of the crossed tube.** -/
theorem crossedTwist_chain :
    (afterHom (torus D) (torus D) (leftTube D) * afterHom (torus D) (torus D) b *
        joinTube D h) ^ 4 =
      crossedTwist h b * beforeHom (torus D) (torus D) (leftTube D) := by
  rw [crossedTwist, inv_mul_cancel_right]

include hbR hbL hd in
/-- **The crossed tube crosses the second loop.** -/
theorem crossedTwist_braid (hhalf : b * (rightTube D * leftTube D) * b *
      (leftTube D * rightTube D) * (b * (rightTube D * leftTube D) * b *
        (leftTube D * rightTube D)) =
      sourceHom (torus D) D.twist * targetHom (torus D) D.twist) :
    crossedTwist h b * beforeHom (torus D) (torus D) b * crossedTwist h b =
      beforeHom (torus D) (torus D) b * crossedTwist h b * beforeHom (torus D) (torus D) b := by
  have hchain : (leftTube D * b * rightTube D) ^ 4 =
      sourceHom (torus D) D.twist * targetHom (torus D) D.twist := by
    rw [← hhalf, pow_four_chain (leftTube_braid h hbL hd) hd (commute_leftTube_rightTube D),
      (commute_leftTube_rightTube D).eq]
  have e := congrArg (firstPart D) (chain_crossedCell h hbL hchain)
  simp only [map_pow, map_mul, firstPart_afterHom, firstPart_segment, firstPart_target] at e
  have hC : crossedTwist h b = crossHom h (leftTube D) := by
    rw [crossHom_leftTube, crossedTwist, e, mul_inv_cancel_right]
  rw [hC, ← crossHom_of_mem h hbR, ← map_mul, ← map_mul, leftTube_braid h hbL hd, map_mul,
    map_mul]

end BordismPresentation.MappingClass
