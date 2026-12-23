import Canon.Lemmas.CobordismLow.FramedFrobenius
import Canon.Other.Proofs.Lemmas.Category.PropertyF.Cabling

/-!
# Shuffles of the legs of circles

A shuffle distributes the legs of a list over two lists, keeping their order in each, by the
braidings. Two shuffles one after the other may be regrouped, and exchanges of neighbouring legs
pass shuffles.

## Main definitions

* `CobordismLow.FramedFrobenius.Shuffle`: the shuffles.
* `CobordismLow.FramedFrobenius.Swaps`: composites of exchanges of neighbours.

## Main results

* `CobordismLow.FramedFrobenius.Shuffle.regroup`, `Shuffle.regroup_assoc`.
* `CobordismLow.FramedFrobenius.Swaps.exists_shuffle`.
-/

open CategoryTheory MonoidalCategory Canon

namespace CobordismLow

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-! ### Identities of crossings -/

/-- Crossing twice does nothing. -/
@[reassoc]
theorem tensorCrossing_tensorCrossing (A B Y : C) :
    tensorCrossing A B Y ≫ tensorCrossing B A Y = 𝟙 _ := by
  simp [tensorCrossing, ← comp_whiskerRight_assoc]

/-- Crossings of units are trivial. -/
theorem tensorCrossing_unit (Y : C) :
    tensorCrossing (𝟙_ C) (𝟙_ C) Y = 𝟙 _ := by
  simp [tensorCrossing]

/-- A crossing with an empty middle. -/
theorem tensorCrossing_unit_middle (A Y : C) :
    A ◁ (λ_ Y).inv ≫ tensorCrossing A (𝟙_ C) Y = (λ_ (A ⊗ Y)).inv := by
  simp [tensorCrossing, braiding_tensorUnit_right]

/-- Crossing a pair is crossing each. -/
theorem tensorCrossing_tensor_middle (A B B' Y : C) :
    tensorCrossing A (B ⊗ B') Y ≫ (α_ B B' (A ⊗ Y)).hom =
      A ◁ (α_ B B' Y).hom ≫ tensorCrossing A B (B' ⊗ Y) ≫ B ◁ tensorCrossing A B' Y := by
  simp only [tensorCrossing, BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- A pair crossing is each crossing. -/
theorem tensorCrossing_tensor_left (A A' B Y : C) :
    (α_ A A' (B ⊗ Y)).inv ≫ tensorCrossing (A ⊗ A') B Y =
      A ◁ tensorCrossing A' B Y ≫ tensorCrossing A B (A' ⊗ Y) ≫ B ◁ (α_ A A' Y).inv := by
  simp only [tensorCrossing, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The braid relation of crossings. -/
theorem tensorCrossing_braid (A B D Y : C) :
    tensorCrossing A B (D ⊗ Y) ≫ B ◁ tensorCrossing A D Y ≫ tensorCrossing B D (A ⊗ Y) =
      A ◁ tensorCrossing B D Y ≫ tensorCrossing A D (B ⊗ Y) ≫ D ◁ tensorCrossing A B Y := by
  simp only [tensorCrossing]
  calc _ = 𝟙 _ ⊗≫ ((α_ A B D).inv ≫ (β_ A B).hom ▷ D ≫ (α_ B A D).hom ≫
        B ◁ (β_ A D).hom ≫ (α_ B D A).inv ≫ (β_ B D).hom ▷ A ≫ (α_ D B A).hom) ▷ Y ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [BraidedCategory.yang_baxter]
        monoidal

/-- A morphism of the third factor passes a crossing. -/
@[reassoc]
theorem whiskerLeft_tensorCrossing (A B : C) {Y Y' : C} (f : Y ⟶ Y') :
    A ◁ B ◁ f ≫ tensorCrossing A B Y' = tensorCrossing A B Y ≫ B ◁ A ◁ f := by
  simpa using tensorCrossing_naturality (𝟙 A) (𝟙 B) f

/-- A morphism of the middle factor passes a crossing. -/
@[reassoc]
theorem whiskerRight_tensorCrossing (A : C) {B B' : C} (Y : C) (f : B ⟶ B') :
    A ◁ f ▷ Y ≫ tensorCrossing A B' Y = tensorCrossing A B Y ≫ f ▷ (A ⊗ Y) := by
  simpa using tensorCrossing_naturality (𝟙 A) f (𝟙 Y)

namespace FramedFrobenius

variable (F : FramedFrobenius C)

/-! ### Shuffles and exchanges -/

/-- The shuffles of a list of legs into two. -/
inductive Shuffle : ∀ ps as bs : List ℤ, (F.legsObj ps ⟶ F.legsObj as ⊗ F.legsObj bs) → Prop
  /-- No legs. -/
  | nil : Shuffle [] [] [] (λ_ (𝟙_ C)).inv
  /-- The first leg joins the first list. -/
  | left (p : ℤ) {ps as bs : List ℤ} {u} (hu : Shuffle ps as bs u) :
      Shuffle (p :: ps) (p :: as) bs ((F.X p ◁ u) ≫ (α_ _ _ _).inv)
  /-- The first leg joins the second list. -/
  | right (p : ℤ) {ps as bs : List ℤ} {u} (hu : Shuffle ps as bs u) :
      Shuffle (p :: ps) as (p :: bs) ((F.X p ◁ u) ≫ tensorCrossing _ _ _)

/-- Composites of exchanges of neighbouring legs. -/
inductive Swaps : ∀ ps qs : List ℤ, (F.legsObj ps ⟶ F.legsObj qs) → Prop
  /-- No exchange. -/
  | refl (ps : List ℤ) : Swaps ps ps (𝟙 _)
  /-- The first two legs are exchanged. -/
  | head (p q : ℤ) (ps : List ℤ) : Swaps (p :: q :: ps) (q :: p :: ps) (tensorCrossing _ _ _)
  /-- Exchanges behind a leg. -/
  | lift (p : ℤ) {ps qs : List ℤ} {g} (hg : Swaps ps qs g) :
      Swaps (p :: ps) (p :: qs) (F.X p ◁ g)
  /-- Exchanges one after the other. -/
  | comp {ps qs rs : List ℤ} {g g'} (hg : Swaps ps qs g) (hg' : Swaps qs rs g') :
      Swaps ps rs (g ≫ g')

variable {F}

/-- All legs into the second list. -/
theorem Shuffle.allRight : ∀ ps : List ℤ, F.Shuffle ps [] ps (λ_ (F.legsObj ps)).inv
  | [] => .nil
  | p :: ps => by
    have h := Shuffle.right p (Shuffle.allRight ps)
    rwa [tensorCrossing_unit_middle] at h

/-- A shuffle of the second list after a shuffle: its first list may be split off first. -/
theorem Shuffle.regroup {ps as bs : List ℤ} {u} (hu : F.Shuffle ps as bs u) :
    ∀ {cs ds : List ℤ} {v}, F.Shuffle bs cs ds v → ∃ es u' w, F.Shuffle ps cs es u' ∧
      F.Shuffle es as ds w ∧
      u ≫ F.legsObj as ◁ v = u' ≫ F.legsObj cs ◁ w ≫ tensorCrossing _ _ _ := by
  induction hu with
  | nil =>
    intro cs ds v hv
    cases hv
    refine ⟨[], _, _, .nil, .nil, ?_⟩
    rw [tensorCrossing_unit, Category.comp_id]
  | @left p ps as bs u hu ih =>
    intro cs ds v hv
    obtain ⟨es, u', w, hu', hw, e⟩ := ih hv
    refine ⟨p :: es, _, _, hu'.right p, hw.left p, ?_⟩
    have h := tensorCrossing_tensor_middle (F.legsObj cs) (F.X p) (F.legsObj as) (F.legsObj ds)
    rw [← Iso.eq_comp_inv] at h
    simp only [legsObj] at *
    rw [Category.assoc, ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc, e, h]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_tensorCrossing_assoc, ← whiskerLeft_comp_assoc (F.legsObj cs) (α_ _ _ _).inv,
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, tensorCrossing_tensorCrossing_assoc]
  | @right p ps as bs u hu ih =>
    intro cs ds v hv
    cases hv with
    | @left _ _ cs _ v hv =>
      obtain ⟨es, u', w, hu', hw, e⟩ := ih hv
      refine ⟨es, _, _, hu'.left p, hw, ?_⟩
      simp only [legsObj, whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_tensorCrossing_assoc, ← whiskerLeft_comp_assoc, e,
        ← associator_inv_naturality_right_assoc, tensorCrossing_tensor_left]
      simp only [whiskerLeft_comp, Category.assoc]
    | @right _ _ _ ds v hv =>
      obtain ⟨es, u', w, hu', hw, e⟩ := ih hv
      refine ⟨p :: es, _, _, hu'.right p, hw.right p, ?_⟩
      simp only [legsObj, whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_tensorCrossing_assoc, ← whiskerLeft_comp_assoc, e,
        ← whiskerLeft_tensorCrossing_assoc, tensorCrossing_braid]
      simp only [whiskerLeft_comp, Category.assoc]

/-- A shuffle of the second list after a shuffle: the two first lists may be taken off together. -/
theorem Shuffle.regroup_assoc {ps as bs : List ℤ} {u} (hu : F.Shuffle ps as bs u) :
    ∀ {cs ds : List ℤ} {v}, F.Shuffle bs cs ds v → ∃ es u' w, F.Shuffle ps es ds u' ∧
      F.Shuffle es as cs w ∧
      u ≫ F.legsObj as ◁ v = u' ≫ w ▷ F.legsObj ds ≫ (α_ _ _ _).hom := by
  induction hu with
  | nil =>
    intro cs ds v hv
    cases hv
    refine ⟨[], _, _, .nil, .nil, ?_⟩
    simp only [legsObj]
    monoidal
  | @left p ps as bs u hu ih =>
    intro cs ds v hv
    obtain ⟨es, u', w, hu', hw, e⟩ := ih hv
    refine ⟨p :: es, _, _, hu'.left p, hw.left p, ?_⟩
    simp only [legsObj, Category.assoc] at *
    rw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc, e]
    monoidal
  | @right p ps as bs u hu ih =>
    intro cs ds v hv
    cases hv with
    | @left _ _ cs _ v hv =>
      obtain ⟨es, u', w, hu', hw, e⟩ := ih hv
      refine ⟨p :: es, _, _, hu'.left p, hw.right p, ?_⟩
      simp only [legsObj, whiskerLeft_comp, Category.assoc] at *
      rw [← whiskerLeft_tensorCrossing_assoc, ← whiskerLeft_comp_assoc, e]
      simp only [tensorCrossing]
      calc _ = F.X p ◁ u' ≫ 𝟙 _ ⊗≫ (F.X p ◁ w) ▷ F.legsObj ds ⊗≫ ((α_ _ _ _).inv ≫
              (β_ (F.X p) (F.legsObj as)).hom ▷ F.legsObj cs ≫ (α_ _ _ _).hom) ▷ F.legsObj ds ⊗≫
              𝟙 _ := by monoidal
        _ = _ := by monoidal
    | @right _ _ _ ds v hv =>
      obtain ⟨es, u', w, hu', hw, e⟩ := ih hv
      refine ⟨es, _, _, hu'.right p, hw, ?_⟩
      simp only [legsObj, whiskerLeft_comp, Category.assoc] at *
      rw [← whiskerLeft_tensorCrossing_assoc, ← whiskerLeft_comp_assoc, e,
        ← whiskerRight_tensorCrossing_assoc, tensorCrossing_tensor_middle]
      simp only [whiskerLeft_comp, Category.assoc]

/-- Exchanges pass shuffles. -/
theorem Swaps.exists_shuffle {ps qs : List ℤ} {g} (hg : F.Swaps ps qs g) :
    ∀ {as bs : List ℤ} {u}, F.Shuffle qs as bs u → ∃ as' bs' u' ga gb,
      F.Shuffle ps as' bs' u' ∧ F.Swaps as' as ga ∧ F.Swaps bs' bs gb ∧
        g ≫ u = u' ≫ (ga ⊗ₘ gb) := by
  induction hg with
  | refl ps =>
    intro as bs u hu
    exact ⟨as, bs, u, _, _, hu, .refl as, .refl bs, by simp⟩
  | comp _ _ ih ih' =>
    intro as bs u hu
    obtain ⟨as', bs', u', ga', gb', hu', ha', hb', e'⟩ := ih' hu
    obtain ⟨as'', bs'', u'', ga, gb, hu'', ha, hb, e⟩ := ih hu'
    refine ⟨as'', bs'', u'', _, _, hu'', ha.comp ha', hb.comp hb', ?_⟩
    rw [Category.assoc, e', reassoc_of% e, tensorHom_comp_tensorHom]
  | @lift p ps qs g _ ih =>
    intro as bs u hu
    cases hu with
    | left _ hu =>
      obtain ⟨as', bs', u', ga, gb, hu', ha, hb, e⟩ := ih hu
      refine ⟨p :: as', bs', _, _, gb, hu'.left p, ha.lift p, hb, ?_⟩
      simp only [legsObj]
      rw [← whiskerLeft_comp_assoc, e, whiskerLeft_comp, Category.assoc, Category.assoc]
      congr 1
      rw [← id_tensorHom, ← id_tensorHom (F.X p) ga, ← associator_inv_naturality]
    | right _ hu =>
      obtain ⟨as', bs', u', ga, gb, hu', ha, hb, e⟩ := ih hu
      refine ⟨as', p :: bs', _, ga, _, hu'.right p, ha, hb.lift p, ?_⟩
      simp only [legsObj]
      rw [← whiskerLeft_comp_assoc, e, whiskerLeft_comp, Category.assoc, Category.assoc]
      congr 1
      rw [← id_tensorHom, ← id_tensorHom (F.X p) gb, tensorCrossing_naturality]
  | head p q ps =>
    intro as bs u hu
    cases hu with
    | @left _ _ as bs _ hu =>
      cases hu with
      | @left _ _ as _ u hu =>
        refine ⟨p :: q :: as, bs, _, _, _, (hu.left q).left p, .head p q as, .refl bs, ?_⟩
        simp only [legsObj, tensorHom_id, whiskerLeft_comp, Category.assoc]
        rw [← whiskerLeft_tensorCrossing_assoc]
        congr 1
        simp only [tensorCrossing]
        monoidal
      | @right _ _ _ bs u hu =>
        refine ⟨q :: as, p :: bs, _, _, _, (hu.left q).right p, .refl _, .refl _, ?_⟩
        simp only [legsObj, id_tensorHom_id, Category.comp_id, whiskerLeft_comp, Category.assoc]
        rw [← whiskerLeft_tensorCrossing_assoc]
        congr 1
        have h := tensorCrossing_tensor_middle (F.X p) (F.X q) (F.legsObj as) (F.legsObj bs)
        rw [← Iso.eq_comp_inv] at h
        rw [h]
        simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
          Category.id_comp]
    | @right _ _ as bs _ hu =>
      cases hu with
      | @left _ _ as _ u hu =>
        refine ⟨p :: as, q :: bs, _, _, _, (hu.right q).left p, .refl _, .refl _, ?_⟩
        simp only [legsObj, id_tensorHom_id, Category.comp_id, whiskerLeft_comp, Category.assoc]
        rw [← whiskerLeft_tensorCrossing_assoc]
        congr 1
        have h := tensorCrossing_tensor_middle (F.X q) (F.X p) (F.legsObj as) (F.legsObj bs)
        rw [← Iso.eq_comp_inv] at h
        rw [h]
        simp only [Category.assoc]
        rw [← whiskerLeft_comp_assoc (F.X q) (α_ _ _ _).inv, Iso.inv_hom_id, whiskerLeft_id,
          Category.id_comp, tensorCrossing_tensorCrossing_assoc]
      | @right _ _ _ bs u hu =>
        refine ⟨as, p :: q :: bs, _, _, _, (hu.right q).right p, .refl as, .head p q bs, ?_⟩
        simp only [legsObj, id_tensorHom, whiskerLeft_comp, Category.assoc]
        rw [← whiskerLeft_tensorCrossing_assoc, tensorCrossing_braid]

end FramedFrobenius

end CobordismLow
