/-
Linear crossings, and their stability under weights, pairs and module maps.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Actions
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Nested
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Weights

/-!
# Crossings as maps of multimodules

A crossing of a bimodule onto a sheet of `T` is linear for all three actions and absorbs the two
contractions.  Such maps are stable under composition with maps of multimodules of `T`, under
pairing of two bimodules and under maps of bimodules.

* `DefectTQFT.SpecialOrbifoldDatum.IsLineMap`: an endomorphism of `T` linear for its actions.
* `DefectTQFT.SpecialOrbifoldDatum.IsCrossing`, `IsCrossingBar`: the linear crossings.
* `IsCrossing.weight`, `IsCrossing.pair`, `IsCrossing.conj`: the three operations.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The outer actions make the product of two bimodules a bimodule. -/
def pairBimodule {A M N : C} [MonObj A] (P : BimoduleStructure A A M)
    (Q : BimoduleStructure A A N) : BimoduleStructure A A (M ⊗ N) where
  actLeft := actFirstLeft P.actLeft N
  actRight := actSecondRight Q.actRight M
  one_actLeft := by
    simp only [actFirstLeft]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.one_actLeft]
    monoidal
  mul_actLeft := by
    simp only [actFirstLeft]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.mul_actLeft]
    monoidal
  actRight_one := by
    simp only [actSecondRight]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, Q.actRight_one]
    monoidal
  actRight_mul := by
    simp only [actSecondRight]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, Q.actRight_mul]
    monoidal
  actLeft_actRight := by
    simp only [actFirstLeft, actSecondRight]
    calc
      _ = 𝟙 _ ⊗≫ (P.actLeft ▷ (N ⊗ A) ≫ M ◁ Q.actRight) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

section Braided

variable [BraidedCategory C]

/-- Passing a product is passing the two factors in turn. -/
theorem crossLeftwards_pair (ov : Bool) (A X Y : C) :
    (BraidedCategory.crossLeftwards ov A (X ⊗ Y)).hom = (α_ X Y A).hom ≫
      X ◁ (BraidedCategory.crossLeftwards ov A Y).hom ≫ (α_ X A Y).inv ≫
        (BraidedCategory.crossLeftwards ov A X).hom ▷ Y ≫ (α_ A X Y).hom := by
  cases ov <;> simp [BraidedCategory.crossLeftwards]

end Braided

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- An endomorphism of `T` linear for the left action and for both sheets. -/
structure IsLineMap (a : D.T ⟶ D.T) : Prop where
  /-- It commutes with the left action. -/
  left : D.A ◁ a ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ a
  /-- It commutes with each sheet. -/
  sheet : ∀ i, a ▷ D.A ≫ D.actAt i = D.actAt i ≫ a

/-- The inverse of a line map is a line map. -/
theorem IsLineMap.inv {a : D.T ≅ D.T} (h : D.IsLineMap a.hom) : D.IsLineMap a.inv := by
  constructor
  · rw [← cancel_mono a.hom, Category.assoc, ← h.left, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp
  · intro i
    rw [← cancel_mono a.hom, Category.assoc, ← h.sheet i, ← comp_whiskerRight_assoc]
    simp

/-- The weight on the left region is a line map. -/
theorem isLineMap_leftWeight : D.IsLineMap D.leftWeight.hom :=
  ⟨D.actLeft_leftWeight, D.actAt_leftWeight⟩

/-- The weight on a sheet is a line map. -/
theorem isLineMap_sheetWeight (i : Fin 2) : D.IsLineMap (D.sheetWeight i).hom :=
  ⟨D.actLeft_sheetWeight i, D.actAt_sheetWeight i⟩

/-- A linear crossing of the bimodule `P` onto the sheet `i`. -/
structure IsCrossing {X : C} (P : BimoduleStructure D.A D.A X) (i : Fin 2)
    (t : X ⊗ D.T ⟶ D.T ⊗ X) : Prop where
  /-- It absorbs the contraction below. -/
  below_comp : contraction P.actRight D.bimodule.actLeft ≫ t = t
  /-- It absorbs the contraction above. -/
  comp_above : t ≫ contraction (D.actAt i) P.actLeft = t
  /-- It is linear on the left. -/
  left : actFirstLeft P.actLeft D.T ≫ t = D.A ◁ t ≫ actFirstLeft D.bimodule.actLeft X
  /-- The sheet crossed onto goes to the right action. -/
  right : actSecondRight (D.actAt i) X ≫ t = t ▷ D.A ≫ actSecondRight P.actRight D.T
  /-- The other sheet stays on `T`. -/
  rightOther : actSecondRight (D.actAt i.rev) X ≫ t =
    t ▷ D.A ≫ actFirstRight (decide (i = 0)) (D.actAt i.rev) X

/-- A linear crossing back of the bimodule `P` from the sheet `i`. -/
structure IsCrossingBar {X : C} (P : BimoduleStructure D.A D.A X) (i : Fin 2)
    (t : D.T ⊗ X ⟶ X ⊗ D.T) : Prop where
  /-- It absorbs the contraction above. -/
  above_comp : contraction (D.actAt i) P.actLeft ≫ t = t
  /-- It absorbs the contraction below. -/
  comp_below : t ≫ contraction P.actRight D.bimodule.actLeft = t
  /-- It is linear on the left. -/
  left : actFirstLeft D.bimodule.actLeft X ≫ t = D.A ◁ t ≫ actFirstLeft P.actLeft D.T
  /-- The right action goes to the sheet crossed from. -/
  right : actSecondRight P.actRight D.T ≫ t = t ▷ D.A ≫ actSecondRight (D.actAt i) X
  /-- The other sheet stays on `T`. -/
  rightOther : actFirstRight (decide (i = 0)) (D.actAt i.rev) X ≫ t =
    t ▷ D.A ≫ actSecondRight (D.actAt i.rev) X

variable {D}

/-- The crossings of an object are linear. -/
theorem CrossingObject.isCrossing_tau (X : D.CrossingObject) (i : Fin 2) :
    D.IsCrossing X.bimodule i (X.tau i) :=
  ⟨X.contraction_tau i, X.tau_contraction i, X.tau_left i, X.tau_right i, X.tau_right_other i⟩

/-- The crossings back of an object are linear. -/
theorem CrossingObject.isCrossingBar_tauBar (X : D.CrossingObject) (i : Fin 2) :
    D.IsCrossingBar X.bimodule i (X.tauBar i) :=
  ⟨X.contraction_tauBar i, X.tauBar_contraction i, X.tauBar_left i, X.tauBar_right i,
    X.tauBar_right_other i⟩

variable {X Y : C} {P : BimoduleStructure D.A D.A X} {Q : BimoduleStructure D.A D.A Y}
  {i : Fin 2} {a b : D.T ⟶ D.T}

/-- A linear crossing between two line maps is linear. -/
theorem IsCrossing.weight {t : X ⊗ D.T ⟶ D.T ⊗ X} (h : D.IsCrossing P i t)
    (ha : D.IsLineMap a) (hb : D.IsLineMap b) :
    D.IsCrossing P i (X ◁ a ≫ t ≫ b ▷ X) := by
  constructor
  · rw [← reassoc_of% whiskerLeft_comp_contraction D ha.left, reassoc_of% h.below_comp]
  · simp only [Category.assoc]
    rw [whiskerRight_comp_contraction D (hb.sheet i), reassoc_of% h.comp_above]
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actFirstLeft_natural_fst hb.left, ← reassoc_of% h.left,
      reassoc_of% actFirstLeft_natural_snd P.actLeft a]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_fst P.actRight b, ← reassoc_of% h.right,
      reassoc_of% actSecondRight_natural_snd (ha.sheet i) X]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [actFirstRight_natural_fst _ (hb.sheet i.rev), ← reassoc_of% h.rightOther,
      reassoc_of% actSecondRight_natural_snd (ha.sheet i.rev) X]

/-- A linear crossing back between two line maps is linear. -/
theorem IsCrossingBar.weight {t : D.T ⊗ X ⟶ X ⊗ D.T} (h : D.IsCrossingBar P i t)
    (ha : D.IsLineMap a) (hb : D.IsLineMap b) :
    D.IsCrossingBar P i (b ▷ X ≫ t ≫ X ◁ a) := by
  constructor
  · rw [← reassoc_of% whiskerRight_comp_contraction D (hb.sheet i), reassoc_of% h.above_comp]
  · simp only [Category.assoc]
    rw [whiskerLeft_comp_contraction D ha.left, reassoc_of% h.comp_below]
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actFirstLeft_natural_snd P.actLeft a, ← reassoc_of% h.left,
      reassoc_of% actFirstLeft_natural_fst hb.left X]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_snd (ha.sheet i), ← reassoc_of% h.right,
      reassoc_of% actSecondRight_natural_fst P.actRight b]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_snd (ha.sheet i.rev), ← reassoc_of% h.rightOther,
      reassoc_of% actFirstRight_natural_fst _ (hb.sheet i.rev) X]

/-- A map of bimodules at the far end keeps a crossing linear. -/
theorem IsCrossing.conj {X' : C} {P' : BimoduleStructure D.A D.A X'} {t : X ⊗ D.T ⟶ D.T ⊗ X}
    (h : D.IsCrossing P i t) {f : X' ⟶ X} {g : X ⟶ X'}
    (hfl : D.A ◁ f ≫ P.actLeft = P'.actLeft ≫ f) (hfr : f ▷ D.A ≫ P.actRight = P'.actRight ≫ f)
    (hgl : D.A ◁ g ≫ P'.actLeft = P.actLeft ≫ g) (hgr : g ▷ D.A ≫ P'.actRight = P.actRight ≫ g) :
    D.IsCrossing P' i (f ▷ D.T ≫ t ≫ D.T ◁ g) := by
  constructor
  · have e := whiskerRight_contraction (L := 𝟙_ C) (r := P'.actRight) (r' := P.actRight)
      (f := (λ_ X').hom ≫ f) (by rw [comp_whiskerRight_assoc, hfr]; simp) D.bimodule.actLeft
    have e' : f ▷ D.T ≫ contraction P.actRight D.bimodule.actLeft =
        contraction P'.actRight D.bimodule.actLeft ≫ f ▷ D.T := by
      rw [← cancel_epi ((α_ (𝟙_ C) X' D.T).inv ≫ (λ_ X').hom ▷ D.T)]
      simp only [comp_whiskerRight, Category.assoc] at e ⊢
      rw [← e]; monoidal
    rw [← reassoc_of% e', reassoc_of% h.below_comp]
  · have e := whiskerLeft_contraction (L := 𝟙_ C) (D.actAt i) (l := P.actLeft) (l' := P'.actLeft)
      (f := (ρ_ X).hom ≫ g) (by rw [MonoidalCategory.whiskerLeft_comp_assoc, hgl]; simp)
    have e' : D.T ◁ g ≫ contraction (D.actAt i) P'.actLeft =
        contraction (D.actAt i) P.actLeft ≫ D.T ◁ g := by
      rw [← cancel_epi ((α_ D.T X (𝟙_ C)).hom ≫ D.T ◁ (ρ_ X).hom)]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e ⊢
      rw [← e]; monoidal
    simp only [Category.assoc]
    rw [e', reassoc_of% h.comp_above]
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actFirstLeft_natural_snd, ← reassoc_of% h.left,
      reassoc_of% show D.A ◁ f ▷ D.T ≫ actFirstLeft P.actLeft D.T =
        actFirstLeft P'.actLeft D.T ≫ f ▷ D.T from ?_]
    simp only [actFirstLeft, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight, hfl]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [show (D.T ◁ g) ▷ D.A ≫ actSecondRight P'.actRight D.T =
        actSecondRight P.actRight D.T ≫ D.T ◁ g from ?_, ← reassoc_of% h.right,
      reassoc_of% actSecondRight_natural_fst (D.actAt i) f]
    simp only [actSecondRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, hgr]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [actFirstRight_natural_snd, ← reassoc_of% h.rightOther,
      reassoc_of% actSecondRight_natural_fst (D.actAt i.rev) f]

/-- Two crossings one after the other are a crossing of the product of bimodules. -/
theorem IsCrossing.pair {t : X ⊗ D.T ⟶ D.T ⊗ X} {t' : Y ⊗ D.T ⟶ D.T ⊗ Y}
    (h : D.IsCrossing P i t) (h' : D.IsCrossing Q i t') :
    D.IsCrossing (pairBimodule P Q) i
      ((α_ X Y D.T).hom ≫ X ◁ t' ≫ (α_ X D.T Y).inv ≫ t ▷ Y ≫ (α_ D.T X Y).hom) := by
  constructor
  · simp only [pairBimodule]
    rw [contraction_actSecondRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h'.below_comp]
  · simp only [pairBimodule, Category.assoc]
    rw [contraction_actFirstLeft]
    simp only [Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h.comp_above]
  · simp only [pairBimodule, actFirstLeft]
    calc
      _ = 𝟙 _ ⊗≫ (P.actLeft ▷ (Y ⊗ D.T) ≫ X ◁ t') ⊗≫ t ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (D.A ⊗ X) ◁ t' ⊗≫ (actFirstLeft P.actLeft D.T ≫ t) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [actFirstLeft]; monoidal
      _ = _ := by rw [h.left]; simp only [actFirstLeft]; monoidal
  · simp only [pairBimodule, actSecondRight]
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (actSecondRight (D.actAt i) Y ≫ t') ⊗≫ t ▷ Y ⊗≫ 𝟙 _ := by
        simp only [actSecondRight]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ t' ▷ D.A ⊗≫ ((X ⊗ D.T) ◁ Q.actRight ≫ t ▷ Y) ⊗≫ 𝟙 _ := by
        rw [h'.right]; simp only [actSecondRight]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ X ◁ (actSecondRight (D.actAt i.rev) Y ≫ t') ⊗≫ t ▷ Y ⊗≫ 𝟙 _ := by
        simp only [actSecondRight]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ t' ▷ D.A ⊗≫
          X ◁ D.T ◁ (BraidedCategory.crossLeftwards (decide (i = 0)) D.A Y).hom ⊗≫
          (actSecondRight (D.actAt i.rev) X ≫ t) ▷ Y ⊗≫ 𝟙 _ := by
        rw [h'.rightOther]; simp only [actSecondRight, actFirstRight]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ t' ▷ D.A ⊗≫
          ((X ⊗ D.T) ◁ (BraidedCategory.crossLeftwards (decide (i = 0)) D.A Y).hom ≫
            t ▷ (D.A ⊗ Y)) ⊗≫ actFirstRight (decide (i = 0)) (D.actAt i.rev) X ▷ Y ⊗≫ 𝟙 _ := by
        rw [h.rightOther]; simp only [actFirstRight]; monoidal
      _ = _ := by
        rw [whisker_exchange]
        simp only [actFirstRight, crossLeftwards_pair]
        monoidal

/-- A map of bimodules at the far end keeps a crossing back linear. -/
theorem IsCrossingBar.conj {X' : C} {P' : BimoduleStructure D.A D.A X'} {t : D.T ⊗ X ⟶ X ⊗ D.T}
    (h : D.IsCrossingBar P i t) {f : X' ⟶ X} {g : X ⟶ X'}
    (hfl : D.A ◁ f ≫ P.actLeft = P'.actLeft ≫ f) (hfr : f ▷ D.A ≫ P.actRight = P'.actRight ≫ f)
    (hgl : D.A ◁ g ≫ P'.actLeft = P.actLeft ≫ g) (hgr : g ▷ D.A ≫ P'.actRight = P.actRight ≫ g) :
    D.IsCrossingBar P' i (D.T ◁ f ≫ t ≫ g ▷ D.T) := by
  constructor
  · have e := whiskerLeft_contraction (L := 𝟙_ C) (D.actAt i) (l := P'.actLeft) (l' := P.actLeft)
      (f := (ρ_ X').hom ≫ f) (by rw [MonoidalCategory.whiskerLeft_comp_assoc, hfl]; simp)
    have e' : D.T ◁ f ≫ contraction (D.actAt i) P.actLeft =
        contraction (D.actAt i) P'.actLeft ≫ D.T ◁ f := by
      rw [← cancel_epi ((α_ D.T X' (𝟙_ C)).hom ≫ D.T ◁ (ρ_ X').hom)]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e ⊢
      rw [← e]; monoidal
    rw [← reassoc_of% e', reassoc_of% h.above_comp]
  · have e := whiskerRight_contraction (L := 𝟙_ C) (r := P.actRight) (r' := P'.actRight)
      (f := (λ_ X).hom ≫ g) (by rw [comp_whiskerRight_assoc, hgr]; simp) D.bimodule.actLeft
    have e' : g ▷ D.T ≫ contraction P'.actRight D.bimodule.actLeft =
        contraction P.actRight D.bimodule.actLeft ≫ g ▷ D.T := by
      rw [← cancel_epi ((α_ (𝟙_ C) X D.T).inv ≫ (λ_ X).hom ▷ D.T)]
      simp only [comp_whiskerRight, Category.assoc] at e ⊢
      rw [← e]; monoidal
    simp only [Category.assoc]
    rw [e', reassoc_of% h.comp_below]
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [show D.A ◁ g ▷ D.T ≫ actFirstLeft P'.actLeft D.T =
        actFirstLeft P.actLeft D.T ≫ g ▷ D.T from ?_, ← reassoc_of% h.left,
      reassoc_of% actFirstLeft_natural_snd D.bimodule.actLeft f]
    simp only [actFirstLeft, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight, hgl]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_fst, ← reassoc_of% h.right,
      reassoc_of% show (D.T ◁ f) ▷ D.A ≫ actSecondRight P.actRight D.T =
        actSecondRight P'.actRight D.T ≫ D.T ◁ f from ?_]
    simp only [actSecondRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, hfr]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_fst, ← reassoc_of% h.rightOther,
      reassoc_of% actFirstRight_natural_snd (decide (i = 0)) (D.actAt i.rev) f]

/-- Two crossings back one after the other are a crossing back of the product. -/
theorem IsCrossingBar.pair {t : D.T ⊗ X ⟶ X ⊗ D.T} {t' : D.T ⊗ Y ⟶ Y ⊗ D.T}
    (h : D.IsCrossingBar P i t) (h' : D.IsCrossingBar Q i t') :
    D.IsCrossingBar (pairBimodule P Q) i
      ((α_ D.T X Y).inv ≫ t ▷ Y ≫ (α_ X D.T Y).hom ≫ X ◁ t' ≫ (α_ X Y D.T).inv) := by
  constructor
  · simp only [pairBimodule]
    rw [contraction_actFirstLeft]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h.above_comp]
  · simp only [pairBimodule, Category.assoc]
    rw [contraction_actSecondRight]
    simp only [Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h'.comp_below]
  · simp only [pairBimodule, actFirstLeft]
    calc
      _ = 𝟙 _ ⊗≫ (actFirstLeft D.bimodule.actLeft X ≫ t) ▷ Y ⊗≫ X ◁ t' ⊗≫ 𝟙 _ := by
        simp only [actFirstLeft]; monoidal
      _ = 𝟙 _ ⊗≫ D.A ◁ t ▷ Y ⊗≫ (P.actLeft ▷ (D.T ⊗ Y) ≫ X ◁ t') ⊗≫ 𝟙 _ := by
        rw [h.left]; simp only [actFirstLeft]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  · simp only [pairBimodule, actSecondRight]
    calc
      _ = 𝟙 _ ⊗≫ ((D.T ⊗ X) ◁ Q.actRight ≫ t ▷ Y) ⊗≫ X ◁ t' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ t ▷ (Y ⊗ D.A) ⊗≫ X ◁ (actSecondRight Q.actRight D.T ≫ t') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [actSecondRight]; monoidal
      _ = _ := by rw [h'.right]; simp only [actSecondRight]; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (D.T ⊗ X) ◁ (BraidedCategory.crossLeftwards (decide (i = 0)) D.A Y).hom ⊗≫
          (actFirstRight (decide (i = 0)) (D.actAt i.rev) X ≫ t) ▷ Y ⊗≫ X ◁ t' ⊗≫ 𝟙 _ := by
        simp only [actFirstRight, crossLeftwards_pair]; monoidal
      _ = 𝟙 _ ⊗≫ ((D.T ⊗ X) ◁ (BraidedCategory.crossLeftwards (decide (i = 0)) D.A Y).hom ≫
          t ▷ (D.A ⊗ Y)) ⊗≫ X ◁ ((D.actAt i.rev) ▷ Y ≫ t') ⊗≫ 𝟙 _ := by
        rw [h.rightOther]; simp only [actSecondRight]; monoidal
      _ = 𝟙 _ ⊗≫ t ▷ (Y ⊗ D.A) ⊗≫
          X ◁ (actFirstRight (decide (i = 0)) (D.actAt i.rev) Y ≫ t') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [actFirstRight]; monoidal
      _ = _ := by rw [h'.rightOther]; simp only [actSecondRight]; monoidal

end SpecialOrbifoldDatum

end DefectTQFT
