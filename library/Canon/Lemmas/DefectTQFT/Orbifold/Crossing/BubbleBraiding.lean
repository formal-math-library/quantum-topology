/-
The bubble braiding is the average of the double crossing.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleVertex

/-!
# The bubble braiding and the double crossing

The weights of the double crossing and of the bubble differ by weights that run round the loop,
so the bubble braiding is the average of the double crossing.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.average_doubleCrossing`: this identity.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A map of the middle strand moves between the two crossings back. -/
theorem crossPairBar_mid {X Y S S' S'' R : C} (a : S ⊗ X ⟶ X ⊗ R) (g : R ⟶ S')
    (b : S' ⊗ Y ⟶ Y ⊗ S'') : crossPairBar (a ≫ X ◁ g) b = crossPairBar a (g ▷ Y ≫ b) := by
  simp [crossPairBar]

/-- A map of the lower strand moves to the crossing back of the first object. -/
theorem whiskerRight_crossPairBar {X Y S S' S'' R : C} (g : R ⟶ S) (a : S ⊗ X ⟶ X ⊗ S')
    (b : S' ⊗ Y ⟶ Y ⊗ S'') : g ▷ (X ⊗ Y) ≫ crossPairBar a b = crossPairBar (g ▷ X ≫ a) b := by
  simp [crossPairBar]

/-- A map of the upper strand moves to the crossing back of the second object. -/
theorem crossPairBar_whiskerLeft {X Y S S' S'' R : C} (a : S ⊗ X ⟶ X ⊗ S')
    (b : S' ⊗ Y ⟶ Y ⊗ S'') (g : S'' ⟶ R) :
    crossPairBar a b ≫ (X ⊗ Y) ◁ g = crossPairBar a (b ≫ Y ◁ g) := by
  simp [crossPairBar]

/-- A map of the first object below a crossing back of the pair. -/
theorem whiskerLeft_fst_crossPairBar {X X' Y S S' S'' : C} (f : X' ⟶ X) (a : S ⊗ X ⟶ X ⊗ S')
    (b : S' ⊗ Y ⟶ Y ⊗ S'') :
    S ◁ (f ▷ Y) ≫ crossPairBar a b = (α_ S X' Y).inv ≫ (S ◁ f ≫ a) ▷ Y ≫ (α_ X S' Y).hom ≫
      X ◁ b ≫ (α_ X Y S'').inv := by
  simp [crossPairBar]

/-- A map of the first object above a crossing back of the pair. -/
theorem crossPairBar_whiskerRight_fst {X Y S S' S'' : C} (a : S ⊗ X ⟶ X ⊗ S')
    (b : S' ⊗ Y ⟶ Y ⊗ S'') (f : X ⟶ X) :
    crossPairBar a b ≫ (f ▷ Y) ▷ S'' = crossPairBar (a ≫ f ▷ S') b := by
  simp only [crossPairBar, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject)

/-- The crossings of the bubble and the weights between them, with `ψ` on the outer regions. -/
def bubbleCore : (X.X ⊗ Y.X) ⊗ D.T ⟶ (Y.X ⊗ X.X) ⊗ D.T :=
  (X.rightWeight.hom ▷ Y.X) ▷ D.T ≫ crossPair (X.tau 1) (Y.tau 0) ≫
    ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom ≫ (D.sheetWeight 1).hom ≫
        (D.sheetWeight 1).hom) ▷ (X.X ⊗ Y.X) ≫ D.T ◁ (β_ X.X Y.X).hom ≫
      crossPairBar (Y.tauBar 0) (X.tauBar 1) ≫ (Y.rightWeight.hom ▷ X.X) ▷ D.T

/-- The crossing of the pair onto different sheets, in terms of the crossings. -/
theorem mixedPair_eq :
    mixedPair X Y = (X.X ⊗ Y.X) ◁ D.leftWeight.hom ≫ (X.rightWeight.hom ▷ Y.X) ▷ D.T ≫
      crossPair (X.tau 1) (Y.tau 0) ≫ ((D.sheetWeight 0).hom ≫
          (D.sheetWeight 1).hom) ▷ (X.X ⊗ Y.X) := by
  have hb : X.rightWeight.hom ▷ D.T ≫ X.tau 1 = X.X ◁ D.leftWeight.hom ≫ X.tau 1 :=
    X.rightWeight_comp (X.contraction_tau 1)
  have hs : X.X ◁ (D.sheetWeight 0).hom ≫ X.tau 1 = X.tau 1 ≫ (D.sheetWeight 0).hom ▷ X.X :=
    (X.isCrossing_tau 1).whiskerLeft_actRightBy_rev _
  have e : X.X ◁ (D.sheetWeight 0).hom ≫ X.sigma 1 = X.rightWeight.hom ▷ D.T ≫ X.tau 1 ≫
      ((D.sheetWeight 0).hom ≫ (D.sheetWeight 1).hom) ▷ X.X := by
    rw [sigma, weighted, reassoc_of% hb, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← D.leftWeight_sheetWeight 0, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hs,
      comp_whiskerRight]
  have e2 : (X.rightWeight.hom ▷ Y.X) ▷ D.T ≫ crossPair (X.tau 1) (Y.tau 0) =
      crossPair (X.rightWeight.hom ▷ D.T ≫ X.tau 1) (Y.tau 0) := by
    rw [whiskerRight_fst_crossPair]; rfl
  calc
    _ = (X.X ⊗ Y.X) ◁ D.leftWeight.hom ≫ crossPair (X.sigma 1) (Y.tau 0 ≫
        (D.sheetWeight 0).hom ▷ Y.X) := by
      rw [mixedPair, whiskerLeft_crossPair, sigma, sigma, weighted, weighted]
    _ = _ := by
      rw [← crossPair_mid, e, ← Category.assoc (X.rightWeight.hom ▷ D.T),
        ← crossPair_whiskerRight, ← reassoc_of% e2]

/-- The crossing back of the pair from different sheets, in terms of the crossings back. -/
theorem mixedPairBar_eq :
    mixedPairBar X Y = ((D.sheetWeight 0).hom ≫ (D.sheetWeight 1).hom) ▷ (Y.X ⊗ X.X) ≫
        crossPairBar (Y.tauBar 0) (X.tauBar 1) ≫
      (Y.rightWeight.hom ▷ X.X) ▷ D.T ≫ (Y.X ⊗ X.X) ◁ D.leftWeight.hom := by
  have hu : (D.sheetWeight 1).hom ▷ Y.X ≫ Y.tauBar 0 = Y.tauBar 0 ≫
      Y.X ◁ (D.sheetWeight 1).hom := by
    have h := actRightBy_naturality (Y.tauBar_right_other 0).symm D.psi.hom
    rwa [actRightBy_actSecondRight, actRightBy_actFirstRight] at h
  have hp : Y.tauBar 0 ≫ Y.X ◁ D.leftWeight.hom = Y.tauBar 0 ≫ Y.rightWeight.hom ▷ D.T := by
    have hl : D.A ◁ D.leftWeight.hom ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫
        D.leftWeight.hom := D.actLeft_leftWeight
    have hr : Y.rightWeight.hom ▷ D.A ≫ Y.bimodule.actRight =
        Y.bimodule.actRight ≫ Y.rightWeight.hom :=
      whiskerRight_actRightBy Y.bimodule.actRight_mul D.psi_mul_left D.psi_mul_right
    rw [← Y.tauBar_contraction 0, Category.assoc, Category.assoc,
      ← whiskerRight_comp_contraction D hr, ← whiskerLeft_comp_contraction D hl,
      Y.rightWeight_comp (Y.below_below)]
  have e : ((D.sheetWeight 0).hom ▷ Y.X ≫ Y.tauBar 0 ≫ Y.X ◁ D.leftWeight.hom) ≫
      Y.X ◁ (D.sheetWeight 1).hom =
      (((D.sheetWeight 0).hom ≫ (D.sheetWeight 1).hom) ▷ Y.X ≫ Y.tauBar 0) ≫
          Y.rightWeight.hom ▷ D.T := by
    simp only [Category.assoc, comp_whiskerRight]
    rw [← MonoidalCategory.whiskerLeft_comp, D.leftWeight_sheetWeight 1,
      MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hu, hp]
  calc
    _ = crossPairBar (((D.sheetWeight 0).hom ▷ Y.X ≫ Y.tauBar 0 ≫ Y.X ◁ D.leftWeight.hom) ≫
        Y.X ◁ (D.sheetWeight 1).hom)
        (X.tauBar 1 ≫ X.X ◁ D.leftWeight.hom) := by
      rw [crossPairBar_mid]
      rfl
    _ = _ := by
      rw [e, ← crossPairBar_whiskerRight_fst, ← whiskerRight_crossPairBar, Category.assoc,
        ← crossPairBar_whiskerLeft]
      simp only [Category.assoc, whisker_exchange]

/-- The double crossing between the weights below and above it. -/
theorem doubleCrossing_eq :
    doubleCrossing X Y = (X.X ⊗ Y.X) ◁ D.leftWeight.hom ≫ bubbleCore X Y ≫
        (Y.X ⊗ X.X) ◁ D.leftWeight.hom := by
  have hc : (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).hom = (D.sheetWeight 0).hom ≫
      (D.sheetWeight 1).hom := actRightBy_naturality (D.actAt_sheetWeight 0 1) _
  rw [doubleCrossing, mixedPair_eq, mixedPairBar_eq, bubbleCore]
  simp only [Category.assoc]
  congr 3
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc, reassoc_of% hc]

/-- The bubble braiding is the average of the double crossing. -/
theorem average_doubleCrossing :
    D.average (doubleCrossing X Y) = bubbleBraiding X Y := by
  have hp : D.leftWeight.hom ≫ D.bubbleWeight ≫ D.leftWeight.hom = D.sheetsWeight := by
    have hc (i : Fin 2) : (D.sheetWeight i).hom ≫ D.leftWeight.hom = D.leftWeight.hom ≫
        (D.sheetWeight i).hom :=
      (D.leftWeight_sheetWeight i).symm
    simp only [bubbleWeight, sheetsWeight, Category.assoc, hc, reassoc_of% hc]
    simp
  have hpb : D.bubbleWeight ≫ D.leftWeight.hom = D.leftWeight.hom ≫ D.bubbleWeight := by
    have hc (i : Fin 2) : (D.sheetWeight i).hom ≫ D.leftWeight.hom = D.leftWeight.hom ≫
        (D.sheetWeight i).hom :=
      (D.leftWeight_sheetWeight i).symm
    simp only [bubbleWeight, sheetsWeight, Category.assoc, hc, reassoc_of% hc]
    simp
  have hX : crossPair (X.tau 1) (Y.tau 0) ≫ D.T ◁ (X.rightWeight.hom ▷ Y.X) =
      (X.X ⊗ Y.X) ◁ (D.sheetWeight 1).hom ≫ crossPair (X.tau 1) (Y.tau 0) := by
    have hu : X.X ◁ (D.sheetWeight 1).hom ≫ X.tau 1 = X.tau 1 ≫ D.T ◁ X.rightWeight.hom :=
      (X.isCrossing_tau 1).whiskerLeft_actRightBy _
    have hu' : Y.X ◁ (D.sheetWeight 1).hom ≫ Y.tau 0 = Y.tau 0 ≫ (D.sheetWeight 1).hom ▷ Y.X :=
      (Y.isCrossing_tau 0).whiskerLeft_actRightBy_rev _
    rw [crossPair_whiskerLeft_fst, ← hu, crossPair_mid, ← hu', whiskerLeft_crossPair]
  have hY : D.T ◁ (Y.rightWeight.hom ▷ X.X) ≫ crossPairBar (Y.tauBar 0) (X.tauBar 1) =
      crossPairBar (Y.tauBar 0) (X.tauBar 1) ≫ (Y.X ⊗ X.X) ◁ (D.sheetWeight 0).hom := by
    have hs : D.T ◁ Y.rightWeight.hom ≫ Y.tauBar 0 = Y.tauBar 0 ≫ Y.X ◁ (D.sheetWeight 0).hom := by
      have h := actRightBy_naturality (Y.tauBar_right 0).symm D.psi.hom
      rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h
    have hs' : (D.sheetWeight 0).hom ▷ X.X ≫ X.tauBar 1 = X.tauBar 1 ≫
        X.X ◁ (D.sheetWeight 0).hom := by
      have h := actRightBy_naturality (X.tauBar_right_other 1).symm D.psi.hom
      rwa [actRightBy_actSecondRight, actRightBy_actFirstRight] at h
    rw [crossPairBar_whiskerLeft, ← hs', ← crossPairBar_mid, ← hs, whiskerLeft_fst_crossPairBar]
    rfl
  let rX := X.rightWeight.hom
  let rY := Y.rightWeight.hom
  let G := (rX ▷ Y.X) ▷ D.T ≫ crossPair (X.tau 1) (Y.tau 0) ≫
    (((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ≫ ((D.sheetWeight 1).hom ≫
        (D.sheetWeight 1).hom)) ▷ (X.X ⊗ Y.X) ≫
      D.T ◁ ((rX ≫ rX) ▷ Y.X ≫ X.X ◁ (rY ≫ rY)) ≫ D.T ◁ (β_ X.X Y.X).hom ≫
        crossPairBar (Y.tauBar 0) (X.tauBar 1) ≫ (rY ▷ X.X) ▷ D.T
  have e : G = (X.X ⊗ Y.X) ◁ ((D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom) ≫ bubbleCore X Y ≫
      (Y.X ⊗ X.X) ◁ ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) := by
    simp only [G, bubbleCore, Category.assoc]
    have hβ : D.T ◁ ((rX ≫ rX) ▷ Y.X ≫ X.X ◁ (rY ≫ rY)) ≫ D.T ◁ (β_ X.X Y.X).hom =
        (D.T ◁ (rX ▷ Y.X) ≫ D.T ◁ (rX ▷ Y.X)) ≫ D.T ◁ (β_ X.X Y.X).hom ≫
          D.T ◁ (rY ▷ X.X) ≫ D.T ◁ (rY ▷ X.X) := by
      simp only [← MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        braiding_naturality_right]
    rw [reassoc_of% hβ]
    calc
      _ = (rX ▷ Y.X) ▷ D.T ≫ ((crossPair (X.tau 1) (Y.tau 0) ≫ D.T ◁ (rX ▷ Y.X)) ≫
            D.T ◁ (rX ▷ Y.X)) ≫ ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom ≫
                (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom) ▷ (X.X ⊗ Y.X) ≫
                D.T ◁ (β_ X.X Y.X).hom ≫
          (D.T ◁ (rY ▷ X.X) ≫ D.T ◁ (rY ▷ X.X) ≫ crossPairBar (Y.tauBar 0) (X.tauBar 1)) ≫
            (rY ▷ X.X) ▷ D.T := by
        simp only [Category.assoc]
        rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
      _ = _ := by
        simp only [Category.assoc, rX, rY]
        rw [reassoc_of% hX, reassoc_of% hX, reassoc_of% hY, reassoc_of% hY]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange,
          whisker_exchange_assoc]
  have hb : bubbleBraiding X Y = ((D.phi ^ 2 : kˣ) : k) • loop θ G := by
    have hw : D.weightAt 0 ≫ D.weightAt 1 = ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ≫
        ((D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom) := rfl
    have hx : actRightBy X.bimodule.actRight D.psi.hom = rX := rfl
    have hy : actRightBy Y.bimodule.actRight D.psi.hom = rY := rfl
    have hG : G = (rX ▷ Y.X) ▷ D.T ≫ (crossPair (X.tau 1) (Y.tau 0) ≫
        (((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ≫ ((D.sheetWeight 1).hom ≫
            (D.sheetWeight 1).hom)) ▷ (X.X ⊗ Y.X) ≫
          D.T ◁ ((rX ≫ rX) ▷ Y.X ≫ X.X ◁ (rY ≫ rY)) ≫ D.T ◁ (β_ X.X Y.X).hom ≫
            crossPairBar (Y.tauBar 0) (X.tauBar 1)) ≫ (rY ▷ X.X) ▷ D.T := by
      simp only [G, Category.assoc]
    rw [hG, loop_whiskerRight_comp, loop_comp_whiskerRight]
    simp only [bubbleBraiding, loop, crossPair, crossPairBar, hw, hx, hy,
      MonoidalCategory.tensorHom_def]
    generalize ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ≫ ((D.sheetWeight 1).hom ≫
        (D.sheetWeight 1).hom) = w
    generalize rX ≫ rX = x
    generalize rY ≫ rY = y
    congr 1
    monoidal
  have hsu : (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).hom ≫
      (D.sheetWeight 0).hom = (D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom ≫
      (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom := by
    have hc : (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).hom = (D.sheetWeight 0).hom ≫
        (D.sheetWeight 1).hom := actRightBy_naturality (D.actAt_sheetWeight 0 1) _
    rw [reassoc_of% hc, reassoc_of% hc, hc, reassoc_of% hc]
  have hpp : (D.leftWeight.hom ≫ D.leftWeight.hom) ≫ D.bubbleWeight = D.sheetsWeight := by
    rw [Category.assoc, ← hpb, hp]
  have e' : loop θ (doubleCrossing X Y ≫ (Y.X ⊗ X.X) ◁ D.bubbleWeight) = loop θ G := by
    rw [e, doubleCrossing_eq, Category.assoc, Category.assoc, loop_whiskerLeft_comm,
      loop_whiskerLeft_comm]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [hpb, ← Category.assoc D.leftWeight.hom, hpp]
    simp only [sheetsWeight]; rw [hsu]
  rw [average, e', hb]

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT
