/-
The monoidal structure of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairMaps
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.UnitObject

/-!
# `C_A` is monoidal

The tensor product over `A` with the crossings of pairs and the unit `A` make `C_A` a linear
monoidal category, and the projections make the forgetful functor lax monoidal.

## Main definitions

* `CrossingObject.monoidalCategory`: the structure.
* `CrossingObject.laxForget`: the lax monoidal structure of the forgetful functor.

## Main results

* `CrossingObject.pairProj_tensorHom`, `pairProj_associator`, `pairProj_leftUnitor`,
  `pairProj_rightUnitor`: the structure maps on pairs.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ}

omit [IsIdempotentComplete C] in
/-- The underlying map of a composite. -/
@[reassoc]
theorem comp_fst {X Y Z : D.CrossingObject} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

omit [IsIdempotentComplete C] in
/-- The underlying map of an identity. -/
theorem id_fst (X : D.CrossingObject) : (𝟙 X : X ⟶ X).1 = 𝟙 X.X := rfl

omit [IsIdempotentComplete C] in
/-- An isomorphism of the underlying objects that is a morphism of `C_A` is an isomorphism. -/
def isoMk {X Y : D.CrossingObject} (f : X ⟶ Y) (g : Y.X ⟶ X.X) (h₁ : f.1 ≫ g = 𝟙 X.X)
    (h₂ : g ≫ f.1 = 𝟙 Y.X) : X ≅ Y where
  hom := f
  inv := ⟨g, by
      have : IsIso f.1 := ⟨g, h₁, h₂⟩
      rw [← cancel_mono f.1, Category.assoc, Category.assoc, ← f.2.1, ← whiskerLeft_comp_assoc,
        h₂]
      simp, by
      have : IsIso f.1 := ⟨g, h₁, h₂⟩
      rw [← cancel_mono f.1, Category.assoc, Category.assoc, ← f.2.2.1, ← comp_whiskerRight_assoc,
        h₂]
      simp, fun i => by
      have : IsIso f.1 := ⟨g, h₁, h₂⟩
      rw [← cancel_mono (D.T ◁ f.1), Category.assoc, Category.assoc, ← f.2.2.2 i,
        ← comp_whiskerRight_assoc, h₂, ← MonoidalCategory.whiskerLeft_comp, h₂]
      simp⟩
  hom_inv_id := Subtype.ext h₁
  inv_hom_id := Subtype.ext h₂

variable {X X' Y Y' Z W : D.CrossingObject}

instance isSplitEpi_pairProj_whiskerRight (X Y : D.CrossingObject) (Z : C) :
    IsSplitEpi (pairProj X Y ▷ Z) :=
  IsSplitEpi.mk' ⟨pairIncl X Y ▷ Z, by rw [← comp_whiskerRight, pairIncl_proj, id_whiskerRight]⟩

instance epi_pairProj_whiskerRight₂ (X Y : D.CrossingObject) (Z W : C) :
    Epi ((pairProj X Y ▷ Z) ▷ W) :=
  inferInstanceAs (Epi ((tensorRight W).map (pairProj X Y ▷ Z)))

instance epi_whiskerLeft_pairProj₂ (X Y : D.CrossingObject) (Z W : C) :
    Epi (W ◁ (pairProj X Y ▷ Z)) :=
  inferInstanceAs (Epi ((tensorLeft W).map (pairProj X Y ▷ Z)))

/-- A pair of morphisms followed by the projection is balanced. -/
theorem tensorHom_pairProj_isBalanced (f : X ⟶ X') (g : Y ⟶ Y') :
    IsBalancedPairing X.bimodule.actRight Y.bimodule.actLeft ((f.1 ⊗ₘ g.1) ≫ pairProj X' Y') := by
  have hb := pairProj_isBalanced X' Y'
  unfold IsBalancedPairing at hb ⊢
  calc
    _ = ((X.bimodule.actRight ≫ f.1) ▷ Y.X ≫ X'.X ◁ g.1) ≫ pairProj X' Y' := by
      simp [MonoidalCategory.tensorHom_def]
    _ = (((f.1 ▷ D.A) ▷ Y.X ≫ (X'.X ⊗ D.A) ◁ g.1) ≫ X'.bimodule.actRight ▷ Y'.X) ≫
        pairProj X' Y' := by
      rw [← f.2.2.1, comp_whiskerRight]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc]
    _ = ((f.1 ▷ D.A) ▷ Y.X ≫ (X'.X ⊗ D.A) ◁ g.1) ≫ (α_ X'.X D.A Y'.X).hom ≫
          X'.X ◁ Y'.bimodule.actLeft ≫ pairProj X' Y' := by
      simp only [Category.assoc]
      rw [hb]
    _ = (α_ X.X D.A Y.X).hom ≫ f.1 ▷ (D.A ⊗ Y.X) ≫
          X'.X ◁ (D.A ◁ g.1 ≫ Y'.bimodule.actLeft) ≫ pairProj X' Y' := by
      simp
    _ = _ := by
      rw [g.2.1, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.tensorHom_def,
        Category.assoc, ← whisker_exchange_assoc]

/-- The product of two morphisms. -/
def pairHom (f : X ⟶ X') (g : Y ⟶ Y') : pairObject X Y ⟶ pairObject X' Y' :=
  pairLift X Y ((f.1 ⊗ₘ g.1) ≫ pairProj X' Y') (tensorHom_pairProj_isBalanced f g)
    (by
      rw [MonoidalCategory.whiskerLeft_comp_assoc, pairProj_left, ← Category.assoc,
        ← Category.assoc]
      congr 1
      simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      rw [actFirstLeft_natural_snd, ← Category.assoc, actFirstLeft_natural_fst f.2.1,
        Category.assoc])
    (by
      rw [comp_whiskerRight_assoc, pairProj_right, ← Category.assoc, ← Category.assoc]
      congr 1
      simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
      rw [actSecondRight_natural_snd g.2.2.1, ← Category.assoc, actSecondRight_natural_fst,
        Category.assoc])
    (fun i => by
      rw [comp_whiskerRight_assoc, pairProj_tau, MonoidalCategory.whiskerLeft_comp,
        reassoc_of% (Hom.pairTau_comm f g i)])

/-- The product of two morphisms on a pair. -/
@[reassoc]
theorem pairProj_pairHom (f : X ⟶ X') (g : Y ⟶ Y') :
    pairProj X Y ≫ (pairHom f g).1 = (f.1 ⊗ₘ g.1) ≫ pairProj X' Y' :=
  pairProj_lift X Y _ _ _ _ _

/-- The map of the triple onto the product that is bracketed to the right. -/
def assocMap (X Y Z : D.CrossingObject) :
    (pairObject X Y).X ⊗ Z.X ⟶ (pairObject X (pairObject Y Z)).X :=
  pairIncl X Y ▷ Z.X ≫ (α_ X.X Y.X Z.X).hom ≫ X.X ◁ pairProj Y Z ≫ pairProj X (pairObject Y Z)

/-- The bracketing to the right is balanced between the first two. -/
theorem triple_isBalanced (X Y Z : D.CrossingObject) :
    IsBalancedPairing X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft Z.X)
      (X.X ◁ pairProj Y Z ≫ pairProj X (pairObject Y Z)) := by
  have hb := pairProj_isBalanced X (pairObject Y Z)
  unfold IsBalancedPairing at hb ⊢
  rw [← whisker_exchange_assoc, hb, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc X.X (D.A ◁ pairProj Y Z), pairProj_left,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The bracketing to the left is balanced between the last two. -/
theorem triple_isBalanced' (X Y Z : D.CrossingObject) :
    IsBalancedPairing (actSecondRight Y.bimodule.actRight X.X) Z.bimodule.actLeft
      (pairProj X Y ▷ Z.X ≫ pairProj (pairObject X Y) Z) := by
  have hb := pairProj_isBalanced (pairObject X Y) Z
  unfold IsBalancedPairing at hb ⊢
  rw [← comp_whiskerRight_assoc, ← pairProj_right, comp_whiskerRight_assoc, hb,
    associator_naturality_left_assoc, ← whisker_exchange_assoc]

/-- The map onto the product on the triple. -/
@[reassoc]
theorem pairProj_assocMap (X Y Z : D.CrossingObject) :
    pairProj X Y ▷ Z.X ≫ assocMap X Y Z =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ pairProj Y Z ≫ pairProj X (pairObject Y Z) := by
  refine pairProj_incl_whiskerRight_comp X Y ?_
  rw [Iso.inv_hom_id_assoc]
  exact triple_isBalanced X Y Z

/-- The crossings of a triple agree for either bracketing. -/
theorem assocMap_tau (X Y Z : D.CrossingObject) (i : Fin 2) :
    assocMap X Y Z ▷ D.T ≫ (pairObject X (pairObject Y Z)).tau i =
      pairTau (pairObject X Y) Z i ≫ D.T ◁ assocMap X Y Z := by
  rw [← cancel_epi ((pairProj X Y ▷ Z.X) ▷ D.T), ← comp_whiskerRight_assoc, pairProj_assocMap,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc, pairProj_tau, pairTau_eq X (pairObject Y Z),
    pairTau_eq (pairObject X Y) Z]
  have h1 : (X.X ◁ pairProj Y Z) ▷ D.T ≫ crossPair (X.weightedTau i) ((pairObject Y Z).tau i) =
      crossPair (X.weightedTau i) (pairTau Y Z i) ≫ D.T ◁ (X.X ◁ pairProj Y Z) := by
    simpa using crossPair_natural (f := 𝟙 X.X) (a := X.weightedTau i) (a' := X.weightedTau i)
      (by simp) (pairProj_tau Y Z i)
  have h2 : (pairProj X Y ▷ Z.X) ▷ D.T ≫ crossPair ((pairObject X Y).weightedTau i) (Z.tau i) =
      crossPair (crossPair (X.weightedTau i) (Y.weightedTau i)) (Z.tau i) ≫
        D.T ◁ (pairProj X Y ▷ Z.X) := by
    simpa using crossPair_natural (g := 𝟙 Z.X) (b := Z.tau i) (b' := Z.tau i)
      (pairProj_weightedTau X Y i) (by simp)
  rw [reassoc_of% h1, reassoc_of% h2, pairTau_eq Y Z, ← reassoc_of% (crossPair_assoc
    (X.weightedTau i) (Y.weightedTau i) (Z.tau i))]
  simp only [← MonoidalCategory.whiskerLeft_comp]
  rw [pairProj_assocMap]

/-- The associator as a morphism. -/
def assocHom (X Y Z : D.CrossingObject) :
    pairObject (pairObject X Y) Z ⟶ pairObject X (pairObject Y Z) :=
  pairLift (pairObject X Y) Z (assocMap X Y Z)
    (by
      have hq := pairProj_isBalanced Y Z
      unfold IsBalancedPairing at hq ⊢
      rw [← cancel_epi ((pairProj X Y ▷ D.A) ▷ Z.X), ← comp_whiskerRight_assoc, pairProj_right,
        comp_whiskerRight_assoc, pairProj_assocMap, associator_naturality_left_assoc,
        ← whisker_exchange_assoc, pairProj_assocMap]
      calc
        _ = 𝟙 _ ⊗≫ X.X ◁ (Y.bimodule.actRight ▷ Z.X ≫
            pairProj Y Z) ⊗≫ pairProj X (pairObject Y Z) := by
          simp only [actSecondRight]; monoidal
        _ = _ := by rw [hq]; monoidal)
    (by
      rw [← cancel_epi (D.A ◁ (pairProj X Y ▷ Z.X)), ← whiskerLeft_comp_assoc, pairProj_assocMap]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [pairProj_left, actFirstLeft_natural_snd_assoc,
        reassoc_of% (actFirstLeft_natural_fst (pairProj_left X Y) Z.X), pairProj_assocMap]
      simp only [actFirstLeft]
      monoidal)
    (by
      rw [← cancel_epi ((pairProj X Y ▷ Z.X) ▷ D.A), ← comp_whiskerRight_assoc, pairProj_assocMap]
      simp only [comp_whiskerRight, Category.assoc]
      rw [pairProj_right, actSecondRight_natural_snd_assoc (pairProj_right Y Z),
        reassoc_of% (actSecondRight_natural_fst Z.bimodule.actRight (pairProj X Y)),
            pairProj_assocMap]
      simp only [actSecondRight]
      monoidal)
    (assocMap_tau X Y Z)

/-- The associator. -/
def assocIso (X Y Z : D.CrossingObject) :
    pairObject (pairObject X Y) Z ≅ pairObject X (pairObject Y Z) :=
  isoMk (assocHom X Y Z)
    (pairIncl X (pairObject Y Z) ≫ X.X ◁ pairIncl Y Z ≫ (α_ X.X Y.X Z.X).inv ≫ pairProj X Y ▷ Z.X ≫
      pairProj (pairObject X Y) Z)
    (by
      have hk : IsBalancedPairing X.bimodule.actRight (pairObject Y Z).bimodule.actLeft
          (X.X ◁ pairIncl Y Z ≫ (α_ X.X Y.X Z.X).inv ≫ pairProj X Y ▷ Z.X ≫
              pairProj (pairObject X Y) Z) := by
        have hp := pairProj_isBalanced X Y
        unfold IsBalancedPairing at hp ⊢
        rw [← whisker_exchange_assoc, ← cancel_epi ((α_ X.X D.A (pairObject Y Z).X).inv)]
        simp only [Iso.inv_hom_id_assoc]
        rw [← whiskerLeft_comp_assoc X.X (pairObject Y Z).bimodule.actLeft,
          show (pairObject Y Z).bimodule.actLeft ≫ pairIncl Y Z =
            D.A ◁ pairIncl Y Z ≫ actFirstLeft Y.bimodule.actLeft Z.X from
            (tensorOverIncl_left Y.bimodule Z.bimodule D.comul_mul).symm,
          MonoidalCategory.whiskerLeft_comp_assoc, ← associator_inv_naturality_right_assoc]
        congr 1
        calc
          _ = 𝟙 _ ⊗≫ (X.bimodule.actRight ▷ Y.X ≫
              pairProj X Y) ▷ Z.X ⊗≫ pairProj (pairObject X Y) Z := by
            monoidal
          _ = _ := by rw [hp]; simp only [actFirstLeft]; monoidal
      rw [← cancel_epi (pairProj (pairObject X Y) Z), ← cancel_epi (pairProj X Y ▷ Z.X)]
      simp only [assocHom, Category.comp_id]
      rw [pairProj_lift_assoc, pairProj_assocMap_assoc, pairProj_incl_comp X (pairObject Y Z) hk,
        whiskerLeft_pairProj_incl_comp Y Z (by
          rw [Iso.hom_inv_id_assoc]; exact triple_isBalanced' X Y Z)]
      simp)
    (by
      rw [← cancel_epi (pairProj X (pairObject Y Z)), ← cancel_epi (X.X ◁ pairProj Y Z)]
      simp only [Category.assoc, Category.comp_id]
      have hk : IsBalancedPairing X.bimodule.actRight (pairObject Y Z).bimodule.actLeft
          (X.X ◁ pairIncl Y Z ≫ (α_ X.X Y.X Z.X).inv ≫ pairProj X Y ▷ Z.X ≫
              pairProj (pairObject X Y) Z ≫
            (assocHom X Y Z).1) := by
        simp only [assocHom]
        rw [pairProj_lift, pairProj_assocMap, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
          pairIncl_proj]
        simpa using pairProj_isBalanced X (pairObject Y Z)
      rw [pairProj_incl_comp X (pairObject Y Z) hk]
      simp only [assocHom]
      rw [pairProj_lift, pairProj_assocMap, Iso.inv_hom_id_assoc,
          ← whiskerLeft_comp_assoc (X.X) (pairIncl Y Z),
        pairIncl_proj]
      simp)

/-- The associator on a triple. -/
@[reassoc]
theorem pairProj_assocIso (X Y Z : D.CrossingObject) :
    pairProj (pairObject X Y) Z ≫ (assocIso X Y Z).hom.1 = assocMap X Y Z := by
  simp only [assocIso, isoMk, assocHom]
  exact pairProj_lift ..

omit [IsIdempotentComplete C] in
/-- The weighted crossing of the unit. -/
theorem unitObject_weightedTau (i : Fin 2) :
    D.unitObject.weightedTau i = D.bimodule.actLeft ≫ coRight (D.actAt i) := by
  change actRightBy μ[D.A] D.psi.hom ▷ D.T ≫ D.unitTau i ≫
    D.T ◁ actRightBy μ[D.A] D.psi.hom = _
  rw [actRightBy_mul D.isCentralEnd_psi, unitTau_eq_psi]
  simp

omit [IsIdempotentComplete C] in
/-- The weights of the unit absorb those of a weighted crossing. -/
theorem unitWeight_weightedTau (X : D.CrossingObject) (i : Fin 2) :
    X.X ◁ D.unitWeight i ≫ X.weightedTau i = X.tau i := by
  simp only [weightedTau]
  rw [show D.unitWeight i = actLeftBy D.bimodule.actLeft D.psi.inv ≫
      actRightBy (D.actAt i) D.psi.inv from rfl, MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_exchange_assoc, reassoc_of% (X.actAtBy_tau i D.psi.inv),
    ← MonoidalCategory.whiskerLeft_comp, psi_inv_psi, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, ← Category.assoc, whisker_exchange, Category.assoc,
    ← X.actRightBy_tau i D.psi.inv, ← comp_whiskerRight_assoc, psi_psi_inv]
  simp

/-- The left unitor as a morphism. -/
def unitHomLeft (X : D.CrossingObject) : pairObject D.unitObject X ⟶ X :=
  pairLift D.unitObject X X.bimodule.actLeft
    X.bimodule.mul_actLeft
    (by
      change _ = ((α_ D.A D.A X.X).inv ≫ μ[D.A] ▷ X.X) ≫ X.bimodule.actLeft
      rw [Category.assoc, X.bimodule.mul_actLeft, Iso.inv_hom_id_assoc]
      rfl)
    (by
      change X.bimodule.actLeft ▷ D.A ≫ X.bimodule.actRight =
        ((α_ D.A X.X D.A).hom ≫ D.A ◁ X.bimodule.actRight) ≫ X.bimodule.actLeft
      rw [X.bimodule.actLeft_actRight, Category.assoc])
    (fun i => by
      change X.bimodule.actLeft ▷ D.T ≫ X.tau i = _
      have hc := coRight_contraction (D.actAt i) X.bimodule.actLeft
      have ht := X.tau_left i
      simp only [actFirstLeft, Category.assoc] at ht
      symm
      rw [pairTau_eq, unitObject_weightedTau]
      calc
        _ = (α_ D.A X.X D.T).hom ≫ D.A ◁ X.tau i ≫ (α_ D.A D.T X.X).inv ≫
            D.bimodule.actLeft ▷ X.X ≫ (coRight (D.actAt i) ▷ X.X ≫ (α_ D.T D.A X.X).hom ≫
              D.T ◁ X.bimodule.actLeft) := by
          simp [crossPair, unitObject]
        _ = _ := by rw [hc, ← reassoc_of% ht, X.tau_contraction, Iso.hom_inv_id_assoc])

/-- The map of the left unitor on a pair. -/
theorem pairProj_unitHomLeft (X : D.CrossingObject) :
    pairProj D.unitObject X ≫ (unitHomLeft X).1 = X.bimodule.actLeft :=
  pairProj_lift ..

/-- The left unitor. -/
def unitIsoLeft (X : D.CrossingObject) :
    pairObject D.unitObject X ≅ X :=
  isoMk (unitHomLeft X) (coLeft X.bimodule.actLeft ≫ pairProj D.unitObject X)
    (by
      refine (cancel_epi (pairProj D.unitObject X)).1 ?_
      refine ((reassoc_of% (pairProj_unitHomLeft X)) _).trans ?_
      refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.comp_id _).symm
      exact (congrArg (· ≫
          pairProj D.unitObject X) (act_coLeft (A := D.A) X.bimodule.mul_actLeft)).trans
        (contraction_tensorOverProj D.unitObject.bimodule X.bimodule D.comul_mul))
    ((Category.assoc _ _ _).trans ((congrArg (coLeft X.bimodule.actLeft ≫ ·)
      (pairProj_unitHomLeft X)).trans
        (coLeft_act D.comul_mul X.bimodule.one_actLeft X.bimodule.mul_actLeft)))

/-- The right unitor as a morphism. -/
def unitHomRight (X : D.CrossingObject) : pairObject X D.unitObject ⟶ X :=
  pairLift X D.unitObject X.bimodule.actRight
    (by
      change X.bimodule.actRight ▷ D.A ≫ X.bimodule.actRight =
        (α_ X.X D.A D.A).hom ≫ X.X ◁ μ[D.A] ≫ X.bimodule.actRight
      rw [X.bimodule.actRight_mul, Iso.hom_inv_id_assoc])
    (by
      change _ = ((α_ D.A X.X D.A).inv ≫ X.bimodule.actLeft ▷ D.A) ≫ X.bimodule.actRight
      rw [Category.assoc, X.bimodule.actLeft_actRight, Iso.inv_hom_id_assoc]
      rfl)
    (by
      change _ = ((α_ X.X D.A D.A).hom ≫ X.X ◁ μ[D.A]) ≫ X.bimodule.actRight
      rw [Category.assoc, X.bimodule.actRight_mul, Iso.hom_inv_id_assoc]
      rfl)
    (fun i => by
      change X.bimodule.actRight ▷ D.T ≫ X.tau i = _
      have hw := X.weightedTau_right i
      have hb := X.tau_isBalanced i
      unfold IsBalancedPairing at hb
      simp only [actSecondRight, Category.assoc] at hw
      symm
      rw [pairTau_eq]
      change crossPair (Y := D.A) (X.weightedTau i) (D.unitTau i) ≫
        D.T ◁ X.bimodule.actRight = _
      calc
        _ = (α_ X.X D.A D.T).hom ≫ X.X ◁ D.unitTau i ≫ (α_ X.X D.T D.A).inv ≫
            (X.weightedTau i ▷ D.A ≫ (α_ D.T X.X D.A).hom ≫ D.T ◁ X.bimodule.actRight) := by
          simp [crossPair]
        _ = (α_ X.X D.A D.T).hom ≫ X.X ◁ (D.bimodule.actLeft ≫ D.unitWeight i ≫
            coRight (D.actAt i) ≫ D.actAt i) ≫ X.weightedTau i := by
          rw [← hw, unitTau_eq]
          simp
        _ = _ := by
          rw [coRight_act D.comul_mul (D.actAt_one i) (D.actAt_mul i), Category.comp_id,
            MonoidalCategory.whiskerLeft_comp_assoc, unitWeight_weightedTau, hb])

/-- The map of the right unitor on a pair. -/
theorem pairProj_unitHomRight (X : D.CrossingObject) :
    pairProj X D.unitObject ≫ (unitHomRight X).1 = X.bimodule.actRight :=
  pairProj_lift ..

/-- The right unitor. -/
def unitIsoRight (X : D.CrossingObject) :
    pairObject X D.unitObject ≅ X :=
  isoMk (unitHomRight X) (coRight X.bimodule.actRight ≫ pairProj X D.unitObject)
    (by
      refine (cancel_epi (pairProj X D.unitObject)).1 ?_
      refine ((reassoc_of% (pairProj_unitHomRight X)) _).trans ?_
      refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.comp_id _).symm
      exact (congrArg (· ≫
          pairProj X D.unitObject) (act_coRight (A := D.A) X.bimodule.actRight_mul)).trans
        (contraction_tensorOverProj X.bimodule D.unitObject.bimodule D.comul_mul))
    ((Category.assoc _ _ _).trans ((congrArg (coRight X.bimodule.actRight ≫ ·)
      (pairProj_unitHomRight X)).trans
        (coRight_act D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul)))

/-- The product, unit, associator and unitors of `C_A`. -/
@[instance_reducible]
def monoidalCategoryStruct : MonoidalCategoryStruct D.CrossingObject where
  tensorObj X Y := pairObject X Y
  whiskerLeft X _ _ g := pairHom (𝟙 X) g
  whiskerRight f Y := pairHom f (𝟙 Y)
  tensorHom f g := pairHom f g
  tensorUnit := D.unitObject
  associator X Y Z := assocIso X Y Z
  leftUnitor X := unitIsoLeft X
  rightUnitor X := unitIsoRight X

section Struct

attribute [local instance] monoidalCategoryStruct

/-- The product of morphisms on a pair. -/
@[reassoc]
theorem pairProj_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') :
    pairProj X Y ≫ (f ⊗ₘ g : X ⊗ Y ⟶ X' ⊗ Y').1 = (f.1 ⊗ₘ g.1) ≫ pairProj X' Y' :=
  pairProj_pairHom f g

/-- A morphism beside an object on a pair. -/
@[reassoc]
theorem pairProj_whiskerLeft (X : D.CrossingObject) (g : Y ⟶ Y') :
    pairProj X Y ≫ (X ◁ g : X ⊗ Y ⟶ X ⊗ Y').1 = X.X ◁ g.1 ≫ pairProj X Y' :=
  (pairProj_pairHom (𝟙 X) g).trans (by rw [id_fst, id_tensorHom])

/-- A morphism before an object on a pair. -/
@[reassoc]
theorem pairProj_whiskerRight (f : X ⟶ X') (Y : D.CrossingObject) :
    pairProj X Y ≫ (f ▷ Y : X ⊗ Y ⟶ X' ⊗ Y).1 = f.1 ▷ Y.X ≫ pairProj X' Y :=
  (pairProj_pairHom f (𝟙 Y)).trans (by rw [id_fst, tensorHom_id])

/-- The associator on a triple. -/
@[reassoc]
theorem pairProj_associator (X Y Z : D.CrossingObject) :
    pairProj X Y ▷ Z.X ≫ pairProj (X ⊗ Y) Z ≫ (α_ X Y Z).hom.1 =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ pairProj Y Z ≫ pairProj X (Y ⊗ Z) :=
  (congrArg (pairProj X Y ▷ Z.X ≫ ·) (pairProj_assocIso X Y Z)).trans (pairProj_assocMap X Y Z)

/-- The left unitor on a pair. -/
@[reassoc]
theorem pairProj_leftUnitor (X : D.CrossingObject) :
    pairProj D.unitObject X ≫ (λ_ X).hom.1 = X.bimodule.actLeft :=
  pairProj_unitHomLeft X

/-- The right unitor on a pair. -/
@[reassoc]
theorem pairProj_rightUnitor (X : D.CrossingObject) :
    pairProj X D.unitObject ≫ (ρ_ X).hom.1 = X.bimodule.actRight :=
  pairProj_unitHomRight X

/-- The monoidal category `C_A`. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory D.CrossingObject where
  __ := monoidalCategoryStruct (D := D)
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    refine pairObject_hom_ext X₁ X₂ ?_
    rw [comp_fst, pairProj_whiskerRight_assoc, pairProj_whiskerLeft, pairProj_tensorHom,
      MonoidalCategory.tensorHom_def, Category.assoc]
  id_tensorHom_id X Y := by
    refine pairObject_hom_ext X Y ?_
    rw [pairProj_tensorHom]
    simp only [id_fst, id_tensorHom_id, Category.id_comp]
    exact (Category.comp_id _).symm
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    refine pairObject_hom_ext X₁ X₂ ?_
    rw [comp_fst, pairProj_tensorHom_assoc, pairProj_tensorHom, pairProj_tensorHom,
      tensorHom_comp_tensorHom_assoc, comp_fst, comp_fst]
  whiskerLeft_id X Y := by
    refine pairObject_hom_ext X Y ?_
    rw [pairProj_whiskerLeft]
    simp only [id_fst, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact (Category.comp_id _).symm
  id_whiskerRight X Y := by
    refine pairObject_hom_ext X Y ?_
    rw [pairProj_whiskerRight]
    simp only [id_fst, id_whiskerRight, Category.id_comp]
    exact (Category.comp_id _).symm
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f g h := by
    refine pairObject_hom_ext (X₁ ⊗ X₂) X₃ ((cancel_epi (pairProj X₁ X₂ ▷ X₃.X)).1 ?_)
    rw [comp_fst, comp_fst, pairProj_tensorHom_assoc, pairProj_associator_assoc,
      pairProj_tensorHom]
    simp only [MonoidalCategory.tensorHom_def, Category.assoc]
    rw [← comp_whiskerRight_assoc, pairProj_tensorHom, comp_whiskerRight_assoc,
      ← whisker_exchange_assoc, pairProj_associator,
          ← whisker_exchange_assoc (h := pairProj Y₁ (Y₂ ⊗ Y₃)),
      ← whiskerLeft_comp_assoc X₁.X (pairProj X₂ X₃), pairProj_tensorHom]
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
    monoidal
  leftUnitor_naturality {X Y} f := by
    refine pairObject_hom_ext D.unitObject X ?_
    rw [comp_fst, comp_fst, pairProj_leftUnitor_assoc]
    exact ((pairProj_whiskerLeft_assoc D.unitObject f _).trans
      (congrArg (D.A ◁ f.1 ≫ ·) (pairProj_leftUnitor Y))).trans f.2.1
  rightUnitor_naturality {X Y} f := by
    refine pairObject_hom_ext X D.unitObject ?_
    rw [comp_fst, comp_fst, pairProj_rightUnitor_assoc]
    exact ((pairProj_whiskerRight_assoc f D.unitObject _).trans
      (congrArg (f.1 ▷ D.A ≫ ·) (pairProj_rightUnitor Y))).trans f.2.2.1
  pentagon W X Y Z := by
    refine pairObject_hom_ext ((W ⊗ X) ⊗ Y) Z
      ((cancel_epi (pairProj (W ⊗ X) Y ▷ Z.X)).1 ((cancel_epi ((pairProj W X ▷ Y.X) ▷ Z.X)).1 ?_))
    simp only [comp_fst]
    rw [pairProj_whiskerRight_assoc, ← comp_whiskerRight_assoc (pairProj (W ⊗ X) Y),
      ← comp_whiskerRight_assoc, pairProj_associator]
    simp only [comp_whiskerRight, Category.assoc]
    rw [pairProj_associator_assoc, pairProj_whiskerLeft]
    erw [associator_naturality_middle_assoc]
    rw [← whiskerLeft_comp_assoc W.X (pairProj (X ⊗ Y) Z),
      ← whiskerLeft_comp_assoc W.X, pairProj_associator, pairProj_associator_assoc]
    erw [associator_naturality_left_assoc, ← whisker_exchange_assoc, pairProj_associator]
    monoidal
  triangle X Y := by
    refine pairObject_hom_ext (X ⊗ 𝟙_ D.CrossingObject) Y
      ((cancel_epi (pairProj X (𝟙_ D.CrossingObject) ▷ Y.X)).1 ?_)
    rw [comp_fst, pairProj_associator_assoc, pairProj_whiskerLeft, pairProj_whiskerRight,
      ← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
    refine (congrArg (fun t => (α_ X.X D.A Y.X).hom ≫ X.X ◁ t ≫ pairProj X Y)
      (pairProj_leftUnitor Y)).trans ((pairProj_isBalanced X Y).symm.trans ?_)
    exact (congrArg (fun t => t ▷ Y.X ≫ pairProj X Y) (pairProj_rightUnitor X)).symm

end Struct

section Category

attribute [local instance] monoidalCategory

/-- The forgetful functor is lax monoidal by the projections and the unit of `A`. -/
@[instance_reducible]
def laxForget : (forget D).LaxMonoidal :=
  Functor.LaxMonoidal.mk η[D.A] (fun X Y => pairProj X Y)
    (fun f Z => (pairProj_whiskerRight f Z).symm)
    (fun Z f => (pairProj_whiskerLeft Z f).symm)
    (fun X Y Z => pairProj_associator X Y Z)
    (fun X => by
      refine ((congrArg (η[D.A] ▷ X.X ≫ ·) (pairProj_leftUnitor X)).trans ?_).symm
      exact X.bimodule.one_actLeft)
    (fun X => by
      refine ((congrArg (X.X ◁ η[D.A] ≫ ·) (pairProj_rightUnitor X)).trans ?_).symm
      exact X.bimodule.actRight_one)

omit [IsIdempotentComplete C] in
/-- The underlying map of a sum. -/
theorem add_fst {X Y : D.CrossingObject} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

omit [IsIdempotentComplete C] in
/-- The underlying map of a multiple. -/
theorem smul_fst {X Y : D.CrossingObject} (a : k) (f : X ⟶ Y) : (a • f).1 = a • f.1 := rfl

omit [IsIdempotentComplete C] in
/-- The underlying map of zero. -/
theorem zero_fst {X Y : D.CrossingObject} : (0 : X ⟶ Y).1 = 0 := rfl

/-- The product of `C_A` is additive. -/
theorem monoidalPreadditive : MonoidalPreadditive D.CrossingObject where
  whiskerLeft_zero {X Y Z} := by
    refine pairObject_hom_ext X Y ?_
    rw [pairProj_whiskerLeft, zero_fst, zero_fst]
    simp
  zero_whiskerRight {X Y Z} := by
    refine pairObject_hom_ext Y X ?_
    rw [pairProj_whiskerRight, zero_fst, zero_fst]
    simp
  whiskerLeft_add {X Y Z} f g := by
    refine pairObject_hom_ext X Y ?_
    rw [add_fst, Preadditive.comp_add, pairProj_whiskerLeft, pairProj_whiskerLeft,
      pairProj_whiskerLeft, add_fst, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  add_whiskerRight {X Y Z} f g := by
    refine pairObject_hom_ext Y X ?_
    rw [add_fst, Preadditive.comp_add, pairProj_whiskerRight, pairProj_whiskerRight,
      pairProj_whiskerRight, add_fst, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]

/-- The product of `C_A` is bilinear. -/
theorem monoidalLinear :
    haveI := monoidalPreadditive (D := D)
    MonoidalLinear k D.CrossingObject :=
  haveI := monoidalPreadditive (D := D)
  { whiskerLeft_smul := fun X {Y Z} a f => by
      refine pairObject_hom_ext X Y ?_
      rw [smul_fst, Linear.comp_smul, pairProj_whiskerLeft, pairProj_whiskerLeft, smul_fst,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    smul_whiskerRight := fun a {Y Z} f X => by
      refine pairObject_hom_ext Y X ?_
      rw [smul_fst, Linear.comp_smul, pairProj_whiskerRight, pairProj_whiskerRight, smul_fst,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp] }

end Category

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
