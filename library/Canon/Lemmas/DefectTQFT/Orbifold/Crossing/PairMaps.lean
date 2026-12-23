/-
Maps between pairs of objects of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairObject

/-!
# Maps between pairs

Maps that commute with crossings do so with the crossing of a pair, and pairs of pairs cross a
strand alike for either bracketing.

## Main results

* `DefectTQFT.crossPair_natural`, `DefectTQFT.crossPair_assoc`.
* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.Hom.weightedTau`: morphisms of `C_A` commute
  with the weighted crossings.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Strands

variable {X X' Y Y' Z S S' S'' S₃ : C}

/-- Maps of the two objects that commute with the crossings commute with that of the pair. -/
theorem crossPair_natural {a : X ⊗ S' ⟶ S'' ⊗ X} {a' : X' ⊗ S' ⟶ S'' ⊗ X'}
    {b : Y ⊗ S ⟶ S' ⊗ Y} {b' : Y' ⊗ S ⟶ S' ⊗ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : f ▷ S' ≫ a' = a ≫ S'' ◁ f) (hg : g ▷ S ≫ b' = b ≫ S' ◁ g) :
    (f ⊗ₘ g) ▷ S ≫ crossPair a' b' = crossPair a b ≫ S'' ◁ (f ⊗ₘ g) := by
  simp only [crossPair, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ (Y ⊗ S) ⊗≫ X' ◁ (g ▷ S ≫ b') ⊗≫ a' ▷ Y' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (Y ⊗ S) ≫ X' ◁ b) ⊗≫ ((X' ⊗ S') ◁ g ≫ a' ▷ Y') ⊗≫ 𝟙 _ := by
      rw [hg]; monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (Y ⊗ S) ≫ X' ◁ b) ⊗≫ (a' ▷ Y ≫ (S'' ⊗ X') ◁ g) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (f := a') (g := g)]
    _ = 𝟙 _ ⊗≫ X ◁ b ⊗≫ (f ▷ S' ≫ a') ▷ Y ⊗≫ (S'' ⊗ X') ◁ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := f) (g := b)]; monoidal
    _ = _ := by rw [hf]; monoidal

/-- Three objects cross a strand alike for either bracketing. -/
theorem crossPair_assoc (a : X ⊗ S'' ⟶ S₃ ⊗ X) (b : Y ⊗ S' ⟶ S'' ⊗ Y) (c : Z ⊗ S ⟶ S' ⊗ Z) :
    crossPair (crossPair a b) c ≫ S₃ ◁ (α_ X Y Z).hom =
      (α_ X Y Z).hom ▷ S ≫ crossPair a (crossPair b c) := by
  simp only [crossPair]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ Y ◁ c ⊗≫ X ◁ b ▷ Z ⊗≫ a ▷ (Y ⊗ Z) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by monoidal

end Strands

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} {X X' Y Y' : D.CrossingObject}

/-- A morphism of `C_A` commutes with the weight on the right. -/
@[reassoc]
theorem Hom.actRightBy_comm (f : X ⟶ X') (g : D.A ⟶ D.A) :
    actRightBy X.bimodule.actRight g ≫ f.1 = f.1 ≫ actRightBy X'.bimodule.actRight g :=
  actRightBy_naturality f.2.2.1 g

/-- A morphism of `C_A` commutes with the weighted crossings. -/
theorem Hom.weightedTau_comm (f : X ⟶ X') (i : Fin 2) :
    f.1 ▷ D.T ≫ X'.weightedTau i = X.weightedTau i ≫ D.T ◁ f.1 := by
  simp only [weightedTau, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← Hom.actRightBy_comm, comp_whiskerRight_assoc,
    reassoc_of% (f.2.2.2 i), ← MonoidalCategory.whiskerLeft_comp D.T f.1,
    ← MonoidalCategory.whiskerLeft_comp D.T (actRightBy X.bimodule.actRight D.psi.hom),
    Hom.actRightBy_comm]

/-- Morphisms of `C_A` commute with the crossings of pairs. -/
theorem Hom.pairTau_comm (f : X ⟶ X') (g : Y ⟶ Y') (i : Fin 2) :
    (f.1 ⊗ₘ g.1) ▷ D.T ≫ pairTau X' Y' i = pairTau X Y i ≫ D.T ◁ (f.1 ⊗ₘ g.1) := by
  rw [pairTau_eq, pairTau_eq]
  exact crossPair_natural (Hom.weightedTau_comm f i) (g.2.2.2 i)

variable [IsIdempotentComplete C]

/-- The weighted crossing of a product is the crossing of the two weighted ones. -/
theorem pairProj_weightedTau (X Y : D.CrossingObject) (i : Fin 2) :
    pairProj X Y ▷ D.T ≫ (pairObject X Y).weightedTau i =
      crossPair (X.weightedTau i) (Y.weightedTau i) ≫ D.T ◁ pairProj X Y := by
  have h : (X.X ◁ actRightBy Y.bimodule.actRight D.psi.hom) ≫ pairProj X Y =
      pairProj X Y ≫ actRightBy (pairObject X Y).bimodule.actRight D.psi.hom := by
    rw [← actRightBy_naturality (pairProj_right X Y), actRightBy_actSecondRight]
  simp only [weightedTau]
  rw [← comp_whiskerRight_assoc, ← h, comp_whiskerRight_assoc, pairProj_tau_assoc,
    ← MonoidalCategory.whiskerLeft_comp D.T (pairProj X Y), ← h,
    MonoidalCategory.whiskerLeft_comp, pairTau_eq,
    reassoc_of% whiskerRight_snd_crossPair, ← Category.assoc (crossPair _ _),
    crossPair_whiskerLeft_snd]
  simp only [weightedTau, Category.assoc]

/-- The splitting between the first two of three objects is absorbed by maps balanced there. -/
@[reassoc]
theorem pairProj_incl_whiskerRight_comp (X Y : D.CrossingObject) {Z W : C}
    {h : (X.X ⊗ Y.X) ⊗ Z ⟶ W}
    (hh : IsBalancedPairing X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft Z)
      ((α_ X.X Y.X Z).inv ≫ h)) :
    pairProj X Y ▷ Z ≫ pairIncl X Y ▷ Z ≫ h = h := by
  have e := contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul hh
  rw [← comp_whiskerRight_assoc, pairProj_incl]
  rw [contraction_actFirstLeft] at e
  simpa using e

/-- The splitting between the last two of three objects is absorbed by maps balanced there. -/
@[reassoc]
theorem whiskerLeft_pairProj_incl_comp (Y Z : D.CrossingObject) {X W : C}
    {h : X ⊗ (Y.X ⊗ Z.X) ⟶ W}
    (hh : IsBalancedPairing (actSecondRight Y.bimodule.actRight X) Z.bimodule.actLeft
      ((α_ X Y.X Z.X).hom ≫ h)) :
    X ◁ pairProj Y Z ≫ X ◁ pairIncl Y Z ≫ h = h := by
  have e := contraction_comp D.comul_mul
    (r := actSecondRight Y.bimodule.actRight X)
    (by
      rw [actSecondRight, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
        Y.bimodule.actRight_one]
      monoidal)
    (by
      simp only [actSecondRight]
      rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
        Y.bimodule.actRight_mul]
      monoidal) hh
  rw [← whiskerLeft_comp_assoc, pairProj_incl]
  rw [contraction_actSecondRight] at e
  simpa using e

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
