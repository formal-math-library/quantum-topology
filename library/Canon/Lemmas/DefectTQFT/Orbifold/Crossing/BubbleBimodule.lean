/-
The bubble braiding is a natural map of bimodules between the products over the algebra.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Enclose
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleBraiding
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairMaps

/-!
# The bubble braiding as a map of bimodules

Averaging turns what the double crossing absorbs and commutes with into properties of the
bubble braiding.

* `DefectTQFT.SpecialOrbifoldDatum.average_contraction`: the average of a contraction is `𝟙`.
* `SpecialOrbifoldDatum.actRight_of_average`: a map that is the average of itself between two
  contractions is linear on the right.
* `CrossingObject.contraction_bubbleBraiding`, `bubbleBraiding_left`, `bubbleBraiding_right`,
  `bubbleBraiding_natural`: the bubble braiding is a natural map of bimodules between the
  products over `A`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Crossing a pair back is natural in both objects. -/
theorem crossPairBar_natural {X X' Y Y' S S' S'' : C} {a : S ⊗ X ⟶ X ⊗ S'}
    {a' : S ⊗ X' ⟶ X' ⊗ S'} {b : S' ⊗ Y ⟶ Y ⊗ S''} {b' : S' ⊗ Y' ⟶ Y' ⊗ S''} {f : X ⟶ X'}
    {g : Y ⟶ Y'} (ha : S ◁ f ≫ a' = a ≫ f ▷ S') (hb : S' ◁ g ≫ b' = b ≫ g ▷ S'') :
    S ◁ (f ⊗ₘ g) ≫ crossPairBar a' b' = crossPairBar a b ≫ (f ⊗ₘ g) ▷ S'' := by
  simp only [crossPairBar, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (S ◁ f) ▷ Y ⊗≫ ((S ⊗ X') ◁ g ≫ a' ▷ Y') ⊗≫ X' ◁ b' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (S ◁ f ≫ a') ▷ Y ⊗≫ X' ◁ (S' ◁ g ≫ b') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ Y ⊗≫ (f ▷ (S' ⊗ Y) ≫ X' ◁ b) ⊗≫ X' ◁ g ▷ S'' ⊗≫ 𝟙 _ := by
      rw [ha, hb]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ) {M M' N N' : C}

/-- A map before an average. -/
theorem average_whiskerRight_comp (g : M' ⟶ M) (F : M ⊗ D.T ⟶ N ⊗ D.T) :
    D.average (g ▷ D.T ≫ F) = g ≫ D.average F := by
  simp only [average, Category.assoc, loop_whiskerRight_comp, Linear.comp_smul]

/-- A map after an average. -/
theorem average_comp_whiskerRight (F : M ⊗ D.T ⟶ N ⊗ D.T) (g : N ⟶ N') :
    D.average (F ≫ g ▷ D.T) = D.average F ≫ g := by
  simp only [average, Category.assoc]
  rw [← whisker_exchange, ← Category.assoc, loop_comp_whiskerRight, Linear.smul_comp]

/-- The average of a contraction onto `T` is the identity. -/
theorem average_contraction {r : M ⊗ D.A ⟶ M} (hr : M ◁ η[D.A] ≫ r = (ρ_ M).hom) :
    D.average (contraction r D.bimodule.actLeft) = 𝟙 M := by
  have h : loop θ ((α_ M D.A D.T).hom ≫ M ◁ (D.bimodule.actLeft ≫ D.bubbleWeight)) =
      M ◁ (((D.phi ^ (-2 : ℤ) : kˣ) : k) • ε[D.A]) ≫ (ρ_ M).hom := by
    rw [← D.bubble_evaluation]
    simp only [loop]
    monoidal
  rw [average, contraction_eq, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, loop_whiskerRight_comp, h,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  have hphi : ((D.phi ^ 2 : kˣ) : k) * ((D.phi ^ (-2 : ℤ) : kˣ) : k) = 1 := by
    rw [← Units.val_mul]
    simp [zpow_neg]
  rw [hphi, one_smul]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫ (r ▷ D.A ≫ M ◁ ε[D.A]) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A] ≫ D.A ◁ ε[D.A]) ⊗≫ r := by
      rw [← whisker_exchange]; monoidal
    _ = (ρ_ M).inv ≫ M ◁ η[D.A] ≫ r := by
      rw [ComonObj.comul_counit]; monoidal
    _ = _ := by rw [hr]; simp

/-- A map that is the average of itself between two contractions is linear on the right. -/
theorem actRight_of_average (P : BimoduleStructure D.A D.A M) (Q : BimoduleStructure D.A D.A N)
    (f : M ⟶ N)
    (hf : D.average (contraction P.actRight D.bimodule.actLeft ≫ f ▷ D.T ≫
      contraction Q.actRight D.bimodule.actLeft) = f) :
    f ▷ D.A ≫ Q.actRight = P.actRight ≫ f := by
  let R : M ⟶ N := (ρ_ M).inv ≫ M ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ M D.A D.A).inv ≫
    P.actRight ▷ D.A ≫ f ▷ D.A ≫ Q.actRight
  have hR : contraction P.actRight D.bimodule.actLeft ≫ f ▷ D.T ≫
      contraction Q.actRight D.bimodule.actLeft =
        R ▷ D.T ≫ contraction Q.actRight D.bimodule.actLeft := by
    have hb := contraction_isBalanced Q.actRight_mul D.bimodule.mul_actLeft
    unfold IsBalancedPairing at hb
    conv_lhs => enter [1]; rw [contraction_eq]
    generalize contraction Q.actRight D.bimodule.actLeft = K at hb ⊢
    calc
      _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ▷ D.T ⊗≫ P.actRight ▷ D.A ▷ D.T ⊗≫
          (M ◁ D.bimodule.actLeft ≫ f ▷ D.T) ⊗≫ K := by monoidal
      _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ▷ D.T ⊗≫ P.actRight ▷ D.A ▷ D.T ⊗≫
          f ▷ D.A ▷ D.T ⊗≫ ((α_ N D.A D.T).hom ≫ N ◁ D.bimodule.actLeft ≫ K) := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [← hb]; monoidal
  have hfR : f = R := by
    conv_lhs => rw [← hf, hR, average_whiskerRight_comp,
      D.average_contraction Q.actRight_one, Category.comp_id]
  calc
    _ = R ▷ D.A ≫ Q.actRight := by rw [← hfR]
    _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ▷ D.A ⊗≫ P.actRight ▷ (D.A ⊗ D.A) ⊗≫
        f ▷ (D.A ⊗ D.A) ⊗≫ (Q.actRight ▷ D.A ≫ Q.actRight) := by
      simp only [R]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ▷ D.A ⊗≫ P.actRight ▷ (D.A ⊗ D.A) ⊗≫
        (f ▷ (D.A ⊗ D.A) ≫ N ◁ μ[D.A]) ⊗≫ Q.actRight := by
      rw [show Q.actRight ▷ D.A ≫ Q.actRight =
        (α_ N D.A D.A).hom ≫ N ◁ μ[D.A] ≫ Q.actRight by
          rw [Q.actRight_mul, Iso.hom_inv_id_assoc]]
      monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ▷ D.A ⊗≫
        (P.actRight ▷ (D.A ⊗ D.A) ≫ M ◁ μ[D.A]) ⊗≫ f ▷ D.A ≫ Q.actRight := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((λ_ D.A).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.A ≫ (α_ D.A D.A D.A).hom ≫
          D.A ◁ μ[D.A]) ⊗≫ P.actRight ▷ D.A ⊗≫ f ▷ D.A ≫ Q.actRight := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((ρ_ D.A).inv ≫ D.A ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ D.A D.A D.A).inv ≫
          μ[D.A] ▷ D.A) ⊗≫ P.actRight ▷ D.A ⊗≫ f ▷ D.A ≫ Q.actRight := by
      rw [copairing_mul_left, copairing_mul_right]
    _ = 𝟙 _ ⊗≫ (M ⊗ D.A) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
        ((α_ M D.A D.A).hom ≫ M ◁ μ[D.A] ≫ P.actRight) ▷ D.A ⊗≫
        f ▷ D.A ≫ Q.actRight := by monoidal
    _ = 𝟙 _ ⊗≫ ((M ⊗ D.A) ◁ (η[D.A] ≫ Δ[D.A]) ≫ P.actRight ▷ (D.A ⊗ D.A)) ⊗≫
        P.actRight ▷ D.A ≫ f ▷ D.A ≫ Q.actRight := by
      rw [P.actRight_mul, Iso.hom_inv_id_assoc]; monoidal
    _ = P.actRight ≫ R := by rw [whisker_exchange]; simp only [R]; monoidal
    _ = _ := by rw [← hfR]

namespace CrossingObject

variable {D} (X Y : D.CrossingObject)

/-- The bubble braiding absorbs the contraction between the objects below. -/
@[reassoc]
theorem contraction_bubbleBraiding :
    contraction X.bimodule.actRight Y.bimodule.actLeft ≫ bubbleBraiding X Y =
      bubbleBraiding X Y := by
  rw [← average_doubleCrossing, ← D.average_whiskerRight_comp, contraction_doubleCrossing]

/-- The bubble braiding absorbs the contraction between the objects above. -/
@[reassoc]
theorem bubbleBraiding_contraction :
    bubbleBraiding X Y ≫ contraction Y.bimodule.actRight X.bimodule.actLeft =
      bubbleBraiding X Y := by
  rw [← average_doubleCrossing, ← D.average_comp_whiskerRight, doubleCrossing_contraction]

/-- The bubble braiding is balanced. -/
theorem bubbleBraiding_isBalanced :
    IsBalancedPairing X.bimodule.actRight Y.bimodule.actLeft (bubbleBraiding X Y) := by
  rw [← contraction_bubbleBraiding]
  exact (contraction_isBalanced X.bimodule.actRight_mul Y.bimodule.mul_actLeft).comp _

/-- The bubble braiding is linear on the right. -/
theorem bubbleBraiding_right :
    bubbleBraiding X Y ▷ D.A ≫ actSecondRight X.bimodule.actRight Y.X =
      actSecondRight Y.bimodule.actRight X.X ≫ bubbleBraiding X Y := by
  refine D.actRight_of_average (pairBimodule X.bimodule Y.bimodule)
    (pairBimodule Y.bimodule X.bimodule) _ ?_
  change D.average (contraction (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft ≫
    bubbleBraiding X Y ▷ D.T ≫
      contraction (actSecondRight X.bimodule.actRight Y.X) D.bimodule.actLeft) = _
  rw [← average_doubleCrossing, reassoc_of% contraction_average_doubleCrossing X Y,
    contraction_actSecondRight, doubleCrossing_below]

/-- The bubble braiding is linear on the left. -/
theorem bubbleBraiding_left :
    D.A ◁ bubbleBraiding X Y ≫ actFirstLeft Y.bimodule.actLeft X.X =
      actFirstLeft X.bimodule.actLeft Y.X ≫ bubbleBraiding X Y := by
  have hp : actFirstLeft (actFirstLeft X.bimodule.actLeft Y.X) D.T ≫ mixedPair X Y =
      D.A ◁ mixedPair X Y ≫ actFirstLeft D.bimodule.actLeft (X.X ⊗ Y.X) :=
    crossPair_left (X.isCrossing_sigma 1).left
  have hq : actFirstLeft D.bimodule.actLeft (Y.X ⊗ X.X) ≫ mixedPairBar X Y =
      D.A ◁ mixedPairBar X Y ≫ actFirstLeft (actFirstLeft Y.bimodule.actLeft X.X) D.T :=
    crossPairBar_left (Y.isCrossingBar_sigmaBar 0).left
  have h : actFirstLeft (actFirstLeft X.bimodule.actLeft Y.X) D.T ≫ doubleCrossing X Y =
      D.A ◁ doubleCrossing X Y ≫ actFirstLeft (actFirstLeft Y.bimodule.actLeft X.X) D.T := by
    simp only [doubleCrossing, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hp, ← actFirstLeft_natural_snd_assoc, hq]
  rw [← average_doubleCrossing, average, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]
  congr 1
  rw [← loop_whiskerLeft, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp]
  congr 1
  have hw := actFirstLeft_natural_snd (actFirstLeft Y.bimodule.actLeft X.X) D.bubbleWeight
  generalize hl : actFirstLeft X.bimodule.actLeft Y.X = l at h hw ⊢
  generalize hl' : actFirstLeft Y.bimodule.actLeft X.X = l' at h hw ⊢
  simp only [actFirstLeft, Category.assoc] at h hw
  rw [← cancel_epi (α_ D.A (X.X ⊗ Y.X) D.T).inv, reassoc_of% h, ← hw]
  simp

variable {X Y}

/-- The bubble braiding is natural in morphisms of `C_A`. -/
theorem bubbleBraiding_natural {X' Y' : D.CrossingObject} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.1 ⊗ₘ g.1) ≫ bubbleBraiding X' Y' = bubbleBraiding X Y ≫ (g.1 ⊗ₘ f.1) := by
  have hp : (f.1 ⊗ₘ g.1) ▷ D.T ≫ mixedPair X' Y' = mixedPair X Y ≫ D.T ◁ (f.1 ⊗ₘ g.1) :=
    crossPair_natural (sigma_naturality f 1) (sigma_naturality g 0)
  have hq : D.T ◁ (g.1 ⊗ₘ f.1) ≫ mixedPairBar X' Y' =
      mixedPairBar X Y ≫ (g.1 ⊗ₘ f.1) ▷ D.T :=
    crossPairBar_natural (sigmaBar_naturality g 0).symm (sigmaBar_naturality f 1).symm
  rw [← average_doubleCrossing, ← average_doubleCrossing, ← D.average_whiskerRight_comp,
    ← D.average_comp_whiskerRight]
  congr 1
  simp only [doubleCrossing, Category.assoc]
  rw [← hq, ← MonoidalCategory.whiskerLeft_comp_assoc, ← braiding_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hp]

end CrossingObject

end SpecialOrbifoldDatum

end DefectTQFT
