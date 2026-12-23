/-
The product of two objects of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairBend
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Conjugate
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Split

/-!
# The product in `C_A`

On an idempotent complete category the crossings of a pair descend to the
tensor product over `A`, which is thereby an object of `C_A`.

## Main definitions

* `CrossingObject.pairObject`: the product, with `pairProj`, `pairIncl`.
* `CrossingObject.pairLift`: the morphism out of the product of a balanced map.

## Main results

* `CrossingObject.pairProj_tau`, `pairProj_tauBar`: the crossings of the product.
* `CrossingObject.pairObject_isTensorOver`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject)

/-- The crossing of the product. -/
def splitTau (i : Fin 2) :
    tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D) ⊗ D.T ⟶ D.T ⊗ tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) :=
  (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
      D)) ▷ D.T ≫ pairTau X Y i ≫ D.T ◁ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D))

/-- The crossing back of the product. -/
def splitTauBar (i : Fin 2) :
    D.T ⊗ tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D) ⟶ tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) ⊗ D.T :=
  D.T ◁ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
      D)) ≫ pairTauBar X Y i ≫ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ▷ D.T

/-- The crossing of a pair absorbs the splitting above it. -/
theorem pairTau_absorb (i : Fin 2) : pairTau X Y i ≫ D.T ◁ ((tensorOverProj X.bimodule Y.bimodule
    (SpecialOrbifoldDatum.comul_mul
        D)) ≫ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D))) = pairTau X Y i := by
  rw [tensorOverProj_incl, pairTau_whiskerLeft_contraction]

/-- The crossing of a pair with a weight absorbs the splitting above it. -/
theorem pairTau_weight_absorb (i : Fin 2) (g : D.T ⟶ D.T) :
    (pairTau X Y i ≫ g ▷ (X.X ⊗ Y.X)) ≫ D.T ◁ ((tensorOverProj X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul
            D)) ≫ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D))) =
      pairTau X Y i ≫ g ▷ (X.X ⊗ Y.X) := by
  rw [Category.assoc, ← whisker_exchange, ← Category.assoc, pairTau_absorb]

/-- The projection is natural for the braiding. -/
theorem splitBraiding :
    (β_ D.T (tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D))).inv =
      (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ▷ D.T ≫ (β_ D.T
          (X.X ⊗ Y.X)).inv ≫ D.T ◁ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ∧
    (β_ (tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) D.T).hom =
      (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ▷ D.T ≫ (β_ (X.X ⊗
          Y.X) D.T).hom ≫ D.T ◁ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) := by
  constructor
  · rw [braiding_inv_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp,
      tensorOverIncl_proj]
    simp
  · rw [← braiding_naturality_left, ← comp_whiskerRight_assoc, tensorOverIncl_proj]
    simp

/-- The image of a pair is an object of `C_A`. -/
def pairObject : D.CrossingObject where
  X := tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)
  bimodule := tensorOverBimodule X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)
  tau := X.splitTau Y
  tauBar := X.splitTauBar Y
  contraction_tau i := by
    have h : (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) ▷ D.T ≫ contraction (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft =
        contraction (tensorOverRight X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
            D)) D.bimodule.actLeft ≫ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ▷ D.T := by
      simpa using contraction_natural (g := 𝟙 D.T) (l' := D.bimodule.actLeft)
        (tensorOverIncl_right X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) (by simp)
    change contraction (tensorOverRight X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) D.bimodule.actLeft ≫ _ = _
    rw [splitTau, ← reassoc_of% h, reassoc_of% (contraction_pairTau X Y i)]
  tau_contraction i := by
    have h : D.T ◁ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) ≫ contraction (D.actAt i) (tensorOverLeft X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) =
        contraction (D.actAt i) (actFirstLeft X.bimodule.actLeft Y.X) ≫ D.T ◁ (tensorOverProj
            X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) := by
      simpa using contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
        (tensorOverProj_left X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D))
    change _ ≫ contraction (D.actAt i) (tensorOverLeft X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D)) = _
    simp only [splitTau, Category.assoc]
    rw [h, reassoc_of% (pairTau_contraction X Y i)]
  contraction_tauBar i := by
    have h : D.T ◁ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) ≫ contraction (D.actAt i) (actFirstLeft X.bimodule.actLeft Y.X) =
        contraction (D.actAt i) (tensorOverLeft X.bimodule Y.bimodule
            (SpecialOrbifoldDatum.comul_mul
                D)) ≫ D.T ◁ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) := by
      simpa using contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
        (tensorOverIncl_left X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D))
    change contraction (D.actAt i) (tensorOverLeft X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D)) ≫ _ = _
    rw [splitTauBar, ← reassoc_of% h, reassoc_of% (contraction_pairTauBar X Y i)]
  tauBar_contraction i := by
    have h : (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) ▷ D.T ≫ contraction (tensorOverRight X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) D.bimodule.actLeft =
        contraction (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft ≫ (tensorOverProj
            X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ▷ D.T := by
      simpa using contraction_natural (g := 𝟙 D.T) (l' := D.bimodule.actLeft)
        (tensorOverProj_right X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) (by simp)
    change _ ≫ contraction (tensorOverRight X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) D.bimodule.actLeft = _
    simp only [splitTauBar, Category.assoc]
    rw [h, reassoc_of% (pairTauBar_contraction X Y i)]
  tau_left i := by
    change actFirstLeft (tensorOverLeft X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) D.T ≫ _ = _
    simp only [splitTau, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actFirstLeft_natural_snd, ← reassoc_of% (pairTau_left X Y i),
      actFirstLeft_natural_fst_assoc (tensorOverIncl_left X.bimodule Y.bimodule
          (SpecialOrbifoldDatum.comul_mul D))]
  tau_right i := by
    change _ = _ ≫ actSecondRight (tensorOverRight X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D)) D.T
    simp only [splitTau, comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_snd (tensorOverProj_right X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D)),
      ← reassoc_of% (pairTau_right X Y i), actSecondRight_natural_fst_assoc]
  tau_right_other i := by
    simp only [splitTau, comp_whiskerRight, Category.assoc]
    rw [actFirstRight_natural_snd, ← reassoc_of% (pairTau_right_other X Y i),
      actSecondRight_natural_fst_assoc]
  tauBar_left i := by
    change _ = _ ≫ actFirstLeft (tensorOverLeft X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D)) D.T
    simp only [splitTauBar, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actFirstLeft_natural_fst (tensorOverProj_left X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D)),
      ← reassoc_of% (pairTauBar_left X Y i), actFirstLeft_natural_snd_assoc]
  tauBar_right i := by
    change actSecondRight (tensorOverRight X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) D.T ≫ _ = _
    simp only [splitTauBar, comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_fst, ← reassoc_of% (pairTauBar_right X Y i),
      actSecondRight_natural_snd_assoc (tensorOverIncl_right X.bimodule Y.bimodule
          (SpecialOrbifoldDatum.comul_mul D))]
  tauBar_right_other i := by
    simp only [splitTauBar, comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_fst, ← reassoc_of% (pairTauBar_right_other X Y i),
      actFirstRight_natural_snd_assoc]
  slide_fst := by
    have key : dblCross (X.splitTau Y 0) (β_ D.T (tensorOverObj X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D))).inv ≫
        D.alpha ▷ tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) =
        tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) ◁ D.alpha ≫
          dblCross (X.splitTau Y 0)
            (tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) ◁ D.weightLeft
                ≫ X.splitTau Y 0) := by
      rw [(splitBraiding X Y).1, splitTau, whisker_exchange_assoc, dblCross_conj _ _ _ _ (X.pairTau_absorb Y 0),
        ← Category.assoc ((X.X ⊗ Y.X) ◁ D.weightLeft),
        dblCross_conj _ _ _ _ (X.pairTau_absorb Y 0), Category.assoc, Category.assoc,
        whisker_exchange, reassoc_of% (X.pairTau_slide_fst Y), ← whisker_exchange_assoc]
    rw [← cancel_mono (α_ D.T D.T _).inv]
    simpa [dblCross, tensorHom_def] using key
  slide_snd := by
    have key : dblCross (X.splitTau Y 1 ≫ D.weightAt 1 ▷ tensorOverObj X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D))
          (X.splitTau Y
              0) ≫ D.alpha ▷ tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) =
        tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) ◁ D.alpha ≫
          dblCross (X.splitTau Y 0)
            (tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) ◁ D.weightLeft
                ≫ X.splitTau Y 1) := by
      simp only [splitTau, Category.assoc]
      rw [whisker_exchange, whisker_exchange_assoc, ← Category.assoc (pairTau X Y 1),
        dblCross_conj _ _ _ _ (X.pairTau_weight_absorb Y 1 _),
        ← Category.assoc ((X.X ⊗ Y.X) ◁ D.weightLeft),
        dblCross_conj _ _ _ _ (X.pairTau_absorb Y 0), Category.assoc, Category.assoc,
        whisker_exchange, reassoc_of% (X.pairTau_slide_snd Y), ← whisker_exchange_assoc]
    rw [← cancel_mono (α_ D.T D.T _).inv]
    simpa [dblCross, tensorHom_def] using key
  slide_third := by
    have key : dblCross (X.splitTau Y 1 ≫ D.weightAt 1 ▷ tensorOverObj X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D))
          (X.splitTau Y
              1) ≫ D.alpha ▷ tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) =
        tensorOverObj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) ◁ D.alpha ≫
          dblCross (X.splitTau Y 1) (β_ (tensorOverObj X.bimodule Y.bimodule
              (SpecialOrbifoldDatum.comul_mul D)) D.T).hom := by
      rw [(splitBraiding X Y).2]
      simp only [splitTau, Category.assoc]
      rw [whisker_exchange, ← Category.assoc (pairTau X Y 1),
        dblCross_conj _ _ _ _ (X.pairTau_weight_absorb Y 1 _),
        dblCross_conj _ _ _ _ (X.pairTau_absorb Y 1), Category.assoc, Category.assoc,
        whisker_exchange, reassoc_of% (X.pairTau_slide_third Y), ← whisker_exchange_assoc]
    rw [← cancel_mono (α_ D.T D.T _).inv]
    simpa [dblCross] using key
  tau_tauBar i := by
    have hc : (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) ▷ D.T ≫ contraction (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft =
        contraction (tensorOverRight X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
            D)) D.bimodule.actLeft ≫ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ▷ D.T := by
      simpa using contraction_natural (g := 𝟙 D.T) (l' := D.bimodule.actLeft)
        (tensorOverIncl_right X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) (by simp)
    change _ = contraction (tensorOverRight X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) D.bimodule.actLeft ≫ _
    simp only [splitTau, splitTauBar, Category.assoc]
    rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc D.T (tensorOverProj X.bimodule
        Y.bimodule (SpecialOrbifoldDatum.comul_mul D)), reassoc_of% (X.pairTau_absorb Y i),
      reassoc_of% (X.pairTau_pairTauBar Y i), ← comp_whiskerRight_assoc,
      tensorOverIncl_contraction, reassoc_of% hc, whisker_exchange, ← comp_whiskerRight_assoc,
      tensorOverIncl_proj]
    simp
  tauBar_tau i := by
    have hc : D.T ◁ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) ≫ contraction (D.actAt i) (actFirstLeft X.bimodule.actLeft Y.X) =
        contraction (D.actAt i) (tensorOverLeft X.bimodule Y.bimodule
            (SpecialOrbifoldDatum.comul_mul
                D)) ≫ D.T ◁ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) := by
      simpa using contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
        (tensorOverIncl_left X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D))
    change _ = contraction (D.actAt i) (tensorOverLeft X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D)) ≫ _
    simp only [splitTau, splitTauBar, Category.assoc]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc (tensorOverProj X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D)), tensorOverProj_incl,
      reassoc_of% (pairTauBar_contraction_whiskerRight X Y i),
      reassoc_of% (X.pairTauBar_pairTau Y i), ← whiskerLeft_comp_assoc D.T (tensorOverIncl
          X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)),
      tensorOverIncl_contraction, reassoc_of% hc, ← whisker_exchange, ← whiskerLeft_comp_assoc,
      tensorOverIncl_proj]
    simp
  bend_tau_tauBar i := by
    intro p q
    have hp : (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ≫ (p ≫
        p) = (actRightBy (actSecondRight Y.bimodule.actRight
            X.X) D.psi.hom ≫ actRightBy (actSecondRight Y.bimodule.actRight X.X) D.psi.hom) ≫ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) := by
      have h := fun f => actRightBy_naturality (tensorOverProj_right X.bimodule Y.bimodule
          (SpecialOrbifoldDatum.comul_mul D)) f
      rw [Category.assoc, h, reassoc_of% (h D.psi.hom)]
      rfl
    have hq : (actLeftBy (actFirstLeft X.bimodule.actLeft Y.X) D.psi.inv ≫ actLeftBy (actFirstLeft
        X.bimodule.actLeft Y.X) D.psi.inv) ≫ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) = (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ≫ (q ≫ q) := by
      have h := fun f => actLeftBy_naturality (tensorOverProj_left X.bimodule Y.bimodule
          (SpecialOrbifoldDatum.comul_mul D)) f
      rw [Category.assoc, h, reassoc_of% (h D.psi.inv)]
      rfl
    have hq' : (q ≫ q) = (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) ≫ (actLeftBy (actFirstLeft X.bimodule.actLeft Y.X) D.psi.inv ≫ actLeftBy (actFirstLeft X.bimodule.actLeft Y.X) D.psi.inv) ≫ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) := by
      rw [hq, tensorOverIncl_proj_assoc]
    have hc : (D.Tᘁ : C) ◁ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) ≫ contraction (dualActLeft D.bimodule.actLeft) (actFirstLeft X.bimodule.actLeft Y.X) =
        contraction (dualActLeft D.bimodule.actLeft) (tensorOverLeft X.bimodule Y.bimodule
            (SpecialOrbifoldDatum.comul_mul
                D)) ≫ (D.Tᘁ : C) ◁ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) := by
      simpa using contraction_natural (f := 𝟙 (D.Tᘁ : C))
        (r := dualActLeft D.bimodule.actLeft) (r' := dualActLeft D.bimodule.actLeft) (by simp)
        (tensorOverIncl_left X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D))
    have hB : D.bendCrossing (pairTau X Y i) ≫ (contraction X.bimodule.actRight
        Y.bimodule.actLeft) ▷ (D.Tᘁ : C) =
        D.bendCrossing (pairTau X Y i) := by
      rw [← bendCrossing_whiskerLeft, pairTau_whiskerLeft_contraction]
    have hpP : (actRightBy (actSecondRight Y.bimodule.actRight X.X) D.psi.hom ≫ actRightBy
        (actSecondRight Y.bimodule.actRight
            X.X) D.psi.hom) ≫ (contraction X.bimodule.actRight Y.bimodule.actLeft) =
        (contraction X.bimodule.actRight Y.bimodule.actLeft) ≫ (actRightBy (actSecondRight
            Y.bimodule.actRight X.X) D.psi.hom ≫ actRightBy (actSecondRight Y.bimodule.actRight X.X) D.psi.hom) := by
      have h := fun f =>
        actRightBy_naturality (contraction_actSecondRight_comm X.bimodule Y.bimodule) f
      rw [Category.assoc, h, reassoc_of% (h D.psi.hom)]
    change _ = contraction (dualActLeft D.bimodule.actLeft) (tensorOverLeft X.bimodule Y.bimodule
        (SpecialOrbifoldDatum.comul_mul D)) ≫ _
    rw [splitTau, splitTauBar, bendCrossing_conj, bendCrossingBar_conj, hq']
    simp only [Category.assoc, ← comp_whiskerRight_assoc]
    simp only [Category.assoc] at hp hpP
    rw [reassoc_of% hp, tensorOverProj_incl, hpP, comp_whiskerRight_assoc, reassoc_of% hB, reassoc_of% (X.pairBend_tau_tauBar Y i D.isRibbon),
      ← whiskerLeft_comp_assoc (D.Tᘁ : C) (tensorOverIncl X.bimodule Y.bimodule
          (SpecialOrbifoldDatum.comul_mul D)), tensorOverIncl_contraction, reassoc_of% hc]
    simp
  bend_tauBar_tau i := by
    intro p q
    have hp : (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ≫ (p ≫
        p) = (actLeftBy (actFirstLeft X.bimodule.actLeft Y.X) D.psi.hom ≫ actLeftBy (actFirstLeft
            X.bimodule.actLeft Y.X) D.psi.hom) ≫ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) := by
      have h := fun f => actLeftBy_naturality (tensorOverProj_left X.bimodule Y.bimodule
          (SpecialOrbifoldDatum.comul_mul D)) f
      rw [Category.assoc, h, reassoc_of% (h D.psi.hom)]
      rfl
    have hq' : (q ≫ q) = (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) ≫ (actRightBy (actSecondRight Y.bimodule.actRight X.X) D.psi.inv ≫ actRightBy (actSecondRight Y.bimodule.actRight X.X) D.psi.inv) ≫ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) := by
      have h := fun f => actRightBy_naturality (tensorOverProj_right X.bimodule Y.bimodule
          (SpecialOrbifoldDatum.comul_mul D)) f
      rw [Category.assoc, h, reassoc_of% (h D.psi.inv), tensorOverIncl_proj_assoc]
      rfl
    have hc : (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ▷ (D.Tᘁ :
        C) ≫ contraction (actSecondRight Y.bimodule.actRight X.X) (dualActRight θ (D.actAt i)) =
        contraction (tensorOverRight X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
            D)) (dualActRight θ (D.actAt i)) ≫ (tensorOverIncl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) ▷ (D.Tᘁ : C) := by
      simpa using contraction_natural (g := 𝟙 (D.Tᘁ : C)) (l' := dualActRight θ (D.actAt i))
        (tensorOverIncl_right X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)) (by simp)
    have hB : D.bendCrossingBar (pairTauBar X Y i) ≫ (D.Tᘁ : C) ◁ (contraction X.bimodule.actRight
        Y.bimodule.actLeft) =
        D.bendCrossingBar (pairTauBar X Y i) := by
      rw [← bendCrossingBar_whiskerRight, pairTauBar_contraction_whiskerRight]
    have hpP : (actLeftBy (actFirstLeft X.bimodule.actLeft Y.X) D.psi.hom ≫ actLeftBy (actFirstLeft
        X.bimodule.actLeft Y.X) D.psi.hom) ≫ (contraction X.bimodule.actRight Y.bimodule.actLeft) =
        (contraction X.bimodule.actRight Y.bimodule.actLeft) ≫ (actLeftBy (actFirstLeft
            X.bimodule.actLeft Y.X) D.psi.hom ≫ actLeftBy (actFirstLeft X.bimodule.actLeft Y.X) D.psi.hom) := by
      have h := fun f =>
        actLeftBy_naturality (contraction_actFirstLeft_comm X.bimodule Y.bimodule) f
      rw [Category.assoc, h, reassoc_of% (h D.psi.hom)]
    change _ = contraction (tensorOverRight X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
        D)) (dualActRight θ (D.actAt i)) ≫ _
    rw [splitTau, splitTauBar, bendCrossing_conj, bendCrossingBar_conj, hq']
    simp only [Category.assoc, ← whiskerLeft_comp_assoc]
    simp only [Category.assoc] at hp hpP
    rw [reassoc_of% hp, tensorOverProj_incl, hpP, whiskerLeft_comp_assoc, reassoc_of% hB, reassoc_of% (X.pairBend_tauBar_tau Y i D.isRibbon),
      ← comp_whiskerRight_assoc (tensorOverIncl X.bimodule Y.bimodule
          (SpecialOrbifoldDatum.comul_mul D)), tensorOverIncl_contraction, reassoc_of% hc]
    simp

/-- The projection of a pair onto its product. -/
def pairProj : X.X ⊗ Y.X ⟶ (pairObject X Y).X := (tensorOverProj X.bimodule Y.bimodule
    (SpecialOrbifoldDatum.comul_mul D))

/-- The inclusion of the product in the pair. -/
def pairIncl : (pairObject X Y).X ⟶ X.X ⊗ Y.X := (tensorOverIncl X.bimodule Y.bimodule
    (SpecialOrbifoldDatum.comul_mul D))

/-- The inclusion is a section of the projection. -/
@[reassoc (attr := simp)]
theorem pairIncl_proj : pairIncl X Y ≫ pairProj X Y = 𝟙 _ :=
  tensorOverIncl_proj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)

/-- The projection followed by the inclusion is the contraction. -/
@[reassoc]
theorem pairProj_incl : pairProj X Y ≫ pairIncl X Y = (contraction X.bimodule.actRight
    Y.bimodule.actLeft) :=
  tensorOverProj_incl X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)

instance isSplitEpi_pairProj : IsSplitEpi (pairProj X Y) :=
  IsSplitEpi.mk' ⟨pairIncl X Y, pairIncl_proj X Y⟩

instance epi_pairProj_whiskerRight (Z : C) : Epi (pairProj X Y ▷ Z) :=
  inferInstanceAs (Epi ((tensorRight Z).map (pairProj X Y)))

instance epi_whiskerLeft_pairProj (Z : C) : Epi (Z ◁ pairProj X Y) :=
  inferInstanceAs (Epi ((tensorLeft Z).map (pairProj X Y)))

/-- The projection is balanced. -/
theorem pairProj_isBalanced :
    IsBalancedPairing X.bimodule.actRight Y.bimodule.actLeft (pairProj X Y) :=
  tensorOverProj_isBalanced X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)

/-- A balanced morphism factors through the projection. -/
@[reassoc]
theorem pairProj_incl_comp {Z : C} {h : X.X ⊗ Y.X ⟶ Z}
    (hh : IsBalancedPairing X.bimodule.actRight Y.bimodule.actLeft h) :
    pairProj X Y ≫ pairIncl X Y ≫ h = h :=
  tensorOverProj_incl_comp X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D) hh

/-- The left action of the product. -/
@[reassoc]
theorem pairProj_left : D.A ◁ pairProj X Y ≫ (pairObject X Y).bimodule.actLeft =
    (actFirstLeft X.bimodule.actLeft Y.X) ≫ pairProj X Y :=
  tensorOverProj_left X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)

/-- The right action of the product. -/
@[reassoc]
theorem pairProj_right : pairProj X Y ▷ D.A ≫ (pairObject X Y).bimodule.actRight =
    (actSecondRight Y.bimodule.actRight X.X) ≫ pairProj X Y :=
  tensorOverProj_right X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul D)

/-- The crossings of the product are those of the pair. -/
@[reassoc]
theorem pairProj_tau (i : Fin 2) : pairProj X Y ▷ D.T ≫ (pairObject X Y).tau i =
    pairTau X Y i ≫ D.T ◁ pairProj X Y := by
  change (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
      D)) ▷ D.T ≫ X.splitTau Y i = _
  rw [splitTau, ← comp_whiskerRight_assoc, tensorOverProj_incl,
    reassoc_of% (contraction_whiskerRight_pairTau X Y i)]
  rfl

/-- The crossings back of the product are those of the pair. -/
@[reassoc]
theorem pairProj_tauBar (i : Fin 2) : D.T ◁ pairProj X Y ≫ (pairObject X Y).tauBar i =
    pairTauBar X Y i ≫ pairProj X Y ▷ D.T := by
  change D.T ◁ (tensorOverProj X.bimodule Y.bimodule (SpecialOrbifoldDatum.comul_mul
      D)) ≫ X.splitTauBar Y i = _
  rw [splitTauBar, ← whiskerLeft_comp_assoc, tensorOverProj_incl,
    reassoc_of% (contraction_whiskerLeft_pairTauBar X Y i)]
  rfl

/-- The product is the tensor product over `A`. -/
theorem pairObject_isTensorOver :
    X.bimodule.IsTensorOver Y.bimodule (pairObject X Y).bimodule (pairProj X Y) where
  condition := by rw [Category.assoc]; exact pairProj_isBalanced X Y
  isCoequalizer := ⟨Cofork.IsColimit.mk _ (fun s => pairIncl X Y ≫ s.π)
    (fun s => pairProj_incl_comp X Y (by
      have h := s.condition
      rwa [Category.assoc] at h))
    (fun s m hm => by
      rw [← hm]
      exact (pairIncl_proj_assoc X Y m).symm)⟩
  left_compat := by rw [pairProj_left, actFirstLeft, Category.assoc]
  right_compat := by rw [pairProj_right, actSecondRight, Category.assoc]

/-- The morphism out of the product that a balanced map gives. -/
def pairLift {Z : D.CrossingObject} (h : X.X ⊗ Y.X ⟶ Z.X)
    (hb : IsBalancedPairing X.bimodule.actRight Y.bimodule.actLeft h)
    (hl : D.A ◁ h ≫ Z.bimodule.actLeft = (actFirstLeft X.bimodule.actLeft Y.X) ≫ h)
    (hr : h ▷ D.A ≫ Z.bimodule.actRight = (actSecondRight Y.bimodule.actRight X.X) ≫ h)
    (ht : ∀ i, h ▷ D.T ≫ Z.tau i = pairTau X Y i ≫ D.T ◁ h) :
    pairObject X Y ⟶ Z :=
  ⟨pairIncl X Y ≫ h, by
    rw [← cancel_epi (D.A ◁ pairProj X Y), ← whiskerLeft_comp_assoc,
      pairProj_incl_comp X Y hb, pairProj_left_assoc, pairProj_incl_comp X Y hb, hl], by
    rw [← cancel_epi (pairProj X Y ▷ D.A), ← comp_whiskerRight_assoc,
      pairProj_incl_comp X Y hb, pairProj_right_assoc, pairProj_incl_comp X Y hb, hr],
    fun i => by
      rw [← cancel_epi (pairProj X Y ▷ D.T), ← comp_whiskerRight_assoc,
        pairProj_incl_comp X Y hb, pairProj_tau_assoc, ← MonoidalCategory.whiskerLeft_comp,
        pairProj_incl_comp X Y hb, ht]⟩

/-- The lift restricts to the map. -/
@[reassoc]
theorem pairProj_lift {Z : D.CrossingObject} (h : X.X ⊗ Y.X ⟶ Z.X)
    (hb : IsBalancedPairing X.bimodule.actRight Y.bimodule.actLeft h)
    (hl : D.A ◁ h ≫ Z.bimodule.actLeft = (actFirstLeft X.bimodule.actLeft Y.X) ≫ h)
    (hr : h ▷ D.A ≫ Z.bimodule.actRight = (actSecondRight Y.bimodule.actRight X.X) ≫ h)
    (ht : ∀ i, h ▷ D.T ≫ Z.tau i = pairTau X Y i ≫ D.T ◁ h) :
    pairProj X Y ≫ (pairLift X Y h hb hl hr ht).1 = h :=
  pairProj_incl_comp X Y hb

/-- Morphisms out of a product agree when they agree on the pair. -/
theorem pairObject_hom_ext {Z : D.CrossingObject} {f g : pairObject X Y ⟶ Z}
    (h : pairProj X Y ≫ f.1 = pairProj X Y ≫ g.1) : f = g :=
  Subtype.ext ((cancel_epi _).1 h)

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
