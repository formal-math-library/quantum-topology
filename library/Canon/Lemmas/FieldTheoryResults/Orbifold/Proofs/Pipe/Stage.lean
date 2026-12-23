/-
Maps into the strands around one line of a pipe.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.OpenStrand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PipeSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PartCommute
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.StageUnique
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Enclose

/-!
# One line of a pipe

The maps of an object `X` of `C_A` into a line, an object and a dual line that are linear,
commute with the crossings onto one sheet and absorb the gluing of the lines correspond to the
maps into the object: such a map crosses a cup onto the sheet, and the map into the object is the
loop of the line with the weights of a bubble.

## Main definitions

* `FieldTheoryResults.Orbifold.stageLift`, `FieldTheoryResults.Orbifold.stageExtract`: the two directions.

## Main results

* `FieldTheoryResults.Orbifold.stageExtract_lift`, `FieldTheoryResults.Orbifold.stageLift_extract`: they are inverse.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X : D.CrossingObject} {M : C}

variable (X) in
/-- The weightless crossings of an object of `C_A`. -/
theorem isWeightlessCrossing_sigma :
    D.IsWeightlessCrossing X.bimodule X.sigma X.sigmaBar where
  crossing := X.isCrossing_sigma
  crossingBar := X.isCrossingBar_sigmaBar
  comp_bar := X.sigma_sigmaBar
  bar_comp := X.sigmaBar_sigma
  slide_fst := X.dblCross_slide_fst
  slide_snd := by
    rw [← cancel_mono (α_ D.T D.T X.X).hom]
    simpa [dblCross] using X.sigma_slide_snd
  slide_third := by
    rw [← cancel_mono (α_ D.T D.T X.X).hom]
    simpa [dblCross] using X.sigma_slide_third

/-- Maps after a crossing of an object of `C_A` are told apart. -/
theorem eq_of_sigma (i : Fin 2) {N : C} {F G : X.X ⟶ N}
    (h : X.sigma i ≫ D.T ◁ F = X.sigma i ≫ D.T ◁ G) : F = G := by
  refine eq_of_contraction_above (D := D) (i := i) X.bimodule.one_actLeft
    X.bimodule.mul_actLeft ?_
  have e := congrArg (fun z => X.sigmaBar i ≫ z) h
  simpa only [reassoc_of% X.sigmaBar_sigma i] using e

/-- Maps beside a factor after a crossing of an object of `C_A` are told apart. -/
theorem eq_of_sigma_whisker (i : Fin 2) {R N : C} {F G : X.X ⊗ R ⟶ N}
    (h : X.sigma i ▷ R ≫ (α_ D.T X.X R).hom ≫ D.T ◁ F =
      X.sigma i ▷ R ≫ (α_ D.T X.X R).hom ≫ D.T ◁ G) : F = G := by
  refine eq_of_contraction_above (D := D) (i := i)
    (l := actFirstLeft X.bimodule.actLeft R)
    (passBimodule true X.bimodule R).one_actLeft
    (passBimodule true X.bimodule R).mul_actLeft ?_
  have e := congrArg (fun z => (α_ D.T X.X R).inv ≫ X.sigmaBar i ▷ R ≫ z) h
  simp only [← comp_whiskerRight_assoc, X.sigmaBar_sigma] at e
  simpa only [contraction_actFirstLeft, Category.assoc] using e

variable (D M) in
/-- A line and its dual around an object. -/
abbrev stageStrands : C := (D.T ⊗ M) ⊗ (D.Tᘁ : C)

/-- A map lifted into the strands around it: a cup crossed onto the sheet. -/
def stageLift (i : Fin 2) (p : X.X ⟶ M) : X.X ⟶ stageStrands D M :=
  tensorRightHomEquiv X.X D.T (D.Tᘁ : C) (D.T ⊗ M) (X.sigma i ≫ D.T ◁ p)

/-- The map into the inner object of a map into the strands around it. -/
def stageExtract (i : Fin 2) (h : X.X ⟶ stageStrands D M) : X.X ⟶ M :=
  ((D.phi ^ (2 : ℤ) : kˣ) : k) • (actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) ≫
    loopLeft θ ((D.weightAt i.rev ≫ D.weightLeft) ▷ X.X ≫ X.sigmaBar i ≫
      (tensorRightHomEquiv X.X D.T (D.Tᘁ : C) (D.T ⊗ M)).symm h))

/-- A lifted map respects the left actions. -/
theorem stageLift_left (i : Fin 2) (p : X.X ⟶ M) :
    D.A ◁ stageLift i p ≫
        actFirstLeft (actFirstLeft D.bimodule.actLeft M) (D.Tᘁ : C) =
      X.bimodule.actLeft ≫ stageLift i p := by
  refine (open_left_iff (Equiv.symm_apply_apply _ _)).2 ?_
  rw [reassoc_of% (X.isCrossing_sigma i).left, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    actFirstLeft_natural_snd]

/-- A lifted map respects the right actions. -/
theorem stageLift_right (i : Fin 2) (p : X.X ⟶ M) :
    stageLift i p ▷ D.A ≫ actSecondRight (dualActLeft D.bimodule.actLeft) (D.T ⊗ M) =
      X.bimodule.actRight ≫ stageLift i p := by
  refine (open_right_iff (Equiv.symm_apply_apply _ _)).2 ?_
  rw [← X.below_sigma_assoc]
  exact (contraction_isBalanced X.bimodule.actRight_mul D.bimodule.mul_actLeft).comp _

/-- The map of a lifted map is the map. -/
theorem stageExtract_lift (i : Fin 2) (p : X.X ⟶ M) :
    stageExtract i (stageLift i p) = p := by
  have hg : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  rw [stageExtract, stageLift, Equiv.symm_apply_apply, reassoc_of% X.sigmaBar_sigma i,
    ← Category.assoc ((D.weightAt i.rev ≫ D.weightLeft) ▷ X.X), loopLeft_comp_whiskerLeft,
    loopLeft_sheet, Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul,
    reassoc_of% actLeftBy_comp X.bimodule.mul_actLeft (D.psi.inv ≫ D.psi.inv) hg.mul_right]
  simp [actLeftBy_id X.bimodule.one_actLeft]

/-- The map into the inner object is natural. -/
theorem stageExtract_natural {Y : D.CrossingObject} (i : Fin 2) (u : X ⟶ Y)
    (h : Y.X ⟶ stageStrands D M) :
    stageExtract i (u.1 ≫ h) = u.1 ≫ stageExtract i h := by
  rw [stageExtract, stageExtract, Linear.comp_smul, tensorRightHomEquiv_symm_naturality,
    ← reassoc_of% actLeftBy_naturality u.2.1 (D.psi.inv ≫ D.psi.inv)]
  congr 2
  rw [← whiskerLeft_comp_loopLeft, whisker_exchange_assoc,
    reassoc_of% CrossingObject.sigmaBar_naturality u i]

/-- A map into the inner object is linear in the map. -/
theorem stageExtract_add (i : Fin 2) (h h' : X.X ⟶ stageStrands D M) :
    stageExtract i (h + h') = stageExtract i h + stageExtract i h' := by
  simp [stageExtract, open_apply, loopLeft]

/-- A map into the inner object commutes with scalars. -/
theorem stageExtract_smul (i : Fin 2) (c : k) (h : X.X ⟶ stageStrands D M) :
    stageExtract i (c • h) = c • stageExtract i h := by
  simp [stageExtract, open_apply, loopLeft, smul_comm c]

/-- A lifted map commutes with the crossings onto its sheet. -/
theorem stageLift_cross (i : Fin 2) (p : X.X ⟶ M) :
    stageLift i p ▷ D.T ≫
        crossPair (crossPair (vertexAt D i.rev) (crossLeftwards (decide (i = 0)) D.T M).hom)
          (transpose D.T (D.Tᘁ : C) (vertexAt D i)) =
      X.sigma i ≫ D.T ◁ stageLift i p := by
  refine (open_cross_iff (Equiv.symm_apply_apply _ _)).2 ?_
  have hw := isWeightlessCrossing_sigma X
  rw [← cancel_epi (α_ X.X D.T D.T).inv, ← cancel_mono (α_ D.T D.T M).inv, Iso.inv_hom_id_assoc]
  calc
    _ = X.X ◁ vertexAt D i ≫ (α_ X.X D.T D.T).inv ≫ X.sigma i ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫
        D.T ◁ (p ▷ D.T ≫ (crossLeftwards (decide (i = 0)) D.T M).hom) ≫ (α_ D.T D.T M).inv ≫
          vertexAt D i.rev ▷ M := by simp [crossPair]
    _ = X.X ◁ vertexAt D i ≫
        (dblCross (X.sigma i) (crossLeftwards (decide (i = 0)) D.T X.X).hom ≫
          vertexAt D i.rev ▷ X.X) ≫ (D.T ⊗ D.T) ◁ p := by
      rw [crossLeftwards_natural_snd, Category.assoc, ← whisker_exchange]
      simp [dblCross]
    _ = X.X ◁ contraction (D.actAt i) D.bimodule.actLeft ≫ dblCross (X.sigma i) (X.sigma i) ≫
        (D.T ⊗ D.T) ◁ p := by
      rw [slideBar_vertexAt hw, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        vertexAt_comp]
    _ = _ := by
      rw [reassoc_of% contraction_dblCross_self (X.isCrossing_sigma i)]
      simp [dblCross]

/-- **A map with the laws of a stage is lifted from its map into the inner object.** -/
theorem stageLift_extract (i : Fin 2) {h : X.X ⟶ stageStrands D M}
    (hl : D.A ◁ h ≫ actFirstLeft (actFirstLeft D.bimodule.actLeft M) (D.Tᘁ : C) =
      X.bimodule.actLeft ≫ h)
    (hr : h ▷ D.A ≫ actSecondRight (dualActLeft D.bimodule.actLeft) (D.T ⊗ M) =
      X.bimodule.actRight ≫ h)
    (he : h ≫ contraction (actFirstRight (decide (i = 0)) (D.actAt i.rev) M)
      (dualActRight θ (D.actAt i.rev)) = h)
    (hc : h ▷ D.T ≫
        crossPair (crossPair (vertexAt D i.rev) (crossLeftwards (decide (i = 0)) D.T M).hom)
          (transpose D.T (D.Tᘁ : C) (vertexAt D i)) = X.sigma i ≫ D.T ◁ h) :
    stageLift i (stageExtract i h) = h := by
  have hw := isWeightlessCrossing_sigma X
  have hc' := (open_cross_iff rfl).1 hc
  have bl := (open_left_iff rfl).1 hl
  have bb := (open_right_iff rfl).1 hr
  have bs := open_sheet D (D.actAt_mul i.rev)
    (passBimodule (decide (i = 0)) (D.sheetBimodule i.rev) M).actRight_mul rfl he
  let p := stageExtract i h
  generalize hb : (tensorRightHomEquiv X.X D.T (D.Tᘁ : C) (D.T ⊗ M)).symm h = b at hc' bl bb bs
  generalize hov : decide (i = 0) = ov at hc' bs
  let g : D.T ⊗ X.X ⟶ D.T ⊗ M := X.sigmaBar i ≫ b
  let second : ∀ F : D.T ⊗ X.X ⟶ D.T ⊗ M, (D.T ⊗ D.T) ⊗ X.X ⟶ (D.T ⊗ D.T) ⊗ M :=
    fun F => (α_ D.T D.T X.X).hom ≫ D.T ◁ F ≫ (α_ D.T D.T M).inv
  have eb : X.sigma i ≫ g = b := by
    simp only [g]
    rw [reassoc_of% X.sigma_sigmaBar i]
    exact contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul bb
  have gl : actFirstLeft D.bimodule.actLeft X.X ≫ g =
      D.A ◁ g ≫ actFirstLeft D.bimodule.actLeft M := by
    simp only [g, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (X.isCrossingBar_sigmaBar i).left, bl]
  have gs : g ▷ D.A ≫ actFirstRight ov (D.actAt i.rev) M =
      actFirstRight ov (D.actAt i.rev) X.X ≫ g := by
    simp only [g, comp_whiskerRight, Category.assoc]
    rw [show b ▷ D.A ≫ actFirstRight ov (D.actAt i.rev) M =
      actSecondRight (D.actAt i.rev) X.X ≫ b from bs.symm, ← hov, ← reassoc_of% (X.isCrossingBar_sigmaBar i).rightOther]
  have hgb : X.above i ≫ g = g := X.above_sigmaBar_assoc i b
  have cab : ∀ F : D.T ⊗ X.X ⟶ D.T ⊗ M, actFirstLeft D.bimodule.actLeft X.X ≫ F =
      D.A ◁ F ≫ actFirstLeft D.bimodule.actLeft M →
      contraction (D.actAt i) D.bimodule.actLeft ▷ X.X ≫ second F =
        second F ≫ contraction (D.actAt i) D.bimodule.actLeft ▷ M := by
    intro F hF
    have e := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
      hF.symm
    simp only [id_tensorHom, contraction_actFirstLeft] at e
    simp only [second, Category.assoc]
    rw [← cancel_epi (α_ D.T D.T X.X).inv, ← cancel_mono (α_ D.T D.T M).hom]
    simpa using e.symm
  have slide := slide_vertexAt hw i
  rw [hov] at slide
  have dbl : dblCross (X.sigma i) (X.sigma i) ≫ vertexAt D i ▷ X.X ≫ besideSecond ov g =
      dblCross (X.sigma i) (X.sigma i) ≫ second g ≫ vertexAt D i ▷ M := by
    have q : vertexAt D i ▷ X.X ≫ besideSecond ov g ≫
        contraction (D.actAt i.rev) D.bimodule.actLeft ▷ M =
        vertexAt D i ▷ X.X ≫ besideSecond ov g := by
      have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
        (l' := D.bimodule.actLeft) gs (by simp)
      rw [tensorHom_id, DefectTQFT.contraction_actFirstRight,
        DefectTQFT.contraction_actFirstRight] at e
      have v := vertexAt_contraction D i.rev
      rw [Fin.rev_rev] at v
      have e' : besideSecond ov g ≫ contraction (D.actAt i.rev) D.bimodule.actLeft ▷ M =
          contraction (D.actAt i.rev) D.bimodule.actLeft ▷ X.X ≫ besideSecond ov g := by
        simp only [besideSecond, Category.assoc]
        rw [← cancel_mono ((α_ D.T D.T M).hom ≫
          D.T ◁ (crossLeftwards ov D.T M).inv ≫ (α_ D.T M D.T).inv)]
        rw [← cancel_epi ((α_ D.T X.X D.T).hom ≫
          D.T ◁ (crossLeftwards ov D.T X.X).hom ≫ (α_ D.T D.T X.X).inv)]
        simpa using e
      rw [e', ← comp_whiskerRight_assoc, v]
    have e := congrArg (fun z => (α_ X.X D.T D.T).inv ≫ z ≫ (α_ D.T D.T M).inv ≫
      vertexAt D i ▷ M) hc'
    rw [← eb] at e
    rw [← q, reassoc_of% slide]
    have v := vertexAt_comp D i.rev
    rw [Fin.rev_rev] at v
    rw [← v, comp_whiskerRight]
    simp only [crossPair, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc] at e
    simpa [dblCross, besideSecond, second] using e
  have carries : vertexAt D i ▷ X.X ≫ besideSecond ov g = second g ≫ vertexAt D i ▷ M := by
    have inv : (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar i ≫ (α_ D.T X.X D.T).inv ≫
        X.sigmaBar i ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ dblCross (X.sigma i) (X.sigma i) =
        (α_ D.T D.T X.X).hom ≫ D.T ◁ X.above i ≫ (α_ D.T D.T X.X).inv ≫
          contraction (D.actAt i) D.bimodule.actLeft ▷ X.X := by
      have e := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
        (X.isCrossing_sigma i).left.symm
      simp only [id_tensorHom, contraction_actFirstLeft] at e
      have d : (α_ D.T X.X D.T).inv ≫ (X.sigmaBar i ≫ X.sigma i) ▷ D.T ≫
          (α_ D.T X.X D.T).hom ≫ D.T ◁ X.sigma i =
          D.T ◁ X.sigma i ≫ (α_ D.T D.T X.X).inv ≫
            contraction (D.actAt i) D.bimodule.actLeft ▷ X.X ≫ (α_ D.T D.T X.X).hom := by
        rw [X.sigmaBar_sigma]
        simpa using e.symm
      rw [← X.sigmaBar_sigma i, ← cancel_mono (α_ D.T D.T X.X).hom]
      simp only [dblCross, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
        Category.comp_id, MonoidalCategory.whiskerLeft_comp]
      rw [← comp_whiskerRight_assoc, d]
    have up : (α_ D.T D.T X.X).hom ≫ D.T ◁ X.above i ≫ (α_ D.T D.T X.X).inv ≫
        vertexAt D i ▷ X.X ≫ besideSecond ov g = vertexAt D i ▷ X.X ≫ besideSecond ov g := by
      rw [reassoc_of% slide_above D i X.bimodule.actLeft, hov, besideSecond_comp, hgb]
    have right : (α_ D.T D.T X.X).hom ≫ D.T ◁ X.above i ≫ (α_ D.T D.T X.X).inv ≫
        second g = second g := by
      simp only [second, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hgb]
    have e := congrArg (fun z => (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar i ≫
      (α_ D.T X.X D.T).inv ≫ X.sigmaBar i ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ z) dbl
    simp only [reassoc_of% inv] at e
    rw [← comp_whiskerRight_assoc, contraction_vertexAt, up, reassoc_of% cab g gl,
      reassoc_of% right, ← comp_whiskerRight, contraction_vertexAt] at e
    exact e
  have carries' : vertexAt D i ▷ X.X ≫ besideSecond ov (X.above i ≫ D.T ◁ p) =
      second (X.above i ≫ D.T ◁ p) ≫ vertexAt D i ▷ M := by
    simp only [second, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← besideSecond_comp, besideSecond_whiskerLeft, ← hov,
      ← reassoc_of% slide_above D i X.bimodule.actLeft, associator_inv_naturality_right_assoc,
      ← whisker_exchange]
  have hbal : ∀ F : D.T ⊗ X.X ⟶ D.T ⊗ M,
      IsBalancedPairing (D.actAt i) X.bimodule.actLeft (X.above i ≫ F) := fun F =>
    (contraction_isBalanced (D.actAt_mul i) X.bimodule.mul_actLeft).comp F
  have eg : g = X.above i ≫ D.T ◁ p := by
    refine eq_of_vertex_carries D i (hgb ▸ hbal g) (hbal _) ?_ ?_ ?_
    · rw [hov]
      simpa [second] using carries
    · rw [hov]
      simpa [second] using carries'
    · rw [← Category.assoc ((D.weightAt i.rev ≫ D.weightLeft) ▷ X.X) (X.above i),
        loopLeft_comp_whiskerLeft,
        loopLeft_sheet, Linear.smul_comp]
      simp only [p, stageExtract, hb, Linear.comp_smul, smul_smul, ← Units.val_mul]
      rw [reassoc_of% actLeftBy_comp X.bimodule.mul_actLeft _
        (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_right, psi_sq_psi_inv_sq,
        actLeftBy_id X.bimodule.one_actLeft]
      simp [g]
  rw [stageLift, ← Equiv.eq_symm_apply]
  rw [hb, ← eb, eg, X.sigma_above_assoc]

end FieldTheoryResults.Orbifold

end
