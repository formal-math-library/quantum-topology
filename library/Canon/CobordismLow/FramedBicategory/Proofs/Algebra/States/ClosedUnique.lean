import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ClosedReading
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ColourStages

/-!
# Closed sentences without coevaluations have only the shuffles of plain circles

A pasting of coloured cusps from a closed sentence without coevaluations and with distinct colours,
followed by plain circles, to itself acts on the plain circles alone, by a shuffle, when the cusps
satisfy the swallowtail.

## Main results

* `CobordismLow.FreeFramed.exists_shuffle_eval₂_of_isCoevFree`.
-/

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
open Canon.Bord2.Oriented (Point plusWord minusWord)

universe w v u

variable {ι : Type} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (I : (colouredCusps ι).Interpretation M)
  {φ' : SymmetricMonoidalBicategoryData.zigzagFst (colouredEv I)
    (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ≅
      𝟙 (I.obj Point.plus)}
  {φ : SymmetricMonoidalBicategoryData.zigzagSnd (colouredEv I)
    (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ≅
      𝟙 (I.obj Point.minus)}

/-- A pasting of coloured cusps from a closed sentence without coevaluations and with distinct
colours, followed by plain circles, to itself has as value a shuffle of the plain circles behind
the sentence. -/
theorem exists_shuffle_eval₂_of_isCoevFree [Finite ι]
    (hsw : (zigzagCoevIso (colouredEv I)
          (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus))).hom ≫
        (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ◁
          tensorHom₂ φ.hom (𝟙 (𝟙 (I.obj Point.plus))) =
      (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ◁
        tensorHom₂ (𝟙 (𝟙 (I.obj Point.minus))) φ'.hom)
    (hplus : I.hom₂ ColouredCusp.plusDeath = φ'.hom)
    (hplus' : I.hom₂ ColouredCusp.plusBirth = φ'.inv)
    (hminus : I.hom₂ ColouredCusp.minusDeath = φ.hom)
    (hminus' : I.hom₂ ColouredCusp.minusBirth = φ.inv)
    {g : Sentence (ColouredElbow ι) .unit .unit} (hg : IsCoevFree g)
    (hnodup : (sentenceColours g).Nodup) {k : ℕ}
    (θ : (colouredCusps ι).Paragraph (.comp g (powSentence plainCircle k))
      (.comp g (powSentence plainCircle k))) :
    ∃ σ : endoPow (I.evalHom (plainCircle (ι := ι))) k ≅
        endoPow (I.evalHom (plainCircle (ι := ι))) k,
      IsShuffle _ σ ∧ HEq (I.eval₂ θ) (I.evalHom g ◁ σ.hom) := by
  obtain ⟨S⟩ := exists_colourStage (O := Point) (φ' := φ') (φ := φ) (fun h => by cases h) hsw ι
    (fun i => I.hom (ColouredElbow.ins i))
  let η : ∀ o L, S.hom (S.ins o L) ≅ coevHead (colouredInsert I o) (nest I.obj L) := fun o L =>
    match o with
    | none => S.η none L
    | some i => S.η (some i) L
  have h := S.headMoves
  have hmoves : CobordismLow.HasHeadMoves (d := colouredInsert I) S.ε η none φ' φ S.P :=
    ⟨h.congruence, h.slide, h.involution, h.braid, h.natEv,
      fun o => match o with
        | none => h.natIns none
        | some i => h.natIns (some i),
      h.slideEv,
      fun o => match o with
        | none => h.slideIns none
        | some i => h.slideIns (some i),
      h.zigzagFst, h.zigzagSnd⟩
  refine (hasColouredMoves_pullback hmoves).exists_shuffle_eval₂ hplus hplus' hminus hminus' g k θ
    fun m hm => ?_
  let Φ := colourMap (e := colouredEv I) S.ε η
  let p := (colouredReading I).layers g []
  let r := headCircles (G := ColouredLayer ι) ColourLayer.ev (ColourLayer.ins none) k
  let r' := headCircles (G := S.Layer) S.rem (S.ins none) k
  have hr : Φ.path r = r' := Φ.path_headCircles k
  have hpr : Φ.path (p.append r) = (Φ.path p).append r' :=
    (Φ.path_append p r).trans (congrArg _ hr)
  have hcol : pathColours S.col (Φ.path p) = (sentenceColours g).map some := by
    rw [pathColours_path, ← pathColours_layers I g hg []]
    congr 1
    funext L₀ L₁ f
    cases f <;> first | exact S.col_rem _ | exact S.col_ins _ _
  have hm' : S.P (eqToIso (congrArg (Layers.eval I.obj S.hom) hpr.symm) ≪≫
      (Φ.pathIso (p.append r) ≪≫ m ≪≫ (Φ.pathIso (p.append r)).symm) ≪≫
      eqToIso (congrArg (Layers.eval I.obj S.hom) hpr)) :=
    h.congruence.trans (h.congruence.eqToIso hpr.symm)
      (h.congruence.trans hm (h.congruence.eqToIso hpr))
  obtain ⟨σ, hσ, hmσ⟩ := S.shuffles [] (Φ.path p)
    (by simp [hcol]) (hcol ▸ hnodup.map (Option.some_injective ι)) k _ hm'
  refine ⟨σ, hσ, ?_⟩
  have hcell : Φ.pathIso r ≪≫ headCirclesIso (hom := colouredEval I) (fun _ => Iso.refl _)
      (fun _ => Iso.refl _) k =
      eqToIso (congrArg (Layers.eval I.obj S.hom) hr) ≪≫ headCirclesIso S.ε (S.η none) k := by
    refine (Φ.pathIso_headCircles _ _ k).trans (congrArg _ ?_)
    congr 1 <;> funext L <;> exact Iso.trans_refl _
  have key : ∀ {q : Layers S.Layer [] []} (h₀ : Φ.path r = q)
      (D : r.eval I.obj (colouredEval I) ≅ endoPow (colouredInsert I none ≫ colouredEv I) k)
      (D' : q.eval I.obj S.hom ≅ endoPow (colouredInsert I none ≫ colouredEv I) k)
      (h₁ : Φ.path (p.append r) = (Φ.path p).append q),
      Φ.pathIso r ≪≫ D = eqToIso (congrArg (Layers.eval I.obj S.hom) h₀) ≪≫ D' →
      eqToIso (congrArg (Layers.eval I.obj S.hom) h₁.symm) ≪≫
          (Φ.pathIso (p.append r) ≪≫ m ≪≫ (Φ.pathIso (p.append r)).symm) ≪≫
          eqToIso (congrArg (Layers.eval I.obj S.hom) h₁) =
        behindIso (Φ.path p) (D' ≪≫ σ ≪≫ D'.symm) →
      m = behindIso p (D ≪≫ σ ≪≫ D.symm) := by
    intro q h₀ D D' h₁ hD hm₁
    subst h₀
    obtain rfl : D' = Φ.pathIso r ≪≫ D := by rw [hD]; simp
    have hT := behind_conj ((Φ.path p).evalAppend I.obj S.hom (Φ.path r))
      (p.evalAppend I.obj (colouredEval I) r) (Φ.pathIso p) (Φ.pathIso r) (D ≪≫ σ ≪≫ D.symm)
    have hA : ∀ x, eqToIso (congrArg (Layers.eval I.obj S.hom) h₁.symm) ≪≫
        (Φ.pathIso (p.append r) ≪≫ x ≪≫ (Φ.pathIso (p.append r)).symm) ≪≫
          eqToIso (congrArg (Layers.eval I.obj S.hom) h₁) =
        ((Φ.path p).evalAppend I.obj S.hom (Φ.path r) ≪≫
            (whiskerRightIso (Φ.pathIso p) _ ≪≫ whiskerLeftIso _ (Φ.pathIso r)) ≪≫
            (p.evalAppend I.obj (colouredEval I) r).symm) ≪≫ x ≪≫
          ((Φ.path p).evalAppend I.obj S.hom (Φ.path r) ≪≫
            (whiskerRightIso (Φ.pathIso p) _ ≪≫ whiskerLeftIso _ (Φ.pathIso r)) ≪≫
            (p.evalAppend I.obj (colouredEval I) r).symm).symm := fun x => by
      rw [Φ.pathIso_append]
      ext
      simp
    rw [hA] at hm₁
    refine Iso.ext ?_
    have e₀ : behindIso (Φ.path p) ((Φ.pathIso r ≪≫ D) ≪≫ σ ≪≫ (Φ.pathIso r ≪≫ D).symm) =
        behindIso (Φ.path p) (Φ.pathIso r ≪≫ (D ≪≫ σ ≪≫ D.symm) ≪≫ (Φ.pathIso r).symm) := by
      ext
      simp [behindIso]
      repeat erw [Iso.trans_hom]
      simp
    have e₁ := congrArg Iso.hom ((hm₁.trans e₀).trans hT.symm)
    simpa only [Iso.trans_hom, Iso.symm_hom, cancel_epi, cancel_mono] using e₁
  exact key hr _ _ hpr hcell hmσ

end CobordismLow.FreeFramed
