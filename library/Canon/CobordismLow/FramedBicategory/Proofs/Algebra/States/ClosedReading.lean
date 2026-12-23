import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.BaseShuffle
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ColourSentences
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.HeadCircles
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Reading

/-!
# Pastings of closed coloured sentences act on their plain circles by shuffles

A closed sentence of coloured elbows followed by plain circles is read as its path followed by
circles at the head. When each member from this path to itself shuffles these circles, so does each
paragraph of coloured cusps from the sentence to itself.

## Main results

* `CobordismLow.FreeFramed.layers_powSentence`: the path of plain circles.
* `CobordismLow.FreeFramed.HasColouredMoves.exists_shuffle_eval₂`.
-/

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
open Canon.Bord2.Oriented (Point plusWord minusWord)

universe w v u

variable {ι : Type} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (I : (colouredCusps ι).Interpretation M)

/-- The path of some plain circles. -/
theorem layers_powSentence : ∀ k : ℕ,
    (colouredReading I).layers (powSentence plainCircle k) [] =
      headCircles (G := ColouredLayer ι) ColourLayer.ev (ColourLayer.ins none) k
  | 0 => rfl
  | k + 1 => congrArg (fun p => Layers.append p (Layers.cons (Layer.of (ColourLayer.ins none []))
      (Layers.single (Layer.of (ColourLayer.ev []))))) (layers_powSentence k)

/-- A plain circle and the circle at the head. -/
def plainCircleIso : I.evalHom (plainCircle (ι := ι)) ≅ colouredInsert I none ≫ colouredEv I :=
  (colouredReading I).closedCell plainCircle ≪≫
    headCircleCell (hom := colouredEval I) (rem := ColourLayer.ev) (ins := ColourLayer.ins none)
      (fun _ => Iso.refl _) (fun _ => Iso.refl _)

/-- Plain circles and the power of the circle at the head, through their path. -/
def plainPowIso (k : ℕ) :
    I.evalHom (powSentence (plainCircle (ι := ι)) k) ≅
      endoPow (colouredInsert I none ≫ colouredEv I) k :=
  (colouredReading I).closedCell (powSentence plainCircle k) ≪≫
    eqToIso (congrArg (Layers.eval I.obj (colouredEval I)) (layers_powSentence I k)) ≪≫
      headCirclesIso (fun _ => Iso.refl _) (fun _ => Iso.refl _) k

/-- The comparison of a power is built circle by circle. -/
theorem plainPowIso_succ (k : ℕ) :
    plainPowIso I (k + 1) =
      whiskerRightIso (plainPowIso I k) _ ≪≫ whiskerLeftIso _ (plainCircleIso I) := by
  have key : ∀ {X Y E F : (unit : M) ⟶ unit} {p q r : Layers (ColouredLayer ι) [] []} (h : p = q)
      (A : X ≅ p.eval I.obj (colouredEval I)) (B : Y ≅ r.eval I.obj (colouredEval I))
      (C : q.eval I.obj (colouredEval I) ≅ E) (D : r.eval I.obj (colouredEval I) ≅ F),
      (whiskerRightIso A Y ≪≫ whiskerLeftIso _ B ≪≫
          (p.evalAppend I.obj (colouredEval I) r).symm) ≪≫
        eqToIso (congrArg (Layers.eval I.obj (colouredEval I))
          (congrArg (fun s => Layers.append s r) h)) ≪≫
        (q.evalAppend I.obj (colouredEval I) r ≪≫ whiskerRightIso C _ ≪≫ whiskerLeftIso _ D) =
      whiskerRightIso (A ≪≫ eqToIso (congrArg (Layers.eval I.obj (colouredEval I)) h) ≪≫ C) Y ≪≫
        whiskerLeftIso E (B ≪≫ D) := by
    intro X Y E F p q r h A B C D
    subst h
    ext
    simp [whisker_exchange_assoc]
  simp only [plainPowIso, plainCircleIso, powSentence]
  rw [LayerReading.closedCell_comp]
  exact key (layers_powSentence I k) _ _ _ (headCircleCell (hom := colouredEval I) _ _)

variable {I}

/-- Members of the congruence between equal paths are members between one of them. -/
theorem exists_conj_of_eq {P : ∀ {L L' : List Point} {p q : Layers (ColouredLayer ι) L L'},
      (p.eval I.obj (colouredEval I) ≅ q.eval I.obj (colouredEval I)) → Prop}
    {L L' L'' : List Point} (p : Layers (ColouredLayer ι) L L')
    {q q' : Layers (ColouredLayer ι) L' L''} (h : q = q')
    {m : (p.append q).eval I.obj (colouredEval I) ≅ (p.append q).eval I.obj (colouredEval I)}
    (hm : P m) {E : nest I.obj L' ⟶ nest I.obj L''}
    (C : q'.eval I.obj (colouredEval I) ≅ E) {Q : (E ≅ E) → Prop}
    (hQ : ∀ m' : (p.append q').eval I.obj (colouredEval I) ≅
        (p.append q').eval I.obj (colouredEval I), P m' →
      ∃ σ, Q σ ∧ m' = behindIso p (C ≪≫ σ ≪≫ C.symm)) :
    ∃ σ, Q σ ∧ m = behindIso p ((eqToIso (congrArg (Layers.eval I.obj (colouredEval I)) h) ≪≫ C)
      ≪≫ σ ≪≫ (eqToIso (congrArg (Layers.eval I.obj (colouredEval I)) h) ≪≫ C).symm) := by
  subst h
  obtain ⟨σ, hσ, e⟩ := hQ m hm
  exact ⟨σ, hσ, e.trans (by ext; simp)⟩

variable {φ' : SymmetricMonoidalBicategoryData.zigzagFst (colouredEv I)
    (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ≅
      𝟙 (I.obj Point.plus)}
  {φ : SymmetricMonoidalBicategoryData.zigzagSnd (colouredEv I)
    (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ≅
      𝟙 (I.obj Point.minus)}
  {P : ∀ {L L' : List Point} {p q : Layers (ColouredLayer ι) L L'},
    (p.eval I.obj (colouredEval I) ≅ q.eval I.obj (colouredEval I)) → Prop}

/-- If the members from the path of a closed sentence followed by circles to itself shuffle the
circles, so do the paragraphs of coloured cusps from the sentence followed by plain circles to
itself. -/
theorem HasColouredMoves.exists_shuffle_eval₂ (hP : HasColouredMoves φ' φ P)
    (hplus : I.hom₂ ColouredCusp.plusDeath = φ'.hom)
    (hplus' : I.hom₂ ColouredCusp.plusBirth = φ'.inv)
    (hminus : I.hom₂ ColouredCusp.minusDeath = φ.hom)
    (hminus' : I.hom₂ ColouredCusp.minusBirth = φ.inv)
    (g : Sentence (ColouredElbow ι) .unit .unit) (k : ℕ)
    (θ : (colouredCusps ι).Paragraph (.comp g (powSentence plainCircle k))
      (.comp g (powSentence plainCircle k)))
    (hsh : ∀ m : (((colouredReading I).layers g []).append
          (headCircles (G := ColouredLayer ι) ColourLayer.ev (ColourLayer.ins none) k)).eval I.obj
            (colouredEval I) ≅
        (((colouredReading I).layers g []).append
          (headCircles (G := ColouredLayer ι) ColourLayer.ev (ColourLayer.ins none) k)).eval I.obj
            (colouredEval I), P m →
      ∃ σ : endoPow (colouredInsert I none ≫ colouredEv I) k ≅
          endoPow (colouredInsert I none ≫ colouredEv I) k,
        IsShuffle _ σ ∧ m = behindIso ((colouredReading I).layers g [])
          (circleEnd (fun _ => Iso.refl _) (fun _ => Iso.refl _) k σ)) :
    ∃ σ : endoPow (I.evalHom (plainCircle (ι := ι))) k ≅
        endoPow (I.evalHom (plainCircle (ι := ι))) k,
      IsShuffle _ σ ∧ HEq (I.eval₂ θ) (I.evalHom g ◁ σ.hom) := by
  obtain ⟨η, hη, hm⟩ := hP.exists_isMatched_eval₂ hplus hplus' hminus hminus' θ
  obtain ⟨m, hPm, hmm⟩ := hm []
  obtain ⟨σ, hσ, hmσ⟩ := exists_conj_of_eq ((colouredReading I).layers g [])
    (layers_powSentence I k) (m := m) hPm (headCirclesIso (fun _ => Iso.refl _)
      (fun _ => Iso.refl _) k) (Q := fun σ => IsShuffle _ σ) hsh
  let δ : ∀ n, endoPow (colouredInsert I none ≫ colouredEv I) n ≅
      endoPow (I.evalHom (plainCircle (ι := ι))) n := fun n =>
    (plainPowIso I n).symm ≪≫ eqToIso (eval_powSentence _ plainCircle n)
  have hδ : ∀ n, δ (n + 1) = whiskerRightIso (δ n) (colouredInsert I none ≫ colouredEv I) ≪≫
      whiskerLeftIso (endoPow (I.evalHom (plainCircle (ι := ι))) n) (plainCircleIso I).symm :=
    fun n => by
      ext
      simp only [δ, plainPowIso_succ, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom, eqToIso.hom]
      rw [show eqToHom (eval_powSentence (obj := I.obj) I.hom plainCircle (n + 1)) =
        eqToHom (eval_powSentence (obj := I.obj) I.hom plainCircle n) ▷
          I.evalHom (plainCircle (ι := ι)) from
          (eqToHom_whiskerRight (eval_powSentence I.hom plainCircle n) _).symm]
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (comp_whiskerRight _ _ _).symm).trans (whisker_exchange _ _))
  refine ⟨_, hσ.map δ _ hδ, ?_⟩
  have hval : η.hom = I.evalHom g ◁
      ((plainPowIso I k).hom ≫ σ.hom ≫ (plainPowIso I k).inv) := by
    have h := hmm.closedCell
    rw [LayerReading.closedCell_comp] at h
    rw [← cancel_mono (whiskerRightIso ((colouredReading I).closedCell g) _ ≪≫
      whiskerLeftIso _ ((colouredReading I).closedCell (powSentence plainCircle k)) ≪≫
      (Layers.evalAppend I.obj (colouredEval I) ((colouredReading I).layers g [])
        ((colouredReading I).layers (powSentence plainCircle k) [])).symm).hom]
    refine h.trans ?_
    rw [hmσ]
    simp only [plainPowIso]
    generalize eqToIso (congrArg (Layers.eval I.obj (colouredEval I)) (layers_powSentence I k)) ≪≫
      headCirclesIso (hom := colouredEval I) (fun _ => Iso.refl _) (fun _ => Iso.refl _) k = D
    simp [behindIso, ← whisker_exchange_assoc]
  rw [← hη, hval]
  have key : ∀ {F E : (unit : M) ⟶ unit} (h : F = E) (v : F ⟶ F),
      HEq (I.evalHom g ◁ v) (I.evalHom g ◁ (eqToHom h.symm ≫ v ≫ eqToHom h)) := by
    intro F E h v
    subst h
    simp
  refine (key (eval_powSentence (obj := I.obj) I.hom plainCircle k) _).trans (heq_of_eq ?_)
  simp [δ]

end CobordismLow.FreeFramed
