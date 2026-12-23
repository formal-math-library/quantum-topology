/-
Rotations of chains of the two twists in charts.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ForestsExhaust
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Rotations

/-!
# Rotations of chains of twists in charts

Each colour has a twist of the positive point which lies over the twist of its kind, so the loop of
a word of colours lies over the loop of the word of kinds. If the pastings of a coloured sentence
without coevaluations, with distinct colours, to itself have identity values, then every rotation
of a chain of colours is, read in the charts of loops of words, a power of the rotation of the
circle.

## Main definitions

* `CobordismLow.FreeFramed.kindTwist`, `kindLoop`: twists of colours and their loops.
* `CobordismLow.FreeFramed.colouredChart`: the chart of the circle of a chain.

## Main results

* `CobordismLow.FreeFramed.exists_chainCircle_rotation`: rotations of chains are rotations.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2.Oriented (Point plusWord minusWord)
open Canon.Bord2 (ElbowCells.foldLeft ElbowCells.foldRight)

universe w v u

/-- A shuffle of no powers is the identity. -/
theorem isShuffle_zero {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
    {f : (unit : B) ⟶ unit} : ∀ {n : ℕ} {θ : endoPow f n ≅ endoPow f n}, IsShuffle f θ → n = 0 →
      θ.hom = 𝟙 _ := by
  intro n θ h hn
  induction h with
  | refl n => rfl
  | braid n => omega
  | @symm n θ _ ih =>
    have e := θ.hom_inv_id
    rw [ih hn, Category.id_comp] at e
    exact e
  | trans _ _ ih ih' => simp [ih hn, ih' hn]
  | succ _ _ => omega

section Values

variable {ι : Type} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (kind : ι → Bool) (D : FullyDualData M)

/-- If pastings from sentences without coevaluations and no plain circle to themselves act by
shuffles of plain circles, circles of chains of distinct colours only have identity values. -/
theorem eval₂_chainCircle
    (hC : ∀ g : Sentence (ColouredElbow ι) .unit .unit, IsCoevFree g →
      (sentenceColours g).Nodup → ∀ θ : (colouredCusps ι).Paragraph
        (.comp g (powSentence plainCircle 0)) (.comp g (powSentence plainCircle 0)),
        ∃ σ : endoPow ((colourModel kind D).evalHom (plainCircle (ι := ι))) 0 ≅
            endoPow ((colourModel kind D).evalHom (plainCircle (ι := ι))) 0,
          IsShuffle _ σ ∧
            HEq ((colourModel kind D).eval₂ θ) ((colourModel kind D).evalHom g ◁ σ.hom))
    (w : List ι) (hw : w ≠ []) (hn : w.Nodup)
    (π : (colouredCusps ι).Paragraph (.comp (chain w) (.of .ev)) (.comp (chain w) (.of .ev))) :
    (colourData kind D).eval₂ π = 𝟙 _ := by
  obtain ⟨σ, hσ, hθ⟩ := hC (.comp (chain w) (.of .ev)) ⟨isCoevFree_chain hw, trivial⟩
    (by simpa [ColouredElbow.colours, sentenceColours_chain] using hn) (.whiskerRight π _)
  have h : (colourData kind D).eval₂ π ▷ 𝟙 (unit : M) = 𝟙 _ :=
    (eq_of_heq hθ).trans ((congrArg (_ ◁ ·) (isShuffle_zero hσ rfl)).trans
      (Bicategory.whiskerLeft_id _ _))
  calc (colourData kind D).eval₂ π =
        (ρ_ _).inv ≫ ((colourData kind D).eval₂ π ▷ 𝟙 (unit : M)) ≫ (ρ_ _).hom := by simp
    _ = _ := by rw [h]; simp

/-- The insertion of a colour among coloured sentences. -/
abbrev colouredInsertion (x : ι) :
    (unit : ColouredFree ι) ⟶ tensorObj (plusPoint ι) (minusPoint ι) :=
  (colouredClassModel (ι := ι)).hom (ColouredElbow.ins x)

/-- The twist of the positive point by a colour: the twist by an adjoint of its kind, with the
colour inserted in place of the adjoint. -/
def kindTwist (x : ι) : plusPoint ι ⟶ plusPoint ι :=
  cond (kind x)
    (((SymmetricMonoidalBicategoryData.leftUnitor (plusPoint ι)).inv ≫
        tensorHom (colouredInsertion x) (𝟙 (plusPoint ι))) ≫
      ElbowCells.foldRight (b := minusPoint ι) (braiding (minusPoint ι) (plusPoint ι) ≫
        (colouredClassModel (ι := ι)).hom ColouredElbow.ev))
    ((((SymmetricMonoidalBicategoryData.rightUnitor (plusPoint ι)).hom ≫
        tensorHom (𝟙 (plusPoint ι))
          (colouredInsertion x ≫ braiding (plusPoint ι) (minusPoint ι))) ≫
        (SymmetricMonoidalBicategoryData.associator
          (plusPoint ι) (minusPoint ι) (plusPoint ι)).inv) ≫
      ElbowCells.foldLeft ((colouredClassModel (ι := ι)).hom ColouredElbow.ev))

open MonoidalCategory in
/-- The class of the twist of a colour. -/
theorem cls_kindTwist (x : ι) : cls (kindTwist kind x) = twistClass x := by
  have h := coev_whiskerRight_zigzag (isZigzag_coloured (ι := ι)) (colourClass x)
  have key : ∀ t, colourClass x = colouredCoevClass ι ≫ t ▷ _ → t = twistClass x := fun t ht ↦ by
    rw [← zigzag_twist isZigzag_coloured t, ← ht, colourClass_eq,
      zigzag_twist isZigzag_coloured]
  refine key _ ?_
  rw [← tensorHom_id]
  unfold kindTwist
  cases kind x
  · exact h.1
  · exact h.2

/-- The twist of a colour lies over the twist of its kind. -/
theorem evalHom_kindTwist (x : ι) :
    (colourModel kind D).evalHom (kindTwist kind x) =
      IntPowers.letter D.strandRight D.strandLeft (kind x) := by
  unfold kindTwist
  cases h : kind x
  · change ((_ ≫ tensorHom (𝟙 D.plus) ((colourModel kind D).hom (ColouredElbow.ins x) ≫ _)) ≫ _) ≫
      _ = D.strandLeft
    rw [show (colourModel kind D).hom (ColouredElbow.ins x) = D.evLeft from
      congrArg (fun b ↦ D.hom (cond b Elbow.evRight Elbow.evLeft)) h]
    rfl
  · change (_ ≫ tensorHom ((colourModel kind D).hom (ColouredElbow.ins x)) (𝟙 D.plus)) ≫
      _ = D.strandRight
    rw [show (colourModel kind D).hom (ColouredElbow.ins x) = D.evRight from
      congrArg (fun b ↦ D.hom (cond b Elbow.evRight Elbow.evLeft)) h]
    rfl

/-- A word of twists of colours lies over the word of their kinds. -/
theorem evalHom_colourWord : ∀ w : List ι,
    (colourModel kind D).evalHom (endWord (kindTwist kind) w) =
      IntPowers.word D.strandRight D.strandLeft (w.map kind)
  | [] => rfl
  | x :: w => congrArg₂ (· ≫ ·) (evalHom_kindTwist kind D x) (evalHom_colourWord w)

/-- The chart of the twist of a colour. -/
def kindTwistChart (x : ι) : (colourModel kind D).evalHom (kindTwist kind x) ≅
    D.strandPowers.pow (IntPowers.sign (kind x)) :=
  eqToIso (evalHom_kindTwist kind D x) ≪≫
    D.strandPowers.letterChart D.strandChartRight D.strandChartLeft (kind x)

/-- The chart of a word of colours is that of the word of kinds. -/
theorem wordChart_kindTwist : ∀ w : List ι,
    wordChart kind D D.strandPowers (kindTwistChart kind D) w =
      eqToIso (evalHom_colourWord kind D w) ≪≫
        D.strandPowers.chart D.strandChartRight D.strandChartLeft (w.map kind)
  | [] => (Iso.refl_trans _).symm
  | x :: w => by
    have step : ∀ {A A' B B' : D.plus ⟶ D.plus} (ea : A = A') (eb : B = B') {p q s : ℤ}
        (f : A' ≅ D.strandPowers.pow p) (k : B' ≅ D.strandPowers.pow q) (h : p + q = s),
        whiskerRightIso (eqToIso ea ≪≫ f) B ≪≫
            whiskerLeftIso _ (eqToIso eb ≪≫ k) ≪≫ D.strandPowers.add h =
          eqToIso (congrArg₂ (· ≫ ·) ea eb) ≪≫
            whiskerRightIso f B' ≪≫ whiskerLeftIso _ k ≪≫ D.strandPowers.add h := by
      intro A A' B B' ea eb p q s f k h
      subst ea eb
      simp
    rw [wordChart, wordChart_kindTwist w]
    exact step (evalHom_kindTwist kind D x) (evalHom_colourWord kind D w) _ _ rfl

/-- The loop of a word of colours, bracketed as that of the word of kinds. -/
abbrev kindLoop (w : List ι) : (unit : ColouredFree ι) ⟶ unit :=
  (colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫
    tensorHom (endWord (kindTwist kind) w) (𝟙 (minusPoint ι)) ≫
      (colouredClassModel (ι := ι)).hom ColouredElbow.ev

end Values

/-- The loop of a word of colours lies over that of the word of kinds. -/
theorem evalHom_kindLoop {ι : Type} (kind : ι → Bool) (w : List ι) :
    (colourModel kind universalData).evalHom (kindLoop kind w) = wordLoop (w.map kind) :=
  congrArg (fun f ↦ coevHom ≫ tensorHom f (𝟙 negPt) ≫ evHom)
    (evalHom_colourWord kind universalData w)

variable
  (full : ∀ q : ℤ, universalData.circlePowers.rotate universalData.adjLeft (q - 1) q = 𝟙 _)
  (turn : ∀ a b : ℤ,
    universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show a + 1 + (1 - a) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (b + 1) (a + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - a) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show a + 1 + (1 - a) = 2 by ring) =
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show b + 1 + (1 - b) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (-a + 1) (b + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - b) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show b + 1 + (1 - b) = 2 by ring))

/-- An equation of states, closed. -/
theorem closed_state_eq {B : Type u} [Bicategory.{w, v} B] {o P : B} (C : o ⟶ P) {T T' : P ⟶ P}
    {A K Z : o ⟶ P} (e : P ⟶ o) (p : T ⟶ T') (s : C ≫ T' ⟶ A) (t : A ⟶ Z) (z : C ≫ T ⟶ K)
    (x : K ⟶ Z) (h : C ◁ p ≫ s ≫ t = z ≫ x) :
    C ◁ (p ▷ e) ≫ ((α_ C T' e).inv ≫ s ▷ e) ≫ t ▷ e = (α_ C T e).inv ≫ z ▷ e ≫ x ▷ e := by
  rw [← comp_whiskerRight z, ← h]
  simp

/-- Two successive changes of a closed state are one. -/
theorem closed_state_comp {B : Type u} [Bicategory.{w, v} B] {o P : B} (C : o ⟶ P)
    {T T' K : P ⟶ P} (e : P ⟶ o) (a : T ⟶ T') (b : T' ⟶ K) {ab : T ⟶ K} (h : a ≫ b = ab)
    {Z : o ⟶ o} (x : (C ≫ K) ≫ e ⟶ Z) :
    C ◁ (a ▷ e) ≫ (α_ C T' e).inv ≫ (C ◁ b) ▷ e ≫ x = (α_ C T e).inv ≫ (C ◁ ab) ▷ e ≫ x := by
  rw [← h]
  simp

/-- The inverse of an equation of composites of states. -/
theorem state_inv_eq {C : Type u} [Category.{v} C] {A B D E F G H : C} {a : A ≅ B} {b : B ≅ D}
    {c : D ≅ E} {z : F ≅ E} {p : F ≅ G} {s : H ≅ G} {t : H ≅ A}
    (key : a ≪≫ b ≪≫ c ≪≫ (Iso.refl F ≪≫ z).symm =
      (Iso.refl F ≪≫ p ≪≫ s.symm ≪≫ t).symm) :
    p.hom ≫ s.inv ≫ t.hom = z.hom ≫ (a ≪≫ b ≪≫ c).inv := by
  simpa using (congrArg Iso.inv key).symm

/-- The comparison of loops of powers with circles is that through traces. -/
theorem circleComparison_eq_toTrace (n : ℤ) :
    (circleComparison universalData.stateTwistLeft n).hom =
      (α_ coevHom (tensorHom (twistPowers.pow n) (𝟙 negPt)) evHom).inv ≫
        (coevHom ◁ tensorHom₂ (𝟙 (twistPowers.pow n))
            universalData.partnerPowers.zero.inv) ▷ evHom ≫
          (universalData.circlePowers.toTrace universalData.adjLeft universalData.evLeftPower
            (show -1 + (n + 1) = n by omega)).inv := by
  have key := state_inv_eq (twisted_state_power universalData.strandPowers
    universalData.partnerPowers twistChartLeft (Iso.refl (twistPowers.pow n))
    (show -1 + (n + 1) = n by omega)
    (show ((-1, 0) : ℤ × ℤ) + (n + 1, 0) = (n, 0) by ext <;> simp)
    universalData.stateTwistLeft (Iso.refl (coevHom ≫ tensorHom (twistPowers.pow n) (𝟙 negPt))))
  erw [Iso.refl_trans ((twistPowers.add (show -1 + (n + 1) = n by omega)).symm ≪≫
    whiskerRightIso twistChartLeft.symm _)] at key
  exact closed_state_eq coevHom evHom _ _ _ _ _ key

/-- The chart of a loop of a word of twists is that of the word of colours by the trace. -/
theorem loopChart_eq_wordCircle {ι : Type} (kind : ι → Bool) (w : List ι) :
    eqToHom (evalHom_kindLoop kind w) ≫
        (loopChart (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
          freeComparison (w.map kind)).hom =
      (α_ coevHom _ evHom).inv ≫
        (wordCircle kind universalData twistPowers universalData.partnerPowers
          (kindTwistChart kind universalData) universalData.partnerSlide_add
          universalData.evLeftPower w
          (show -1 + (IntPowers.degree (w.map kind) + 1) = IntPowers.degree (w.map kind) by
            omega)).hom := by
  have aux : ∀ {f f' : posPt ⟶ posPt} (e : f = f') {n : ℤ} (c : f' ≅ twistPowers.pow n)
      {Z : (unit : presentation.Free) ⟶ unit}
      (x : (coevHom ≫ tensorHom (twistPowers.pow n) (universalData.partnerPowers.pow 0)) ≫ evHom ⟶
        Z),
      eqToHom (congrArg (fun f ↦ coevHom ≫ tensorHom f (𝟙 negPt) ≫ evHom) e) ≫
          coevHom ◁ (tensorHom₂ c.hom (𝟙 (𝟙 negPt)) ▷ evHom) ≫
          (α_ coevHom (tensorHom (twistPowers.pow n) (𝟙 negPt)) evHom).inv ≫
            (coevHom ◁ tensorHom₂ (𝟙 (twistPowers.pow n))
              universalData.partnerPowers.zero.inv) ▷ evHom ≫ x =
        (α_ coevHom _ evHom).inv ≫
          (coevHom ◁ tensorHom₂ ((eqToIso e ≪≫ c) ≪≫ eqToIso rfl).hom
            universalData.partnerPowers.zero.inv) ▷ evHom ≫ x := by
    intro f f' e n c Z x
    subst e
    simp only [eqToHom_refl, Category.id_comp, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    exact closed_state_comp _ _ _ _ ((HomFunctor.tensorHom₂_comp _ _ _ _).symm.trans
      (congrArg₂ (fun s t ↦ tensorHom₂ s t) (Category.comp_id _) (Category.id_comp _))) x
  refine Eq.trans ?_ (Eq.trans (aux (evalHom_colourWord kind universalData w)
    (twistPowers.chart twistChartRight twistChartLeft (w.map kind))
    (universalData.circlePowers.toTrace universalData.adjLeft universalData.evLeftPower
      (show -1 + (IntPowers.degree (w.map kind) + 1) = IntPowers.degree (w.map kind) by
        omega)).inv) ?_)
  · exact congrArg _ (congrArg (fun t ↦ coevHom ◁ (tensorHom₂
      (twistPowers.chart twistChartRight twistChartLeft (w.map kind)).hom (𝟙 (𝟙 negPt)) ▷ evHom) ≫
        t) (circleComparison_eq_toTrace _))
  · exact congrArg (fun c :
        (colourModel kind universalData).evalHom (endWord (kindTwist kind) w) ≅
        twistPowers.pow (IntPowers.degree (w.map kind)) ↦
      (α_ coevHom _ evHom).inv ≫ (coevHom ◁ tensorHom₂ (c ≪≫ eqToIso rfl).hom
        universalData.partnerPowers.zero.inv) ▷ evHom ≫
          (universalData.circlePowers.toTrace universalData.adjLeft universalData.evLeftPower
            (show -1 + (IntPowers.degree (w.map kind) + 1) = IntPowers.degree (w.map kind) by
              omega)).inv) (wordChart_kindTwist kind universalData w).symm

/-- The circle of a chain of colours is by a pasting the loop of its word of twists. -/
def kindLoopIso {ι : Type} (kind : ι → Bool) (w : List ι) : chainCircle w ≅ kindLoop kind w :=
  (nonempty_colourLoop_iso (cls_kindTwist kind) w).some ≪≫ α_ _ _ _

/-- The chart of the circle of a chain of colours: by its loop of twists, a circle. -/
def colouredChart {ι : Type} (kind : ι → Bool) (w : List ι) :
    (colourModel kind universalData).evalHom (chainCircle w) ≅
      (freeFrobenius full turn).X (IntPowers.degree (w.map kind) + 1) :=
  (evalPseudofunctor (colourModel kind universalData)).map₂Iso (kindLoopIso kind w) ≪≫
    eqToIso (evalHom_kindLoop kind w) ≪≫
      loopChart (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
        freeComparison (w.map kind)

/-- The words of kinds of the two concatenations of two lists have one degree. -/
theorem degree_map_append_comm {ι : Type} (kind : ι → Bool) (a b : List ι) :
    IntPowers.degree ((a ++ b).map kind) + 1 = IntPowers.degree ((b ++ a).map kind) + 1 := by
  rw [List.map_append, List.map_append, IntPowers.degree_append, IntPowers.degree_append,
    Int.add_comm (IntPowers.degree (a.map kind))]

/-- In charts every rotation of a chain of colours is a power of the rotation of its circle. -/
theorem exists_chainCircle_rotation {ι : Type} (kind : ι → Bool)
    (hkind : ∀ x, kind x = true → ∃ y z : ι, y ≠ z ∧ kind y = false ∧ kind z = false)
    (hC : ∀ g : Sentence (ColouredElbow ι) .unit .unit, IsCoevFree g →
      (sentenceColours g).Nodup → ∀ θ : (colouredCusps ι).Paragraph
        (.comp g (powSentence plainCircle 0)) (.comp g (powSentence plainCircle 0)),
        ∃ σ : endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) 0 ≅
            endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) 0,
          IsShuffle _ σ ∧ HEq ((colourModel kind universalData).eval₂ θ)
            ((colourModel kind universalData).evalHom g ◁ σ.hom))
    (a b : List ι) :
    ∃ (e : chainCircle (a ++ b) ≅ chainCircle (b ++ a)) (k : ℤ),
      evalCell (colourModel kind universalData) e.hom ≫
          (colouredChart full turn kind (b ++ a)).hom =
        (colouredChart full turn kind (a ++ b)).hom ≫
          ((freeFrobenius full turn).rot (IntPowers.degree ((a ++ b).map kind) + 1) ^ k).hom ≫
            eqToHom (congrArg (freeFrobenius full turn).X (degree_map_append_comm kind a b)) := by
  have hq := degree_map_append_comm kind a b
  let m := fun w ↦ (nonempty_colourLoop_iso (cls_kindTwist kind) w).some
  let S := universalData.circlePowers
  have hh : ∀ w : List ι,
      -1 + (IntPowers.degree (w.map kind) + 1) = IntPowers.degree (w.map kind) := fun w ↦ by omega
  have h' : -1 + (IntPowers.degree ((a ++ b).map kind) + 1) =
      IntPowers.degree ((b ++ a).map kind) := by omega
  obtain ⟨e, he⟩ := exists_chain_rotation kind universalData (cls_kindTwist kind)
    (eval₂_chainCircle kind universalData hC) twistPowers universalData.partnerPowers
    (kindTwistChart kind universalData) universalData.partnerSlide_add hkind
    universalData.evLeftPower a b (hh _) h' m
  let k := IntPowers.degree (b.map kind)
  refine ⟨e, k, ?_⟩
  have hc : ∀ w : List ι, (colouredChart full turn kind w).hom =
      evalCell (colourModel kind universalData) (m w).hom ≫
        (wordCircle kind universalData twistPowers universalData.partnerPowers
          (kindTwistChart kind universalData) universalData.partnerSlide_add
          universalData.evLeftPower w (hh w)).hom := fun w ↦
    (congrArg₂ (· ≫ ·) (evalCell_comp (colourModel kind universalData) (m w).hom _)
      (loopChart_eq_wordCircle full turn kind w)).trans
      ((Category.assoc _ _ _).trans (congrArg _ (Iso.hom_inv_id_assoc _ _)))
  have hw : ∀ {q q' : ℤ} (eq : q = q') (w : List ι)
      (h : -1 + q = IntPowers.degree (w.map kind)) (h' : -1 + q' = IntPowers.degree (w.map kind)),
      (wordCircle kind universalData twistPowers universalData.partnerPowers
          (kindTwistChart kind universalData) universalData.partnerSlide_add
          universalData.evLeftPower w h').hom =
        (wordCircle kind universalData twistPowers universalData.partnerPowers
          (kindTwistChart kind universalData) universalData.partnerSlide_add
          universalData.evLeftPower w h).hom ≫
          eqToHom (congrArg (freeFrobenius full turn).X eq) := by
    intro q q' eq w h h'
    subst eq
    exact (Category.comp_id _).symm
  have hr : ((freeFrobenius full turn).rot (IntPowers.degree ((a ++ b).map kind) + 1) ^ k).hom =
      S.rotate universalData.adjLeft k (IntPowers.degree ((a ++ b).map kind) + 1) :=
    universalData.circleRot_zpow _ k
  rw [hc (a ++ b), hc (b ++ a), hw hq (b ++ a) h' (hh _), hr]
  exact ((congrArg _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ _) he).trans (Category.assoc _ _ _))

end CobordismLow.FreeFramed
