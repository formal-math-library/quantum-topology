/-
Rotations of loops of coloured twists as rotations of circles.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.EvidentPastings
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.GridPassage
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PowerCharts
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.DualData
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPostcomposition

/-!
# Rotations of chains are rotations of circles

Endomorphisms of the positive point in the classes of the twists of colours compose to words, and
a colour passes around the loop of a word by a slide off the evaluation and a mate at the
coevaluation which exist up to cusps. In fully dual data with charts of the twists in a grid of
powers this passage is a shift of a trace. If circles of distinct colours have no other
automorphisms than identities up to cusps, the shift of the trace of the power minus one is the
identity, so rotations of chains have rotations of circles as values.

## Main definitions

* `CobordismLow.FreeFramed.colourLoop`: loops of endomorphisms of the positive point.
* `CobordismLow.FreeFramed.wordTrace`, `wordCircle`: their charts.

## Main results

* `CobordismLow.FreeFramed.exists_rotation`: every rotation of a word is by a pasting whose value
  is a rotation of the circle.
-/

noncomputable section

namespace CobordismLow

open CategoryTheory MonoidalCategory Canon.MonoidalElbows in
/-- What moves along the coevaluation moves along the evaluation. -/
theorem TwistedComposites.ev_eq_of_coev_eq {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] {A B : C} {e : A ⊗ B ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ B} (hz : IsZigzag e c)
    {t : A ⟶ A} {h : B ⟶ B} (he : c ≫ t ▷ B = c ≫ A ◁ h) : t ▷ B ≫ e = A ◁ h ≫ e := by
  let : ExactPairing B A := hz.exactPairing
  let : HasRightDual B := ⟨A⟩
  have h₁ : c ≫ hᘁ ▷ B = c ≫ A ◁ h := by
    have := coevaluation_comp_rightAdjointMate h
    change (c ≫ (β_ A B).hom) ≫ B ◁ hᘁ = (c ≫ (β_ A B).hom) ≫ h ▷ A at this
    rw [Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_left,
      ← BraidedCategory.braiding_naturality_right, ← Category.assoc, ← Category.assoc] at this
    exact (cancel_mono (β_ A B).hom).1 this
  rw [show t = hᘁ by rw [← FreeFramed.zigzag_twist hz t, he, ← h₁, FreeFramed.zigzag_twist hz]]
  exact rightAdjointMate_comp_evaluation h

namespace FreeFramed

open CategoryTheory Bicategory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2.Oriented (Point plusWord minusWord)

universe w v u

variable {ι : Type}

/-- The positive point among coloured sentences. -/
abbrev plusPoint (ι : Type) : ColouredFree ι := (colouredClassModel (ι := ι)).obj Point.plus

/-- The negative point among coloured sentences. -/
abbrev minusPoint (ι : Type) : ColouredFree ι := (colouredClassModel (ι := ι)).obj Point.minus

/-- The coloured loop of an endomorphism of the positive point. -/
abbrev colourLoop (f : plusPoint ι ⟶ plusPoint ι) : (unit : ColouredFree ι) ⟶ unit :=
  loopThrough (b := minusPoint ι) ((colouredClassModel (ι := ι)).hom (ColouredElbow.ev (ι := ι)))
    ((colouredClassModel (ι := ι)).hom (ColouredElbow.coev (ι := ι))) f

section Words

variable (g : ι → (plusPoint ι ⟶ plusPoint ι))

variable {g} (hg : ∀ x, cls (g x) = twistClass x)

include hg in
/-- The class of a word of twists. -/
theorem cls_endWord : ∀ w : List ι, cls (endWord g w) = wordClass w
  | [] => rfl
  | x :: w => congrArg₂ (· ≫ ·) (hg x) (cls_endWord w)

include hg in
/-- The circle of a chain is by a pasting the loop of its word. -/
theorem nonempty_colourLoop_iso (w : List ι) :
    Nonempty (Iso (C := (unit : ColouredFree ι) ⟶ unit)
      (Sentence.comp (chain w) (.of .ev)) (colourLoop (endWord g w))) := by
  obtain ⟨j⟩ := Free.nonempty_iso_evalHom_universalModel (P := colouredPresentation ι)
    (.comp (chain w) (.of .ev))
  have h : cls (colouredClassModel.evalHom (.comp (chain w) (.of .ev))) =
      cls (colourLoop (endWord g w)) := by
    rw [cls_circle, ← cls_endWord hg w]
    exact (Category.assoc _ _ _).symm
  obtain ⟨m⟩ := nonempty_iso h
  exact ⟨j.symm ≪≫ m⟩

omit hg in
/-- Every endomorphism slides off the evaluation, with a mate at the coevaluation. -/
theorem exists_slide_colour (x : ι) : ∃ l : minusPoint ι ⟶ minusPoint ι,
    Nonempty (tensorHom (g x) (𝟙 (minusPoint ι)) ≫
          (colouredClassModel (ι := ι)).hom ColouredElbow.ev ≅
        tensorHom (𝟙 (plusPoint ι)) l ≫ (colouredClassModel (ι := ι)).hom ColouredElbow.ev) ∧
      Nonempty ((colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫
          tensorHom (g x) (𝟙 (minusPoint ι)) ≅
        (colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫ tensorHom (𝟙 (plusPoint ι)) l) := by
  obtain ⟨h, hh⟩ := TwistedComposites.exists_eq_coev (isZigzag_coloured (ι := ι))
    (colouredCoevClass ι ≫ MonoidalCategoryStruct.whiskerRight (cls (g x)) _)
  have he := TwistedComposites.ev_eq_of_coev_eq (isZigzag_coloured (ι := ι)) hh
  obtain ⟨l, rfl⟩ := Quotient.exists_rep h
  exact ⟨l, nonempty_iso he, nonempty_iso hh⟩

end Words

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (kind : ι → Bool)
  (D : FullyDualData M)

/-- The value of a passage is the passage of the values. -/
theorem evalCell_loopShift {g f : plusPoint ι ⟶ plusPoint ι} {l : minusPoint ι ⟶ minusPoint ι}
    (slide : tensorHom g (𝟙 (minusPoint ι)) ≫ (colouredClassModel (ι := ι)).hom ColouredElbow.ev ≅
      tensorHom (𝟙 (plusPoint ι)) l ≫ (colouredClassModel (ι := ι)).hom ColouredElbow.ev)
    (mate : (colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫
        tensorHom g (𝟙 (minusPoint ι)) ≅
      (colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫ tensorHom (𝟙 (plusPoint ι)) l) :
    evalCell (colourModel kind D) (loopShift slide mate f) =
      loopShift ((evalPseudofunctor (colourModel kind D)).map₂Iso slide)
        ((evalPseudofunctor (colourModel kind D)).map₂Iso mate)
        ((colourModel kind D).evalHom f) := by
  simp only [loopShift, SlidPowers.passage, bicategoricalComp, evalCell_comp,
    evalCell_whiskerLeft, evalCell_whiskerRight]
  rfl

variable {g : ι → (plusPoint ι ⟶ plusPoint ι)} (hg : ∀ x, cls (g x) = twistClass x)
  (hL : ∀ w : List ι, w ≠ [] → w.Nodup → ∀ π : (colouredCusps ι).Paragraph
    (.comp (chain w) (.of .ev)) (.comp (chain w) (.of .ev)),
      (colourData kind D).eval₂ π = 𝟙 _)

include hg hL in
/-- A loop of distinct colours has no other automorphism up to cusps than the identity. -/
theorem evalCell_colourLoop {w : List ι} (hw : w ≠ []) (hn : w.Nodup)
    (η : colourLoop (endWord g w) ⟶ colourLoop (endWord g w)) :
    evalCell (colourModel kind D) η = 𝟙 _ := by
  obtain ⟨m⟩ := nonempty_colourLoop_iso hg w
  obtain ⟨π, hπ⟩ := Quotient.exists_rep (m.hom ≫ η ≫ m.inv)
  have h : evalCell (colourModel kind D) (m.hom ≫ η ≫ m.inv) = 𝟙 _ :=
    hπ ▸ hL w hw hn π
  rw [evalCell_comp, evalCell_comp] at h
  let μ := (evalPseudofunctor (colourModel kind D)).map₂Iso m
  change μ.hom ≫ evalCell (colourModel kind D) η ≫ μ.inv = 𝟙 _ at h
  calc evalCell (colourModel kind D) η =
        μ.inv ≫ (μ.hom ≫ evalCell (colourModel kind D) η ≫ μ.inv) ≫ μ.hom := by simp
    _ = _ := by rw [h]; simp

variable (W : IntPowers D.plus) (V : IntPowers D.minus)
  (χ : ∀ x, (colourModel kind D).evalHom (g x) ≅ W.pow (IntPowers.sign (kind x)))

/-- The value of a word of twists as a power. -/
def wordChart : ∀ w : List ι, (colourModel kind D).evalHom (endWord g w) ≅
    W.pow (IntPowers.degree (w.map kind))
  | [] => W.zero.symm
  | x :: w => whiskerRightIso (χ x) _ ≪≫ whiskerLeftIso _ (wordChart w) ≪≫ W.add rfl

/-- Charts turn concatenation into addition of exponents. -/
theorem wordChart_append : ∀ (w w' : List ι)
    (h : IntPowers.degree (w.map kind) + IntPowers.degree (w'.map kind) =
      IntPowers.degree ((w ++ w').map kind)),
    (wordChart kind D W χ w).hom ▷ (colourModel kind D).evalHom (endWord g w') ≫
        W.pow (IntPowers.degree (w.map kind)) ◁ (wordChart kind D W χ w').hom ≫ (W.add h).hom =
      evalCell (colourModel kind D) (endWordAppend g w w').hom ≫
        (wordChart kind D W χ (w ++ w')).hom
  | [], w', h => by
    change W.zero.inv ▷ (colourModel kind D).evalHom (endWord g w') ≫
        W.pow 0 ◁ (wordChart kind D W χ w').hom ≫ (W.add (Int.zero_add _)).hom =
      (λ_ _).hom ≫ (wordChart kind D W χ w').hom
    rw [W.zero_add]
    erw [whisker_exchange_assoc]
    erw [inv_hom_whiskerRight_assoc, leftUnitor_naturality]
    rfl
  | x :: w, w', h =>
    (W.step_append (χ x).hom _ _ _ _ rfl h
      ((IntPowers.degree_append _ _).symm.trans (congrArg _ List.map_append.symm)) rfl
      (wordChart_append w w' _)).trans
      (congrArg (· ≫ (wordChart kind D W χ ((x :: w) ++ w')).hom)
        ((congrArg (_ ≫ ·) (evalCell_whiskerLeft (colourModel kind D) (g x)
          (endWordAppend g w w').hom).symm).trans (evalCell_comp (colourModel kind D)
            (α_ _ _ _).hom (g x ◁ (endWordAppend g w w').hom)).symm))

variable {φ : ∀ k, gridPow W V (k, k) ≫ D.ev ≅ D.ev}
  (hφ : ∀ {k l m : ℤ} (h : k + l = m), ((diagPowers W V).add h).hom ▷ D.ev ≫ (φ m).hom =
    (α_ _ _ _).hom ≫ gridPow W V (k, k) ◁ (φ l).hom ≫ (φ k).hom)

/-- The value of the loop of a word as a trace. -/
def wordTrace (w : List ι) {n : ℤ} (h : IntPowers.degree (w.map kind) = n) :
    (colourModel kind D).evalHom (colourLoop (endWord g w)) ≅
      (gridPowers W V φ hφ).powerTrace D.coev n :=
  whiskerRightIso (whiskerLeftIso D.coev
    (gridLetter W V (wordChart kind D W χ w ≪≫ eqToIso (congrArg W.pow h)))) D.ev

/-- The last colour passed around the loop of a word shifts the trace. -/
theorem exists_move {x : ι} {l : minusPoint ι ⟶ minusPoint ι}
    (slide : tensorHom (g x) (𝟙 (minusPoint ι)) ≫
        (colouredClassModel (ι := ι)).hom ColouredElbow.ev ≅
      tensorHom (𝟙 (plusPoint ι)) l ≫ (colouredClassModel (ι := ι)).hom ColouredElbow.ev)
    (mate : (colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫
        tensorHom (g x) (𝟙 (minusPoint ι)) ≅
      (colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫ tensorHom (𝟙 (plusPoint ι)) l)
    (c : List ι) {n : ℤ} (h : IntPowers.degree ((c ++ [x]).map kind) = n)
    (h' : IntPowers.degree ((x :: c).map kind) = n) :
    ∃ η : colourLoop (endWord g (c ++ [x])) ≅ colourLoop (endWord g (x :: c)),
      evalCell (colourModel kind D) η.hom ≫ (wordTrace kind D W V χ hφ (x :: c) h').hom =
        (wordTrace kind D W V χ hφ (c ++ [x]) h).hom ≫
          (gridPowers W V φ hφ).shift ((gridPowers W V φ hφ).cupSlide
            (gridMate (d := D.dualData) W V hφ (χ x)
              ((evalPseudofunctor (colourModel kind D)).map₂Iso slide)
              ((evalPseudofunctor (colourModel kind D)).map₂Iso mate))) n := by
  let i := (endWordAppend g c [x]).symm ≪≫ whiskerLeftIso (endWord g c) (ρ_ (g x))
  have : IsIso (loopShift slide mate (endWord g c)) := by
    unfold loopShift SlidPowers.passage bicategoricalComp
    infer_instance
  refine ⟨whiskerRightIso (whiskerLeftIso ((colouredClassModel (ι := ι)).hom ColouredElbow.coev)
    (tensorIso i (Iso.refl _))) _ ≪≫ @asIso _ _ _ _ _ this, ?_⟩
  have hc : IntPowers.degree (c.map kind) + IntPowers.sign (kind x) = n := by
    rw [← h, List.map_append, IntPowers.degree_append]
    simp [IntPowers.degree]
  have hc' : IntPowers.sign (kind x) + IntPowers.degree (c.map kind) = n := h'
  have key := loopShift_eq_shift (d := D.dualData) (C := D.coev) W V hφ (χ x)
    ((evalPseudofunctor (colourModel kind D)).map₂Iso slide)
    ((evalPseudofunctor (colourModel kind D)).map₂Iso mate)
    (wordChart kind D W χ c) hc hc'
  erw [evalCell_comp, evalCell_whiskerRight, evalCell_whiskerLeft, evalCell_tensorHom₂,
    evalCell_loopShift, Category.assoc]
  have hx : (wordChart kind D W χ (x :: c)).hom ≫ eqToHom (congrArg W.pow h') =
      (χ x).hom ▷ _ ≫ W.pow _ ◁ (wordChart kind D W χ c).hom ≫ (W.add hc').hom := by
    subst h'
    exact Category.comp_id _
  have hi : evalCell (colourModel kind D) i.hom ≫ (wordChart kind D W χ c).hom ▷ _ ≫
      W.pow _ ◁ (χ x).hom ≫ (W.add hc).hom =
        (wordChart kind D W χ (c ++ [x])).hom ≫ eqToHom (congrArg W.pow h) := by
    have ha : ∀ {p q s s' : ℤ} (e : p + q = s) (e' : s = s'),
        (W.add e).hom ≫ eqToHom (congrArg W.pow e') = (W.add (e.trans e')).hom := by
      intro p q s s' e e'
      subst e'
      simp
    have hx0 : (ρ_ ((colourModel kind D).evalHom (g x))).hom ≫ (χ x).hom =
        (wordChart kind D W χ [x]).hom ≫
          eqToHom (congrArg W.pow (Int.add_zero (IntPowers.sign (kind x)))) :=
      (add_zero_letter W (χ x).hom).symm.trans
        (((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
          (congrArg _ (ha (q := 0) rfl (Int.add_zero (IntPowers.sign (kind x)))))))).symm)
    have eA := wordChart_append kind D W χ c [x]
      ((IntPowers.degree_append _ _).symm.trans (congrArg _ List.map_append.symm))
    let μ := (evalPseudofunctor (colourModel kind D)).map₂Iso (endWordAppend g c [x])
    refine (cancel_epi μ.hom).1 ?_
    refine Eq.trans ?_ (Category.assoc μ.hom (wordChart kind D W χ (c ++ [x])).hom _)
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom (congrArg W.pow h)) eA)
    erw [evalCell_comp, evalCell_whiskerLeft]
    change μ.hom ≫ (μ.inv ≫ _ ◁ (ρ_ ((colourModel kind D).evalHom (g x))).hom) ≫ _ = _
    erw [Category.assoc μ.inv, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
      ← Bicategory.whiskerLeft_comp_assoc, hx0, Bicategory.whiskerLeft_comp]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg _ ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg _ (W.whiskerLeft_eqToHom_add (Int.add_zero _) h _ hc)
  change ((D.coev ◁ tensorHom₂ (evalCell _ i.hom) (𝟙 (𝟙 D.minus))) ▷ D.ev) ≫ loopShift _ _ _ ≫
    (D.coev ◁ tensorHom₂ ((wordChart kind D W χ (x :: c)).hom ≫
      eqToHom (congrArg W.pow h')) V.zero.inv) ▷ D.ev =
    (D.coev ◁ tensorHom₂ ((wordChart kind D W χ (c ++ [x])).hom ≫
      eqToHom (congrArg W.pow h)) V.zero.inv) ▷ D.ev ≫ _
  refine (congrArg (fun t ↦ _ ≫ _ ≫ (D.coev ◁ tensorHom₂ t V.zero.inv) ▷ D.ev) hx).trans ?_
  refine (congrArg _ key).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ D.ev) ?_)
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (D.coev ◁ ·) ?_)
  refine (HomFunctor.tensorHom₂_comp _ _ _ _).symm.trans ?_
  exact congrArg₂ (fun s t ↦ tensorHom₂ s t) hi (Category.id_comp _)

section Rotation

variable (hkind : ∀ x, kind x = true → ∃ y z : ι, y ≠ z ∧ kind y = false ∧ kind z = false)
  {l : ι → (minusPoint ι ⟶ minusPoint ι)}
  (slide : ∀ x, tensorHom (g x) (𝟙 (minusPoint ι)) ≫
      (colouredClassModel (ι := ι)).hom ColouredElbow.ev ≅
    tensorHom (𝟙 (plusPoint ι)) (l x) ≫ (colouredClassModel (ι := ι)).hom ColouredElbow.ev)
  (mate : ∀ x, (colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫
      tensorHom (g x) (𝟙 (minusPoint ι)) ≅
    (colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫ tensorHom (𝟙 (plusPoint ι)) (l x))

/-- The slide at the coevaluation by which a colour passes around loops. -/
abbrev colourCupSlide (x : ι) :
    D.coev ⟶ D.coev ≫
      (gridPowers W V φ hφ).pow (IntPowers.sign (kind x), IntPowers.sign (kind x)) :=
  (gridPowers W V φ hφ).cupSlide (gridMate (d := D.dualData) W V hφ (χ x)
    ((evalPseudofunctor (colourModel kind D)).map₂Iso (slide x))
    ((evalPseudofunctor (colourModel kind D)).map₂Iso (mate x)))

include hg hL hkind in
/-- Passing a colour around the trace of the power minus one does nothing: a circle of one colour
of the left adjoint stays under it, and with two more such colours a circle turns around fully. -/
theorem shift_colourCupSlide (x : ι) :
    (gridPowers W V φ hφ).shift (colourCupSlide kind D W V χ hφ slide mate x) (-1) =
      𝟙 ((gridPowers W V φ hφ).powerTrace D.coev (-1)) := by
  have single : ∀ x, kind x = false →
      (gridPowers W V φ hφ).shift (colourCupSlide kind D W V χ hφ slide mate x) (-1) =
        𝟙 ((gridPowers W V φ hφ).powerTrace D.coev (-1)) := by
    intro x hx
    have h : IntPowers.degree ([x].map kind) = -1 := by simp [IntPowers.degree, IntPowers.sign, hx]
    obtain ⟨η, hη⟩ := exists_move kind D W V χ hφ (slide x) (mate x) [] h h
    erw [evalCell_colourLoop kind D hg hL (List.cons_ne_nil x []) (List.nodup_singleton x) η.hom,
      Category.id_comp] at hη
    exact (cancel_epi (wordTrace kind D W V χ hφ [x] h).hom).1
      (hη.symm.trans (Category.comp_id _).symm)
  by_cases hx : kind x = false
  · exact single x hx
  replace hx := Bool.eq_true_of_not_eq_false hx
  obtain ⟨y, z, hyz, hy, hz⟩ := hkind x hx
  have hn : [x, y, z].Nodup := by
    have hxy : x ≠ y := fun e ↦ by simp [e, hy] at hx
    have hxz : x ≠ z := fun e ↦ by simp [e, hz] at hx
    simp [hxy, hxz, hyz]
  have h₁ : IntPowers.degree ([x, y, z].map kind) = -1 := by
    simp [IntPowers.degree, IntPowers.sign, hx, hy, hz]
  have h₂ : IntPowers.degree ([z, x, y].map kind) = -1 := by
    simp [IntPowers.degree, IntPowers.sign, hx, hy, hz]
  have h₃ : IntPowers.degree ([y, z, x].map kind) = -1 := by
    simp [IntPowers.degree, IntPowers.sign, hx, hy, hz]
  obtain ⟨η₁, e₁⟩ := exists_move kind D W V χ hφ (slide z) (mate z) [x, y] h₁ h₂
  obtain ⟨η₂, e₂⟩ := exists_move kind D W V χ hφ (slide y) (mate y) [z, x] h₂ h₃
  obtain ⟨η₃, e₃⟩ := exists_move kind D W V χ hφ (slide x) (mate x) [y, z] h₃ h₁
  erw [single z hz, Category.comp_id] at e₁
  erw [single y hy, Category.comp_id] at e₂
  have key := evalCell_colourLoop kind D hg hL (List.cons_ne_nil x [y, z]) hn
    (η₁.hom ≫ η₂.hom ≫ η₃.hom)
  refine (cancel_epi (wordTrace kind D W V χ hφ [x, y, z] h₁).hom).1 ?_
  let E := fun {f f' : (unit : ColouredFree ι) ⟶ unit} (η : f ⟶ f') ↦
    evalCell (colourModel kind D) η
  calc (wordTrace kind D W V χ hφ [x, y, z] h₁).hom ≫ _ =
        E η₁.hom ≫ (wordTrace kind D W V χ hφ [z, x, y] h₂).hom ≫ _ :=
        (congrArg (· ≫ _) e₁.symm).trans (Category.assoc _ _ _)
    _ = E η₁.hom ≫ E η₂.hom ≫ (wordTrace kind D W V χ hφ [y, z, x] h₃).hom ≫ _ :=
        congrArg _ ((congrArg (· ≫ _) e₂.symm).trans (Category.assoc _ _ _))
    _ = E η₁.hom ≫ E η₂.hom ≫ E η₃.hom ≫ (wordTrace kind D W V χ hφ [x, y, z] h₁).hom :=
        congrArg _ (congrArg _ e₃.symm)
    _ = E (η₁.hom ≫ η₂.hom ≫ η₃.hom) ≫ (wordTrace kind D W V χ hφ [x, y, z] h₁).hom := by
        change _ = evalCell (colourModel kind D) (η₁.hom ≫ η₂.hom ≫ η₃.hom) ≫ _
        erw [evalCell_comp, evalCell_comp, Category.assoc, Category.assoc]
    _ = 𝟙 _ ≫ (wordTrace kind D W V χ hφ [x, y, z] h₁).hom := congrArg (· ≫ _) key
    _ = _ := (Category.id_comp _).trans (Category.comp_id _).symm

variable (ℓ : D.evLeft ≅ D.coev ≫ (gridPowers W V φ hφ).pow (-1, 0))

/-- The value of the loop of a word as a circle. -/
def wordCircle (w : List ι) {q : ℤ} (h : -1 + q = IntPowers.degree (w.map kind)) :
    (colourModel kind D).evalHom (colourLoop (endWord g w)) ≅
      (gridPowers W V φ hφ).circle D.adjLeft q :=
  wordTrace kind D W V χ hφ w rfl ≪≫ ((gridPowers W V φ hφ).toTrace D.adjLeft ℓ h).symm

include hg hL hkind in
/-- The loop of a concatenation is carried to that of the concatenation in the other order by a
2-morphism whose value is the rotation of the circle by the degree of the word passed around. -/
theorem exists_rotation : ∀ (b a : List ι) {q : ℤ}
    (h : -1 + q = IntPowers.degree ((a ++ b).map kind))
    (h' : -1 + q = IntPowers.degree ((b ++ a).map kind)),
    ∃ η : colourLoop (endWord g (a ++ b)) ≅ colourLoop (endWord g (b ++ a)),
      evalCell (colourModel kind D) η.hom ≫ (wordCircle kind D W V χ hφ ℓ (b ++ a) h').hom =
        (wordCircle kind D W V χ hφ ℓ (a ++ b) h).hom ≫
          (gridPowers W V φ hφ).rotate D.adjLeft (IntPowers.degree (b.map kind)) q := by
  choose l hs using exists_slide_colour (g := g)
  let slide := fun x ↦ (hs x).1.some
  let mate := fun x ↦ (hs x).2.some
  intro b
  induction b using List.reverseRecOn with
  | nil =>
    intro a q h
    rw [List.nil_append]
    intro h'
    have eq : ∀ {w : List ι} (e : w = a) (h : -1 + q = IntPowers.degree (w.map kind)),
        evalCell (colourModel kind D) (eqToHom (congrArg (colourLoop <| endWord g ·) e)) ≫
            (wordCircle kind D W V χ hφ ℓ a h').hom = (wordCircle kind D W V χ hφ ℓ w h).hom := by
      intro w e h
      subst e
      exact Category.id_comp _
    exact ⟨eqToIso (congrArg (colourLoop <| endWord g ·) (List.append_nil a)),
      (eq (List.append_nil a) h).trans
        (by erw [SlidPowers.rotate_zero, Category.comp_id])⟩
  | append_singleton b x ih =>
    intro a
    rw [← List.append_assoc, List.append_assoc b [x] a]
    intro q h h'
    have hx : -1 + q = IntPowers.degree ((x :: (a ++ b)).map kind) := h.trans (by
      simp [List.map_append, IntPowers.degree_append, IntPowers.degree]; omega)
    obtain ⟨η₁, e₁⟩ := ih (x :: a) (q := q) hx h'
    obtain ⟨η₂, e₂⟩ := exists_move kind D W V χ hφ (slide x) (mate x) (a ++ b) h.symm hx.symm
    have hc : ∀ (w : List ι) (hw : -1 + q = IntPowers.degree (w.map kind)),
        (wordCircle kind D W V χ hφ ℓ w hw).hom = (wordTrace kind D W V χ hφ w hw.symm).hom ≫
          ((gridPowers W V φ hφ).toTrace D.adjLeft ℓ (rfl : -1 + q = -1 + q)).inv := by
      have aux : ∀ (w : List ι) {n : ℤ} (hn : IntPowers.degree (w.map kind) = n)
          (hq : -1 + q = n), (wordCircle kind D W V χ hφ ℓ w (hq.trans hn.symm)).hom =
            (wordTrace kind D W V χ hφ w hn).hom ≫
              ((gridPowers W V φ hφ).toTrace D.adjLeft ℓ hq).inv := by
        intro w n hn hq
        subst hn
        rfl
      exact fun w hw ↦ aux w hw.symm rfl
    let T := (gridPowers W V φ hφ).toTrace D.adjLeft ℓ (rfl : -1 + q = -1 + q)
    have hr := (gridPowers W V φ hφ).rotate_toTrace_of_shift D.adjLeft ℓ
      (rfl : -1 + q = -1 + q) (colourCupSlide kind D W V χ hφ slide mate x)
      (shift_colourCupSlide kind D hg hL W V χ hφ hkind slide mate x)
    have hr' : (gridPowers W V φ hφ).shift (colourCupSlide kind D W V χ hφ slide mate x) (-1 + q) ≫
        T.inv = T.inv ≫ (gridPowers W V φ hφ).rotate D.adjLeft (IntPowers.sign (kind x)) q := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact hr.symm
    refine ⟨η₂ ≪≫ η₁, ?_⟩
    let k := IntPowers.degree (b.map kind)
    rw [show IntPowers.degree ((b ++ [x]).map kind) = k + IntPowers.sign (kind x) by
      simp [k, List.map_append, IntPowers.degree_append, IntPowers.degree]]
    let E := fun {f f' : (unit : ColouredFree ι) ⟶ unit} (η : f ⟶ f') ↦
      evalCell (colourModel kind D) η
    let S := gridPowers W V φ hφ
    let U := (wordTrace kind D W V χ hφ (a ++ b ++ [x]) h.symm).hom
    calc evalCell (colourModel kind D) (η₂.hom ≫ η₁.hom) ≫ _ =
          (E η₂.hom ≫ E η₁.hom) ≫ _ := congrArg (· ≫ _) (evalCell_comp _ _ _)
      _ = E η₂.hom ≫ (wordCircle kind D W V χ hφ ℓ (x :: (a ++ b)) hx).hom ≫
            S.rotate D.adjLeft k q := (Category.assoc _ _ _).trans (congrArg _ e₁)
      _ = E η₂.hom ≫ ((wordTrace kind D W V χ hφ (x :: (a ++ b)) hx.symm).hom ≫ T.inv) ≫
            S.rotate D.adjLeft k q := congrArg _ (congrArg (· ≫ _) (hc _ hx))
      _ = (E η₂.hom ≫ (wordTrace kind D W V χ hφ (x :: (a ++ b)) hx.symm).hom) ≫
            T.inv ≫ S.rotate D.adjLeft k q :=
          (congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = (U ≫ S.shift (colourCupSlide kind D W V χ hφ slide mate x) (-1 + q)) ≫
            T.inv ≫ S.rotate D.adjLeft k q := congrArg (· ≫ _) e₂
      _ = U ≫ (S.shift (colourCupSlide kind D W V χ hφ slide mate x) (-1 + q) ≫ T.inv) ≫
            S.rotate D.adjLeft k q :=
          (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
      _ = U ≫ (T.inv ≫ S.rotate D.adjLeft (IntPowers.sign (kind x)) q) ≫
            S.rotate D.adjLeft k q := congrArg (fun t ↦ _ ≫ t ≫ _) hr'
      _ = (U ≫ T.inv) ≫ S.rotate D.adjLeft (IntPowers.sign (kind x)) q ≫
            S.rotate D.adjLeft k q :=
          (congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = _ := congrArg₂ (· ≫ ·) (hc _ h).symm (S.rotate_rotate D.adjLeft _ _ q)

include hg hL hkind in
/-- Every rotation of a chain is by a pasting of coloured cusps whose value, read in charts of the
two circles through the loops of their words, is the rotation of the circle by the degree of the
word passed around. -/
theorem exists_chain_rotation (a b : List ι) {q : ℤ}
    (h : -1 + q = IntPowers.degree ((a ++ b).map kind))
    (h' : -1 + q = IntPowers.degree ((b ++ a).map kind))
    (m : ∀ w : List ι, chainCircle w ≅ colourLoop (endWord g w)) :
    ∃ e : chainCircle (a ++ b) ≅ chainCircle (b ++ a),
      evalCell (colourModel kind D) e.hom ≫ evalCell (colourModel kind D) (m (b ++ a)).hom ≫
          (wordCircle kind D W V χ hφ ℓ (b ++ a) h').hom =
        (evalCell (colourModel kind D) (m (a ++ b)).hom ≫
          (wordCircle kind D W V χ hφ ℓ (a ++ b) h).hom) ≫
            (gridPowers W V φ hφ).rotate D.adjLeft (IntPowers.degree (b.map kind)) q := by
  obtain ⟨η, e⟩ := exists_rotation kind D hg hL W V χ hφ hkind ℓ b a h h'
  refine ⟨m (a ++ b) ≪≫ η ≪≫ (m (b ++ a)).symm, ?_⟩
  erw [evalCell_comp, evalCell_comp]
  let μ := (evalPseudofunctor (colourModel kind D)).map₂Iso (m (b ++ a))
  refine (Category.assoc _ _ _).trans ((congrArg _ ?_).trans (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).trans ((congrArg _ (μ.inv_hom_id_assoc _)).trans e)

end Rotation

end FreeFramed

end CobordismLow
