/-
Cells between sentences of generators and pairs which scan to members of a class of steps.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonReading
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.CellSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopCells

/-!
# Cells scanning to a class of steps

For a class of steps stable under scans the cells between sentences of generators and pairs whose
cells of paths scan to it compose, whisker, extend by a letter and contain identifications.  With
the pushes and pulls of loops and the planar loops, it has the loop at a cup, the units, the
associator and the twists of the two letters at the head.

## Main definitions

* `Push.stepCells`: the cells scanning to a class.

## Main results

* `Push.conjugateCell_liftTwist`: the twist behind a letter is planar.
* `Push.isMatchedLoop_twists`: so the twists of two letters are matched.
-/

universe w v u₁ u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon (BicatSquare SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ tensorComp
  tensorId tensorIso)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- A loop of an identity keeps its value behind a further 1-cell. -/
theorem loop_past {B : Type u₁} [Bicategory.{w, v} B] {a b c : B} {m : 𝟙 a ⟶ 𝟙 a} {T : a ⟶ b}
    {x : T ⟶ T} (A : b ⟶ c) (e : m ▷ T ≫ (λ_ T).hom = (λ_ T).hom ≫ x) :
    m ▷ (T ≫ A) ≫ (λ_ (T ≫ A)).hom = (λ_ (T ≫ A)).hom ≫ x ▷ A := by
  calc _ = (α_ _ _ _).inv ≫ (m ▷ T ≫ (λ_ T).hom) ▷ A := by bicategory
    _ = _ := by rw [e]; bicategory

/-- A cell on an identity of the second factor, whiskered by a 1-cell on it. -/
theorem tensorHom₂_whiskerRightSnd {M : Type u₁} [Bicategory.{w, v} M]
    [Canon.SymmetricMonoidalBicategory M] (a : M) {b c : M} {m : 𝟙 b ⟶ 𝟙 b} {P : b ⟶ c}
    {x : P ⟶ P} (e : m ▷ P ≫ (λ_ P).hom = (λ_ P).hom ≫ x) :
    ((tensorId a b).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) m ≫ (tensorId a b).hom) ▷ tensorHom (𝟙 a) P ≫
        (λ_ (tensorHom (𝟙 a) P)).hom =
      (λ_ (tensorHom (𝟙 a) P)).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) x := by
  have hl : (tensorId a b).hom ▷ tensorHom (𝟙 a) P ≫ (λ_ (tensorHom (𝟙 a) P)).hom =
      (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) P).hom ≫ tensorHom₂ (λ_ (𝟙 a)).hom (λ_ P).hom := by
    rw [show tensorHom₂ (λ_ (𝟙 a)).hom (λ_ P).hom = SymmetricMonoidalBicategoryData.tensor.map₂
      (λ_ (𝟙 a ×ₘ P : (a, b) ⟶ (a, c))).hom from rfl,
      SymmetricMonoidalBicategoryData.tensor.map₂_left_unitor]
    simp [tensorId, tensorComp]
  have hn := Canon.HomFunctor.tensorComp_natural (𝟙 (𝟙 a)) m (𝟙 (𝟙 a)) (𝟙 P)
  rw [← cancel_epi ((tensorId a b).hom ▷ tensorHom (𝟙 a) P)]
  simp only [Canon.HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.id_comp,
    id_whiskerRight, Category.comp_id] at hn
  simp only [comp_whiskerRight, Category.assoc]
  rw [hl, reassoc_of% hl, reassoc_of% hn, ← Canon.HomFunctor.tensorHom₂_comp,
    ← Canon.HomFunctor.tensorHom₂_comp, e]
  simp

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The twist behind a letter is the planar loop behind that letter. -/
theorem conjugateCell_liftTwist {q : ℕ} {L : List PUnit.{u + 1}} (a b : Fin q)
    (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    conjugateCell (p := (Layers.nil (letter :: L)).lift letter)
        (q := (Layers.nil (letter :: L)).lift letter)
        (liftOneCell letter (twistHead D L).inv)
        (⟨q, (a, b, cs), ps⟩ : State (letter :: letter :: L)) =
      (behindLetter (Forest.act D.mul q a)
        (Forest.openForest D.mul D.unit q (L := letter :: L) (b, cs))
        (openTwist D b cs).symm).hom ▷ tail D ps := by
  have e₀ : (twistHead D L).inv ▷ Forest.openForest D.mul D.unit q (L := letter :: L) (b, cs) ≫
      (λ_ _).hom = (λ_ _).hom ≫ (openTwist D b cs).inv :=
    loop_past (Forest.act D.mul q b) (by
      simpa [twistHead] using
        tensorHom₂_whiskerRight D.twist.inv (Forest.openForest D.mul D.unit q cs))
  refine (congrArg (fun m => conjugateCell (p := Layers.nil (letter :: letter :: L))
    (q := Layers.nil _) m (⟨q, (a, b, cs), ps⟩ : State (letter :: letter :: L))) ?_).trans
    (whiskerLoop (Forest.act D.mul q a) (tail D ps) (tensorHom₂_whiskerRightSnd D.obj e₀))
  rfl

variable (S : StepClass.{w, v, u₁, u} D)

/-- The cells of paths scanning to a class of steps. -/
abbrev stepCells : CellClass.{w, v, u₁, u} D :=
  fun _ _ _ _ m => ScansToSteps S m

variable {S} {h : D.RigidityLaw} (hS : IsScanStable S)
include hS

variable {x y z : Word PUnit.{u + 1}}

/-- An identification scans to the class. -/
theorem scansToSteps_eqToHom {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    (e : p = q) : ScansToSteps S (eqToHom (congrArg (pathValue D) e)) := by
  subst e
  intro t
  rw [eqToHom_refl, conjugateCell_id]
  exact hS.id _

/-- An identification between sentences is matched. -/
theorem isMatchedLoop_identification {f g : Sentence LoopHom x y}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ≅
      g.eval (letterValue D) (fun z => loopValue D z)}
    (hη : (loopReading D h).IsMatched
      (fun {_ _ _ _} m => SymmetricMonoidalBicategoryData.IsIdentification (obj := letterValue D)
        (hom := fun f => layerValue D f) m) η) :
    IsMatchedLoop h (stepCells S) η.hom ∧ IsMatchedLoop h (stepCells S) η.inv := by
  refine ⟨fun l => ?_, fun l => ?_⟩ <;> obtain ⟨m, ⟨e, rfl⟩, hl⟩ := hη l
  · exact ⟨_, scansToSteps_eqToHom hS e, hl⟩
  · exact ⟨_, scansToSteps_eqToHom hS e.symm, LayerReading.Matches.inv hl⟩

/-- Composites of matched cells are matched. -/
theorem isMatchedLoop_comp {f g k : Sentence LoopHom x y}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ⟶
      g.eval (letterValue D) (fun z => loopValue D z)}
    {θ : g.eval (letterValue D) (fun z => loopValue D z) ⟶
      k.eval (letterValue D) (fun z => loopValue D z)}
    (hη : IsMatchedLoop h (stepCells S) η) (hθ : IsMatchedLoop h (stepCells S) θ) :
    IsMatchedLoop h (stepCells S) (η ≫ θ) := fun l =>
  let ⟨m, hm, hl⟩ := hη l
  let ⟨n, hn, hl'⟩ := hθ l
  ⟨m ≫ n, fun t => by rw [conjugateCell_comp]; exact hS.comp (hm t) (hn t), hl.trans hl'⟩

/-- A matched cell behind a sentence is matched. -/
theorem isMatchedLoop_whiskerLeft (f : Sentence LoopHom x y) {g g' : Sentence LoopHom y z}
    {η : g.eval (letterValue D) (fun z => loopValue D z) ⟶
      g'.eval (letterValue D) (fun z => loopValue D z)}
    (hη : IsMatchedLoop h (stepCells S) η) :
    IsMatchedLoop h (stepCells S) (f := .comp f g) (g := .comp f g')
      (f.eval (letterValue D) (fun z => loopValue D z) ◁ η) := fun l =>
  let ⟨_, hn, hl⟩ := hη l
  ⟨_, scansToSteps_prependPath hS [] _ hn, LayerReading.Matches.whiskerLeft f hl⟩

omit hS in
/-- A matched cell in front of a sentence is matched. -/
theorem isMatchedLoop_whiskerRight {f f' : Sentence LoopHom x y}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ⟶
      f'.eval (letterValue D) (fun z => loopValue D z)}
    (hη : IsMatchedLoop h (stepCells S) η) (g : Sentence LoopHom y z) :
    IsMatchedLoop h (stepCells S) (f := .comp f g) (g := .comp f' g)
      (η ▷ g.eval (letterValue D) (fun z => loopValue D z)) := fun l => by
  obtain ⟨m, hm, hl⟩ := hη l
  refine ⟨_, scansToSteps_append_nil _ hm, ?_⟩
  simpa using LayerReading.Matches.whiskerRight hl g

omit hS in
/-- A matched cell beside a letter is matched. -/
theorem isMatchedLoop_tensorLetter {f f' : Sentence LoopHom x y}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ⟶
      f'.eval (letterValue D) (fun z => loopValue D z)}
    (hη : IsMatchedLoop h (stepCells S) η) :
    IsMatchedLoop h (stepCells S) (f := .tensor f (.id circle)) (g := .tensor f' (.id circle))
      (tensorHom₂ η (𝟙 (𝟙 D.obj))) := fun l => by
  obtain ⟨m, hm, hl⟩ := hη (circle.flatten l)
  refine ⟨_, ?_, hl.tensor (LayerReading.Matches.refl (.id circle) l)⟩
  have := scansToSteps_append_nil (y.liftLayers ((loopReading D h).layers (.id circle) l)) hm
  convert this using 1
  erw [LayerReading.liftCell_id, Bicategory.whiskerLeft_id, Category.comp_id]

/-- A cell at the head with trivial scans is matched with its inverse. -/
theorem isMatchedLoop_of_trivial {f g : Sentence LoopHom x y}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ≅
      g.eval (letterValue D) (fun z => loopValue D z)}
    {m : ∀ l, pathValue D ((loopReading D h).layers f l) ≅
      pathValue D ((loopReading D h).layers g l)}
    (hl : ∀ l, (loopReading D h).Matches η.hom l (m l).hom)
    (hm : ∀ (l : List PUnit.{u + 1}) (t : State (y.flatten l)),
      ∃ e : scanPath ((loopReading D h).layers f l) t = scanPath ((loopReading D h).layers g l) t,
        conjugateCell (m l).hom t = eqToHom (congrArg (fun s => State.value D s) e)) :
    IsMatchedLoop h (stepCells S) η.hom ∧ IsMatchedLoop h (stepCells S) η.inv := by
  have aux : ∀ {L : List PUnit.{u + 1}} {s s' : State L} (e : s = s'),
      S s s' (eqToHom (congrArg (fun s => State.value D s) e)) := by
    rintro _ s _ rfl
    exact hS.id s
  refine ⟨fun l => ⟨_, fun t => ?_, hl l⟩,
    fun l => ⟨_, fun t => ?_, LayerReading.Matches.inv (hl l)⟩⟩
  · obtain ⟨e, he⟩ := hm l t
    exact he ▸ aux e
  · obtain ⟨e, he⟩ := hm l t
    have e' : conjugateCell (m l).inv t =
        eqToHom (congrArg (fun s => State.value D s) e.symm) := by
      have k : conjugateCell (m l).hom t ≫ conjugateCell (m l).inv t = 𝟙 _ := by
        rw [← conjugateCell_comp, Iso.hom_inv_id, conjugateCell_id]
      rw [he] at k
      rw [← cancel_epi (eqToHom (congrArg (fun s => State.value D s) e)), k]
      simp
    exact e' ▸ aux e.symm

variable (hplanar : ∀ {L : List PUnit.{u + 1}} {s : State L} {z : s.value D ⟶ s.value D},
  IsPlanar D s z → S s s z)
include hplanar

/-- A twist at the first of two letters and an inverse twist at the second are matched. -/
theorem isMatchedLoop_twists :
    IsMatchedLoop h (stepCells S) (f := .id (.tensor circle circle))
      (g := .id (.tensor circle circle))
      ((tensorId D.obj D.obj).inv ≫ tensorHom₂ D.twist.hom D.twist.inv ≫
        (tensorId D.obj D.obj).hom) := by
  have hi := isMatchedLoop_identification (h := h) hS
    (LayerReading.isMatched_tensorId (R := loopReading D h)
      (SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification) circle circle)
  refine isMatchedLoop_comp hS hi.2 (isMatchedLoop_comp hS (fun l => ?_) hi.1)
  have h₁ : (loopReading D h).Matches (f := .id circle) (g := .id circle) D.twist.hom
      (circle.flatten l) (twistHead D _).hom := matches_twistHead h _
  have h₂ : (loopReading D h).Matches (f := .id circle) (g := .id circle) D.twist.inv l
      (twistHead D l).inv := (matches_twistHead h l).inv
  refine ⟨_, ?_, h₁.tensor h₂⟩
  have k₁ : ScansToSteps S (twistHead D (circle.flatten l)).hom := by
    rintro ⟨q, ⟨c, cs⟩, ps⟩
    rw [conjugateCell_twistHead]
    exact hplanar (.twist c cs ps)
  have k₂ : ScansToSteps S (liftOneCell letter (twistHead D l).inv) := by
    rintro ⟨q, ⟨a, b, cs⟩, ps⟩
    rw [conjugateCell_liftTwist]
    exact hplanar ((IsOpenPlanar.front a (IsOpenPlanar.twist b cs).symm).isPlanar ps).1
  have := scansToSteps_comp hS [] (scansToSteps_append_nil
      (circle.liftLayers ((loopReading D h).layers (.id circle) l)) k₁)
    (scansToSteps_prependPath hS []
      ((loopReading D h).layers (.id circle) (circle.flatten l)) k₂)
  simpa [liftAllCell, Word.liftCell, liftOneCell] using this

end BordismPresentation.Push
