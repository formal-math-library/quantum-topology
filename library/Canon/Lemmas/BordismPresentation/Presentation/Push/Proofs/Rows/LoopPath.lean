/-
The cells of paths by which `ε†` and `ε` put a torus on a circle and take it off.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.HandleSentences
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.RightUnitCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet

/-!
# A torus from a circle

A unit opened on the second input of pants, a loop at its cup and the associator backwards put the
path of a torus on a circle.  By `ε†` at the left frame this cell of paths matches `ε†`, and the
same stages backwards, with the loop closed, match `ε`.

## Main definitions

* `Push.torusLoop`, `Push.torusLoopClose`: the cells of paths.
* `Push.torusInsert`, `Push.torusRemove`: they in front of a row of handles.

## Main results

* `Push.matches_torusLoop`, `Push.matches_torusLoopClose`: they match `ε†` and `ε`.
* `Push.componentPathIso_genus`, `Push.componentPathIso_lower`: a handle inserted or removed at the
  start of a component is a torus put on or taken off the start of its path.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers IsLayerCongruence tensorIso)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The moves which only identify equal paths. -/
def IdentifyingMove {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    (m : pathValue D p ≅ pathValue D q) : Prop :=
  ∃ e : p = q, m = eqToIso (congrArg (pathValue D) e)

/-- They form a congruence of moves. -/
theorem isLayerCongruence_identifyingMove :
    IsLayerCongruence (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
      (fun {_ _ _ _} m => IdentifyingMove D m) where
  refl p := ⟨rfl, rfl⟩
  symm := by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  trans := by rintro _ _ _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  prepend f := by rintro _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, by ext; simp⟩
  append r := by rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ext; simp⟩
  lift x := by
    rintro _ _ _ _ _ ⟨rfl, rfl⟩
    refine ⟨rfl, Iso.ext ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom]
    change _ ≫ Canon.SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 _) (𝟙 _) ≫ _ = 𝟙 _
    rw [Canon.HomFunctor.tensorHom₂_id]
    simp

/-- The path of a pair behind the circle, pants on it and pants. -/
abbrev pairPantsPath : Layers RibbonLayer [letter.{u}] [letter.{u}] :=
  .cons (.cons letter (.of (.pair []))) (.cons (.of (.pants [letter])) (.cons (.of (.pants []))
    (.nil _)))

/-- A unit opened behind the circle, a loop at its cup and the associator backwards. -/
def torusLoop : pathValue D (.nil [letter.{u}]) ⟶ pathValue D pairPantsPath.{u} :=
  (rightUnitHead D []).inv ≫
    ((Layers.evalAppend (letterValue D) (fun g => layerValue D g)
        ((Layers.cons (.of (.cup [])) (.nil [letter])).lift letter)
        (.cons (.of (.pants [])) (.nil _))).hom ≫
      liftOneCell letter (loopHead D []) ▷ _ ≫
      (Layers.evalAppend (letterValue D) (fun g => layerValue D g)
        ((Layers.cons (.of (.pair [])) (.cons (.of (.pants [])) (.nil [letter]))).lift letter)
        (.cons (.of (.pants [])) (.nil _))).inv) ≫
    (Layer.cons letter (.of (RibbonLayer.pair []))).eval (letterValue D) (fun g => layerValue D g) ◁
      (assocHead D []).inv

variable {D} (h : D.RigidityLaw)

/-- The right unit opened on the second input. -/
theorem matches_unitOpen :
    (loopReading.{w, v, u₁, u} D h).Matches (f := .id circle) (g := loopStage₁)
      (unitSection D).inv [] (rightUnitHead D []).inv := by
  have hρ : (loopReading.{w, v, u₁, u} D h).Matches
      (f := .comp (.tensor (.id circle) loopCup) loopPants) (g := .rightUnitorInv circle)
      D.rightUnit.hom [] (rightUnitHead D []).hom := matches_rightUnitHead D h []
  have hc := LayerReading.Matches.inv (R := loopReading.{w, v, u₁, u} D h)
    (f := .id circle) (g := .comp (.rightUnitor circle) (.rightUnitorInv circle))
    (η := (Canon.SymmetricMonoidalBicategoryData.rightUnitor (circle.eval (letterValue D))).unit)
    (l := []) (m := Iso.refl (𝟙 (nest (letterValue D) (circle.flatten []))))
    (LayerReading.matches_rightUnitorUnit circle [])
  have hu := ((LayerReading.matches_compAssoc (R := loopReading.{w, v, u₁, u} D h)
    (.rightUnitor circle) (.tensor (.id circle) loopCup) loopPants []).trans
      ((LayerReading.Matches.refl (R := loopReading D h) (.rightUnitor circle) []).hcomp hρ)).trans
        hc
  refine LayerReading.Matches.inv (R := loopReading.{w, v, u₁, u} D h) (f := loopStage₁)
    (g := .id circle) (η := unitSection D) (l := []) (m := rightUnitHead D []) ?_
  refine (congrArg₂ (fun η m => (loopReading.{w, v, u₁, u} D h).Matches (f := loopStage₁)
    (g := .id circle) η [] m) ?_ ?_).mp hu
  · simp only [id_whiskerRight, Category.id_comp]
    exact Category.assoc _ _ _
  · simp only [Layers.evalAppend, eqToHom_refl]
    simp
    have key : ∀ {a : N.carrier} {P : a ⟶ a} (x : P ⟶ 𝟙 a),
        (λ_ P).inv ≫ 𝟙 a ◁ x ≫ (ρ_ (𝟙 a)).hom = x := by
      intros
      bicategory
    exact key _

/-- The loop at the cup of the second input. -/
theorem matches_loopBehind :
    (loopReading.{w, v, u₁, u} D h).Matches (f := loopStage₁)
      (g := .comp (secondInput (.comp (.of LoopHom.pair) loopPants)) loopPants)
      (((Sentence.rightUnitor circle : Sentence LoopHom _ _).eval (letterValue D)
        (fun z => loopValue D z) ◁ Canon.SymmetricMonoidalBicategoryData.tensorHom₂
          (𝟙 (𝟙 D.obj)) (loopAtCup D)) ▷ D.mul) []
      ((Layers.evalAppend (letterValue D) (fun g => layerValue D g)
          ((Layers.cons (.of (.cup [])) (.nil [letter])).lift letter)
          (.cons (.of (.pants [])) (.nil _))).hom ≫
        liftOneCell letter (loopHead D []) ▷ _ ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g)
          ((Layers.cons (.of (.pair [])) (.cons (.of (.pants [])) (.nil [letter]))).lift letter)
          (.cons (.of (.pants [])) (.nil _))).inv) := by
  have hl := (((LayerReading.Matches.refl (R := loopReading.{w, v, u₁, u} D h)
      (.rightUnitor circle) []).hcomp
    ((LayerReading.Matches.refl (R := loopReading D h) (.id circle) _).tensor
      (matches_loopHead h []))).hcomp
      (LayerReading.Matches.refl (R := loopReading D h) loopPants []))
  dsimp only [LayerReading.Matches] at hl ⊢
  simp only [id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id]
    at hl
  refine (congrArg₂ (fun e z => Canon.BicatSquare.IsNatural _ _ e z) rfl ?_).mp hl
  have key : ∀ {a b c : N.carrier} {P P' : a ⟶ b} {q : b ⟶ c} {X Y : a ⟶ c} (m : P ⟶ P')
      (A : X ⟶ P ≫ q) (B : P' ≫ q ⟶ Y),
      A ≫ ((λ_ P).inv ≫ 𝟙 a ◁ ((λ_ P).inv ≫ 𝟙 a ◁ m ≫ (λ_ P').hom) ≫ (λ_ P').hom) ▷ q ≫ B =
        A ≫ m ▷ q ≫ B := by
    intros
    simp
  exact key (liftOneCell letter (loopHead D [])) _ _

/-- The associator read backwards through the pants. -/
theorem matches_assocBack (L : List PUnit.{u + 1}) :
    (loopReading.{w, v, u₁, u} D h).Matches
      (f := .comp (.tensor (.id circle) loopPants) loopPants)
      (g := .comp (.assocInv circle circle circle)
        (.comp (.tensor loopPants (.id circle)) loopPants))
      (Pseudomonoid.assocInv D.mul D.assoc).hom L (assocHead D L).inv := by
  let X : Sentence LoopHom.{u} (.tensor circle (.tensor circle circle)) circle :=
    .comp (.tensor (.id circle) loopPants) loopPants
  let Y : Sentence LoopHom.{u} (.tensor (.tensor circle circle) circle) circle :=
    .comp (.tensor loopPants (.id circle)) loopPants
  have h₁ := LayerReading.Matches.inv (R := loopReading.{w, v, u₁, u} D h)
    (f := .comp (.id _) X) (g := X) (η := λ_ _) (l := L)
    (m := Iso.refl (pathValue D ((loopReading.{w, v, u₁, u} D h).layers X L)))
    (LayerReading.matches_idComp X L)
  have h₂ := LayerReading.Matches.inv (R := loopReading.{w, v, u₁, u} D h)
    (f := .comp (.assocInv circle circle circle) (.assoc circle circle circle)) (g := .id _)
    (η := (Canon.SymmetricMonoidalBicategoryData.associator (circle.eval (letterValue D))
      (circle.eval (letterValue D)) (circle.eval (letterValue D))).counit) (l := L)
    (m := Iso.refl (𝟙 (nest (letterValue D)
      ((Word.tensor circle (.tensor circle circle)).flatten L))))
    (LayerReading.matches_assocCounit circle circle circle L)
  have h₃ := LayerReading.matches_compAssoc (R := loopReading.{w, v, u₁, u} D h)
    (.assocInv circle circle circle) (.assoc circle circle circle) X L
  have hα : (loopReading.{w, v, u₁, u} D h).Matches (f := Y)
      (g := .comp (.assoc circle circle circle) X) D.assoc.hom L (assocHead D L).hom :=
    matches_assocHead D h L
  have h₄ := LayerReading.Matches.inv (R := loopReading.{w, v, u₁, u} D h) (f := Y)
    (g := .comp (.assoc circle circle circle) X) (η := D.assoc) (l := L) (m := assocHead D L) hα
  have hl := (h₁.trans (h₂.hcomp (LayerReading.Matches.refl (R := loopReading D h) X L))).trans
    (h₃.trans ((LayerReading.Matches.refl (R := loopReading D h) (.assocInv circle circle circle)
      L).hcomp h₄))
  refine (congrArg₂ (fun η m => (loopReading.{w, v, u₁, u} D h).Matches (f := X)
    (g := .comp (.assocInv circle circle circle) Y) η L m) ?_ ?_).mp hl
  · simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
      Category.comp_id, Category.assoc]
    rfl
  · simp only [Layers.evalAppend, eqToHom_refl, Iso.refl_inv, id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
      Category.assoc, Iso.symm_hom, Iso.symm_inv, Iso.inv_hom_id_assoc]
    have key : ∀ {a b : N.carrier} {P Q : a ⟶ b} (x : P ⟶ Q),
        (λ_ P).inv ≫ 𝟙 a ◁ x ≫ (λ_ Q).hom = x := by
      intros
      simp
    exact key _

/-- The comparisons of the second input with composites identify equal paths. -/
theorem matches_inputComp (L : List PUnit.{u + 1}) :
    (loopReading.{w, v, u₁, u} D h).Matches
      (f := .comp (secondInput (.comp (.of LoopHom.pair) loopPants)) loopPants)
      (g := .comp (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair)))
        (.comp (.tensor (.id circle) loopPants) loopPants))
      ((whiskerRightIso (whiskerLeftIso _
        (N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul) ≪≫ (α_ _ _ _).symm) D.mul ≪≫
        α_ _ _ _).hom) L (𝟙 _) := by
  obtain ⟨m, ⟨e, rfl⟩, hl⟩ :=
    isMatched_secondInputComp h (isLayerCongruence_identifyingMove.{w, v, u₁, u} D) L
  exact hl

/-- The left frame and the associator of composition identify equal paths. -/
theorem matches_inputFrame (L : List PUnit.{u + 1}) :
    (loopReading.{w, v, u₁, u} D h).Matches
      (f := .comp (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair)))
        (.comp (.assocInv circle circle circle) (.comp (.tensor loopPants (.id circle)) loopPants)))
      (g := .comp (.of (.gen .copants)) loopPants)
      ((whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _) D.mul ≪≫
        whiskerRightIso (MappingClass.leftFrameIso D h) D.mul).hom) L (𝟙 _) := by
  obtain ⟨m, ⟨e, rfl⟩, hl⟩ :=
    isMatched_secondInputFrame h (isLayerCongruence_identifyingMove.{w, v, u₁, u} D) L
  exact hl

/-- **The cell which puts a torus on a circle matches `ε†`.** -/
theorem matches_torusLoop (hD : D.IsRibbon) :
    (ribbonReading.{w, v, u₁, u} D h).Matches (f := .id circle)
      (g := .comp (.of GeneratorHom.copants) (.of .pants)) D.epsilonDagger [] (torusLoop D) := by
  have hA := (LayerReading.Matches.refl (R := loopReading.{w, v, u₁, u} D h)
    (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair))) []).hcomp
      (matches_assocBack h [])
  have hl := (matches_unitOpen h).trans ((matches_loopBehind h).trans
    ((matches_inputComp h []).trans (hA.trans (matches_inputFrame h []))))
  change (loopReading.{w, v, u₁, u} D h).Matches (f := .id circle)
    (g := .comp (.of (.gen .copants)) loopPants) D.epsilonDagger [] (torusLoop D)
  refine (congrArg₂ (fun η m => (loopReading.{w, v, u₁, u} D h).Matches (f := .id circle)
    (g := .comp (.of (.gen .copants)) loopPants) η [] m) ?_ ?_).mp hl
  · have hf : D.epsilonDagger = (D.epsilonDagger ≫
        (MappingClass.leftFrameIso D h).inv ▷ D.mul) ≫
          (MappingClass.leftFrameIso D h).hom ▷ D.mul := by simp
    conv_rhs => rw [hf, epsilonDagger_leftFrame D hD]
    simp only [id_whiskerRight, Category.id_comp]
    refine (whiskerLeft_iff _ _).1 ?_
    refine Eq.trans ?_ (openStages (𝟙 D.obj) _ _ _ _ (MappingClass.leftFrameIso D h))
    exact (Bicategory.whiskerLeft_comp _ _ _).trans
      (congrArg (fun z => _ ≫ z) (Bicategory.whiskerLeft_comp _ _ _))
  · simp only [id_whiskerRight, Category.id_comp]
    have key : ∀ {a b c : N.carrier} {p : a ⟶ b} {X Y : b ⟶ c} {S : a ⟶ c} (x : X ⟶ Y)
        (z : S ⟶ p ≫ X),
        z ≫ 𝟙 (p ≫ X) ≫ ((p ◁ (λ_ X).inv ≫ (α_ _ _ _).inv) ≫ (p ≫ 𝟙 b) ◁ x ≫
          ((α_ _ _ _).hom ≫ p ◁ (λ_ Y).hom)) ≫ 𝟙 (p ≫ Y) = z ≫ p ◁ x := by
      intros
      simp
    refine congrArg (fun z => (rightUnitHead D []).inv ≫ z) ?_
    exact key (assocHead D []).inv _

/-- A standard component is isomorphic to its path as a sentence of layers. -/
theorem closedPathIso_componentPath (g : ℕ) :
    (eqToIso (MappingClass.sentence_closedComponent.{w, v, u₁, u} D g).symm ≪≫
        closedPathIso h (closedComponentSentence g)).hom =
      eqToHom (congrArg (fun x => D.unit ≫ x ≫ D.counit)
          (layeredValue_handles.{w, v, u₁, u} (D := D) g).symm) ≫
        ((ribbonReading.{w, v, u₁, u} D h).closedCell
          (toLayered (closedComponentSentence g))).hom := by
  obtain ⟨e, h'⟩ := isEqNorm_handles.{w, v, u₁, u} (D := D) g
  have key : ∀ {a b c : N.carrier} (x : a ⟶ b) (y : b ⟶ c) {z z' : b ⟶ b} (i : z = z'),
      whiskerRightIso (Iso.refl x) (z ≫ y) ≪≫
          whiskerLeftIso x (whiskerRightIso (eqToIso i) y ≪≫ whiskerLeftIso z' (Iso.refl y)) =
        eqToIso (congrArg (fun w => x ≫ w ≫ y) i) := by
    rintro a b c x y z _ rfl
    ext
    simp
  have hn : N.normIso (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D)
      (closedComponentSentence.{u} g) =
        eqToIso (congrArg (fun w => D.unit ≫ w ≫ D.counit) e) :=
    (congrArg (fun z => _ ≪≫ whiskerLeftIso _ (whiskerRightIso z _ ≪≫ _)) h').trans
      (key D.unit D.counit e)
  have eqs : ∀ {W X Y Z T : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (p : W = X) (q : X = Y) (r : Y = Z) (z : Z ≅ T) (o : W = Z),
      (eqToIso p ≪≫ eqToIso q ≪≫ eqToIso r ≪≫ z).hom = eqToHom o ≫ z.hom := by
    rintro W X Y Z T rfl rfl rfl z o
    simp
  simp only [closedPathIso, hn]
  exact eqs _ _ _ _ _

variable (D) in
/-- A torus put in front of a row of handles. -/
def torusInsert (g : ℕ) :
    pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h (g + 1)) :=
  (λ_ _).inv ≫ torusLoop.{w, v, u₁, u} D ▷ _ ≫
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (torusPath.{w, v, u₁, u} D h) (handlesPath D h g)).inv

/-- A cell inserted in the middle of three paths, read along their concatenations. -/
theorem middleInsert {B : Type*} [Bicategory B] {o a : B} {P Q : o ⟶ o} {u' : o ⟶ a}
    {c : a ⟶ o} {R R' : a ⟶ o} {H H' : a ⟶ a} (A : P ≅ (u' ≫ 𝟙 a) ≫ R)
    (A₂ : Q ≅ (u' ≫ 𝟙 a) ≫ R') (B₁ : R ≅ H ≫ c ≫ 𝟙 o) (B₂ : R' ≅ H' ≫ c ≫ 𝟙 o) (z : H ⟶ H') :
    (A.hom ≫ (u' ≫ 𝟙 a) ◁ (B₁.hom ≫ z ▷ (c ≫ 𝟙 o) ≫ B₂.inv) ≫ A₂.inv) ≫
        A₂.hom ≫ (ρ_ u').hom ▷ R' ≫ u' ◁ (B₂.hom ≫ H' ◁ (ρ_ c).hom) =
      (A.hom ≫ (ρ_ u').hom ▷ R ≫ u' ◁ (B₁.hom ≫ H ◁ (ρ_ c).hom)) ≫ u' ◁ z ▷ c := by
  calc _ = A.hom ≫ ((u' ≫ 𝟙 a) ◁ (B₁.hom ≫ z ▷ (c ≫ 𝟙 o) ≫ B₂.inv) ≫
        (ρ_ u').hom ▷ R') ≫ u' ◁ (B₂.hom ≫ H' ◁ (ρ_ c).hom) := by simp
    _ = A.hom ≫ (ρ_ u').hom ▷ R ≫ u' ◁ (B₁.hom ≫ z ▷ (c ≫ 𝟙 o) ≫ (B₂.inv ≫ B₂.hom) ≫
        H' ◁ (ρ_ c).hom) := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A matched cell in front of a sentence is matched by it in front of the path. -/
theorem matches_whiskerRight {x y z : Word PUnit.{u + 1}} {f f' : Sentence GeneratorHom x y}
    (k : Sentence GeneratorHom y z)
    {η : (interpretation D).evalHom f ⟶ (interpretation D).evalHom f'}
    {m : pathValue D ((ribbonReading.{w, v, u₁, u} D h).layers f []) ⟶
      pathValue D ((ribbonReading.{w, v, u₁, u} D h).layers f' [])}
    (hl : (ribbonReading.{w, v, u₁, u} D h).Matches η [] m) :
    (ribbonReading.{w, v, u₁, u} D h).Matches (f := .comp f k) (g := .comp f' k)
      (η ▷ (interpretation D).evalHom k) []
      ((Layers.evalAppend (letterValue D) (fun g => layerValue D g) _ _).hom ≫ m ▷ _ ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g) _ _).inv) := by
  simpa using hl.hcomp (LayerReading.Matches.refl k [])

/-- A cell between rows of handles which is matched acts on components by the matching cell. -/
theorem componentPathIso_of_matches {a b : ℕ}
    {η : (interpretation D).evalHom (toLayered (handles.{u} a)) ⟶
      (interpretation D).evalHom (toLayered (handles.{u} b))}
    (x : MappingClass.tower D a ⟶ MappingClass.tower D b)
    (hx : η ≫ eqToHom (layeredValue_handles.{w, v, u₁, u} (D := D) b) =
      eqToHom (layeredValue_handles.{w, v, u₁, u} (D := D) a) ≫ x)
    {z : pathValue D (handlesPath.{w, v, u₁, u} D h a) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h b)}
    (hz : (ribbonReading.{w, v, u₁, u} D h).Matches η [] z) :
    D.unit ◁ x ▷ D.counit ≫ (componentPathIso.{w, v, u₁, u} D h b).hom =
      (componentPathIso.{w, v, u₁, u} D h a).hom ≫
        layerValue D (.cup ([] : List PUnit.{u + 1})) ◁ z ▷ layerValue D (.cap []) := by
  have hM := (LayerReading.Matches.refl (R := ribbonReading.{w, v, u₁, u} D h)
    (.of GeneratorHom.cup) []).hcomp (matches_whiskerRight h (.of .cap) hz)
  have hC := LayerReading.Matches.closedCell hM
  simp only [id_whiskerRight, Category.id_comp] at hC
  have pre : ∀ {A B : D.obj ⟶ D.obj} (ea : A = MappingClass.tower D a)
      (eb : B = MappingClass.tower D b) (η : A ⟶ B), η ≫ eqToHom eb = eqToHom ea ≫ x →
      D.unit ◁ x ▷ D.counit ≫ eqToHom (congrArg (fun y => D.unit ≫ y ≫ D.counit) eb.symm) =
        eqToHom (congrArg (fun y => D.unit ≫ y ≫ D.counit) ea.symm) ≫
          D.unit ◁ (η ▷ D.counit) := by
    rintro A B rfl rfl η hη
    obtain rfl : η = x := by simpa using hη
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have glue : ∀ {S S' X X' P P' U U' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {γ : S ⟶ S'} {p : S ⟶ X} {p' : S' ⟶ X'} {θ : X ⟶ X'} {c : X ⟶ P} {c' : X' ⟶ P'}
      {m : P ⟶ P'} {t : P ⟶ U} {t' : P' ⟶ U'} {z : U ⟶ U'},
      γ ≫ p' = p ≫ θ → θ ≫ c' = c ≫ m → m ≫ t' = t ≫ z →
      γ ≫ (p' ≫ c') ≫ t' = ((p ≫ c) ≫ t) ≫ z := by
    intro S S' X X' P P' U U' γ p p' θ c c' m t t' z e₁ e₂ e₃
    simp [reassoc_of% e₁, reassoc_of% e₂, e₃]
  have eC : ∀ n, (componentPathIso.{w, v, u₁, u} D h n).hom =
      (eqToIso (MappingClass.sentence_closedComponent.{w, v, u₁, u} D n).symm ≪≫
          closedPathIso h (closedComponentSentence n)).hom ≫
        (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
            (.cons (.of (.cup [])) (.nil [letter]))
            ((handlesPath D h n).append (.cons (.of (.cap [])) (.nil [])))).hom ≫
          (ρ_ (layerValue D (.cup ([] : List PUnit.{u + 1})))).hom ▷ _ ≫
          layerValue D (.cup ([] : List PUnit.{u + 1})) ◁
            ((Layers.evalAppend (letterValue D) (fun f => layerValue D f)
                (handlesPath D h n) (.cons (.of (.cap [])) (.nil []))).hom ≫
              pathValue D (handlesPath D h n) ◁ (ρ_ (layerValue D (.cap []))).hom) :=
    fun n => rfl
  rw [eC, eC, closedPathIso_componentPath, closedPathIso_componentPath]
  refine glue (pre (layeredValue_handles.{w, v, u₁, u} (D := D) a)
    (layeredValue_handles.{w, v, u₁, u} (D := D) b) η hx) hC ?_
  exact (middleInsert _ _ _ _ _).trans rfl

/-- **A handle inserted at the start of a component** puts a torus in front of its path. -/
theorem componentPathIso_genus (hD : D.IsRibbon) (g : ℕ) :
    StandardHandle.genus D g ≫ (componentPathIso.{w, v, u₁, u} D h (g + 1)).hom =
      (componentPathIso.{w, v, u₁, u} D h g).hom ≫
        layerValue D (.cup ([] : List PUnit.{u + 1})) ◁
          torusInsert.{w, v, u₁, u} D h g ▷ layerValue D (.cap []) := by
  let H := toLayered (handles.{u} g)
  have hH := LayerReading.Matches.inv (R := ribbonReading.{w, v, u₁, u} D h)
    (f := .comp (.id circle) H) (g := H) (η := λ_ _) (l := [])
    (m := Iso.refl (pathValue D ((ribbonReading.{w, v, u₁, u} D h).layers H [])))
    (LayerReading.matches_idComp H [])
  have hz := hH.trans (matches_whiskerRight h H (matches_torusLoop h hD))
  have push : ∀ {A : D.obj ⟶ D.obj} (e : A = MappingClass.tower D g)
      (e' : MappingClass.torus D ≫ A = MappingClass.tower D (g + 1)),
      ((λ_ A).inv ≫ D.epsilonDagger ▷ A) ≫ eqToHom e' =
        eqToHom e ≫ (λ_ (MappingClass.tower D g)).inv ≫
          D.epsilonDagger ▷ MappingClass.tower D g := by
    rintro A rfl e'
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact (componentPathIso_of_matches h (a := g) (b := g + 1)
    ((λ_ (MappingClass.tower D g)).inv ≫ D.epsilonDagger ▷ MappingClass.tower D g)
    (push (layeredValue_handles.{w, v, u₁, u} (D := D) g)
      (layeredValue_handles.{w, v, u₁, u} (D := D) (g + 1))) hz).trans
    (congrArg (fun z => _ ≫ _ ◁ z ▷ _) (Category.id_comp _))

variable (D) in
/-- The associator, a loop closed at the cup of the second input and the unit closed. -/
def torusLoopClose : pathValue D pairPantsPath.{u} ⟶ pathValue D (.nil [letter.{u}]) :=
  (Layer.cons letter (.of (RibbonLayer.pair []))).eval (letterValue D) (fun g => layerValue D g) ◁
      (assocHead D []).hom ≫
    ((Layers.evalAppend (letterValue D) (fun g => layerValue D g)
        ((Layers.cons (.of (.pair [])) (.cons (.of (.pants [])) (.nil [letter]))).lift letter)
        (.cons (.of (.pants [])) (.nil _))).hom ≫
      liftOneCell letter (loopCloseHead D []) ▷ _ ≫
      (Layers.evalAppend (letterValue D) (fun g => layerValue D g)
        ((Layers.cons (.of (.cup [])) (.nil [letter])).lift letter)
        (.cons (.of (.pants [])) (.nil _))).inv) ≫
    (rightUnitHead D []).hom

/-- The loop closed at the cup of the second input. -/
theorem matches_loopCloseBehind :
    (loopReading.{w, v, u₁, u} D h).Matches
      (f := .comp (secondInput (.comp (.of LoopHom.pair) loopPants)) loopPants) (g := loopStage₁)
      (((Sentence.rightUnitor circle : Sentence LoopHom _ _).eval (letterValue D)
        (fun z => loopValue D z) ◁ Canon.SymmetricMonoidalBicategoryData.tensorHom₂
          (𝟙 (𝟙 D.obj)) (loopAtCupClose D)) ▷ D.mul) []
      ((Layers.evalAppend (letterValue D) (fun g => layerValue D g)
          ((Layers.cons (.of (.pair [])) (.cons (.of (.pants [])) (.nil [letter]))).lift letter)
          (.cons (.of (.pants [])) (.nil _))).hom ≫
        liftOneCell letter (loopCloseHead D []) ▷ _ ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g)
          ((Layers.cons (.of (.cup [])) (.nil [letter])).lift letter)
          (.cons (.of (.pants [])) (.nil _))).inv) := by
  have hl := (((LayerReading.Matches.refl (R := loopReading.{w, v, u₁, u} D h)
      (.rightUnitor circle) []).hcomp
    ((LayerReading.Matches.refl (R := loopReading D h) (.id circle) _).tensor
      (matches_loopCloseHead h []))).hcomp
      (LayerReading.Matches.refl (R := loopReading D h) loopPants []))
  dsimp only [LayerReading.Matches] at hl ⊢
  simp only [id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id]
    at hl
  refine (congrArg₂ (fun e z => Canon.BicatSquare.IsNatural _ _ e z) rfl ?_).mp hl
  have key : ∀ {a b c : N.carrier} {P P' : a ⟶ b} {q : b ⟶ c} {X Y : a ⟶ c} (m : P ⟶ P')
      (A : X ⟶ P ≫ q) (B : P' ≫ q ⟶ Y),
      A ≫ ((λ_ P).inv ≫ 𝟙 a ◁ ((λ_ P).inv ≫ 𝟙 a ◁ m ≫ (λ_ P').hom) ≫ (λ_ P').hom) ▷ q ≫ B =
        A ≫ m ▷ q ≫ B := by
    intros
    simp
  exact key (liftOneCell letter (loopCloseHead D [])) _ _

/-- **The cell which takes a torus off a circle matches `ε`.** -/
theorem matches_torusLoopClose (hD : D.IsRibbon) :
    (ribbonReading.{w, v, u₁, u} D h).Matches
      (f := .comp (.of GeneratorHom.copants) (.of .pants)) (g := .id circle) D.epsilon []
      (torusLoopClose D) := by
  have hC := LayerReading.Matches.inv (R := loopReading.{w, v, u₁, u} D h) (l := [])
    (f := .comp (secondInput (.comp (.of LoopHom.pair) loopPants)) loopPants)
    (g := .comp (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair)))
        (.comp (.tensor (.id circle) loopPants) loopPants))
    (η := whiskerRightIso (whiskerLeftIso _
      (N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul) ≪≫ (α_ _ _ _).symm) D.mul ≪≫
      α_ _ _ _) (m := Iso.refl _) (matches_inputComp h [])
  have hF := LayerReading.Matches.inv (R := loopReading.{w, v, u₁, u} D h) (l := [])
    (f := .comp (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair)))
        (.comp (.assocInv circle circle circle) (.comp (.tensor loopPants (.id circle)) loopPants)))
    (g := .comp (.of (.gen .copants)) loopPants)
    (η := whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (α_ _ _ _) D.mul ≪≫
        whiskerRightIso (MappingClass.leftFrameIso D h) D.mul)
    (m := Iso.refl _) (matches_inputFrame h [])
  have hU := LayerReading.Matches.inv (R := loopReading.{w, v, u₁, u} D h) (l := [])
    (f := .id circle) (g := loopStage₁) (η := (unitSection D).symm)
    (m := (rightUnitHead D []).symm) (matches_unitOpen h)
  have hA := (LayerReading.Matches.refl (R := loopReading.{w, v, u₁, u} D h)
    (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair))) []).hcomp
      (LayerReading.Matches.inv (R := loopReading.{w, v, u₁, u} D h) (l := [])
        (f := .comp (.tensor (.id circle) loopPants) loopPants)
        (g := .comp (.assocInv circle circle circle)
          (.comp (.tensor loopPants (.id circle)) loopPants))
        (η := Pseudomonoid.assocInv D.mul D.assoc) (m := (assocHead D []).symm)
        (matches_assocBack h []))
  have hl := hF.trans (hA.trans (hC.trans ((matches_loopCloseBehind h).trans hU)))
  change (loopReading.{w, v, u₁, u} D h).Matches (f := .comp (.of (.gen .copants)) loopPants)
    (g := .id circle) D.epsilon [] (torusLoopClose D)
  refine (congrArg₂ (fun η m => (loopReading.{w, v, u₁, u} D h).Matches
    (f := .comp (.of (.gen .copants)) loopPants) (g := .id circle) η [] m) ?_ ?_).mp hl
  · have hf : D.epsilon = (MappingClass.leftFrameIso D h).inv ▷ D.mul ≫
        (MappingClass.leftFrameIso D h).hom ▷ D.mul ≫ D.epsilon := by simp
    conv_rhs => rw [hf, epsilon_leftFrame D hD]
    simp only [id_whiskerRight, Category.id_comp]
    refine (whiskerLeft_iff _ _).1 ?_
    refine Eq.trans ?_ (closeStages (𝟙 D.obj) _ _ _ _ (MappingClass.leftFrameIso D h))
    have key : ∀ {o a b : N.carrier} (u : o ⟶ a) {A₀ A₁ A₂ A₃ A₄ A₅ : a ⟶ b} (F : A₀ ⟶ A₁)
        (A : A₁ ⟶ A₂) (C : A₂ ⟶ A₃) (θ : A₃ ⟶ A₄) (U : A₄ ⟶ A₅),
        u ◁ (F ≫ A ≫ C ≫ θ ≫ U) = u ◁ ((F ≫ A) ≫ C) ≫ u ◁ θ ≫ u ◁ U := by
      intros
      simp
    exact key _ _ _ _ _ _
  · have key : ∀ {a b c : N.carrier} {p : a ⟶ b} {X Y : b ⟶ c} {S : a ⟶ c} (x : X ⟶ Y)
        (z : p ≫ Y ⟶ S),
        𝟙 (p ≫ X) ≫ ((p ◁ (λ_ X).inv ≫ (α_ _ _ _).inv) ≫
          (𝟙 (p ≫ 𝟙 b) ▷ X ≫ (p ≫ 𝟙 b) ◁ x) ≫ ((α_ _ _ _).hom ≫ p ◁ (λ_ Y).hom)) ≫
            𝟙 (p ≫ Y) ≫ z = p ◁ x ≫ z := by
      intros
      simp
    exact key (assocHead D []).hom _

variable (D) in
/-- The first torus of a row of handles taken off. -/
def torusRemove (g : ℕ) :
    pathValue D (handlesPath.{w, v, u₁, u} D h (g + 1)) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g) :=
  (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (torusPath.{w, v, u₁, u} D h) (handlesPath D h g)).hom ≫
    torusLoopClose.{w, v, u₁, u} D ▷ _ ≫ (λ_ _).hom

/-- **The first handle of a component removed** takes the first torus off its path. -/
theorem componentPathIso_lower (hD : D.IsRibbon) (g : ℕ) :
    StandardHandle.lower D g ≫ (componentPathIso.{w, v, u₁, u} D h g).hom =
      (componentPathIso.{w, v, u₁, u} D h (g + 1)).hom ≫
        layerValue D (.cup ([] : List PUnit.{u + 1})) ◁
          torusRemove.{w, v, u₁, u} D h g ▷ layerValue D (.cap []) := by
  let H := toLayered (handles.{u} g)
  have hz := (matches_whiskerRight h H (matches_torusLoopClose h hD)).trans
    (LayerReading.matches_idComp (R := ribbonReading.{w, v, u₁, u} D h) H [])
  have pull : ∀ {A : D.obj ⟶ D.obj} (e : A = MappingClass.tower D g)
      (e' : MappingClass.torus D ≫ A = MappingClass.tower D (g + 1)),
      (D.epsilon ▷ A ≫ (λ_ A).hom) ≫ eqToHom e =
        eqToHom e' ≫ D.epsilon ▷ MappingClass.tower D g ≫
          (λ_ (MappingClass.tower D g)).hom := by
    rintro A rfl e'
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine (componentPathIso_of_matches h (a := g + 1) (b := g)
    (D.epsilon ▷ MappingClass.tower D g ≫ (λ_ (MappingClass.tower D g)).hom)
    (pull (layeredValue_handles.{w, v, u₁, u} (D := D) g)
      (layeredValue_handles.{w, v, u₁, u} (D := D) (g + 1))) hz).trans
    (congrArg (fun z => _ ≫ _ ◁ z ▷ _) (Category.comp_id _))

end BordismPresentation.Push
