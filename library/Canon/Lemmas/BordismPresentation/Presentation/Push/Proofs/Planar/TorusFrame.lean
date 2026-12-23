/-
Automorphisms of a torus on a row of the newest colour and the pair of the torus.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.TubeLantern
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.HandleTwists
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TripleLantern
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowPairs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairLetter
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.FlipAbsorbed

/-!
# The frame of a torus at a row

A torus on the first letter of a row is the path of a pair behind that letter and two merges, so
it is a move from the row to the row followed by the pair.  Automorphisms of the torus are carried
to automorphisms of the row followed by the pair.  The tubes and the twists of the two circles
go to intervals of the ends of the pair and the letter.

## Main definitions

* `Push.torusMove`, `Push.torusFrame`: the move and the automorphisms carried along it.

## Main results

* `Push.torusFrame_sourceHom`, `Push.torusFrame_targetHom`: loops at the circles.
* `Push.torusFrame_source_twist`, `Push.torusFrame_target_twist`: the twists of the circles.
* `Push.torusFrame_rightTube`, `Push.torusFrame_leftTube`: the tubes.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest coevHead Layer Layers tensorHom tensorHom₂
  tensorId tensorIso tensorObj)
open Canon.SymmetricMonoidalComputad (Sentence LayerReading Word)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

section Abstract

variable {B : Type*} [Bicategory B] {a b c d : B}

/-- A square between identities carries a cell by carrying it behind and in front. -/
theorem carryHom_unitSquare {f P : a ⟶ b} (s : f ≫ 𝟙 b ≅ 𝟙 a ≫ P) {x : Aut f} {m : Aut P}
    (e : x.hom ▷ 𝟙 b ≫ s.hom = s.hom ≫ 𝟙 a ◁ m.hom) :
    carryHom ((ρ_ f).symm ≪≫ s ≪≫ λ_ P) x = m := by
  refine Iso.ext ?_
  have t : x.hom ▷ 𝟙 b ≫ s.hom ≫ (λ_ P).hom = s.hom ≫ (λ_ P).hom ≫ m.hom := by
    rw [reassoc_of% e, leftUnitor_naturality]
  simp only [whiskerRight_id, Category.assoc] at t
  simp [t]

/-- The associators of two 1-cells before a third, around a cell of the third. -/
theorem appendTwo_whiskerLeft (P : a ⟶ b) (Q : b ⟶ c) {R : c ⟶ d} (z : R ⟶ R) :
    (whiskerLeftIso P (whiskerLeftIso Q (λ_ R).symm ≪≫ (α_ Q (𝟙 c) R).symm) ≪≫
          (α_ P (Q ≫ 𝟙 c) R).symm).hom ≫
        (P ≫ Q ≫ 𝟙 c) ◁ z ≫
      (whiskerLeftIso P (whiskerLeftIso Q (λ_ R).symm ≪≫ (α_ Q (𝟙 c) R).symm) ≪≫
          (α_ P (Q ≫ 𝟙 c) R).symm).inv =
      P ◁ Q ◁ z := by
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Iso.symm_hom, Iso.symm_inv]
  bicategory

/-- A loop between the second and the third of three 1-cells, along isomorphisms of them. -/
theorem carryHom_threeLayers {P P' : a ⟶ b} {Q Q' : b ⟶ c} {R R' : c ⟶ d} (i : P ≅ P')
    (j : Q ≅ Q') (k : R ≅ R') (η : 𝟙 c ⟶ 𝟙 c) {x : Aut (P ≫ Q ≫ R ≫ 𝟙 d)} {y : Aut R'}
    (hx : x.hom = P ◁ Q ◁ inLoop η (R ≫ 𝟙 d)) (hy : y.hom = inLoop η R') :
    carryHom (whiskerRightIso i _ ≪≫ whiskerLeftIso _ (whiskerRightIso j _ ≪≫
        whiskerLeftIso _ (whiskerRightIso k _ ≪≫ ρ_ _))) x =
      beforeHom P' _ (beforeHom Q' R' y) := by
  have hn := inLoop_natural η (whiskerRightIso k (𝟙 d) ≪≫ ρ_ R').hom
  have e : x = beforeHom P _ (beforeHom Q _ (carryHom (whiskerRightIso k (𝟙 d) ≪≫ ρ_ R').symm
      y)) := by
    refine Iso.ext ?_
    rw [hx]
    simp only [beforeHom_hom, carryHom_hom, Iso.symm_inv, Iso.symm_hom, hy]
    rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e, carryHom_trans, carryHom_whiskerRight_beforeHom, carryHom_whiskerLeft_beforeHom,
    carryHom_trans, carryHom_whiskerRight_beforeHom, carryHom_whiskerLeft_beforeHom]
  exact congrArg _ (congrArg _ (carryHom_symm_carryHom
    (whiskerRightIso k (𝟙 d) ≪≫ ρ_ R').symm y))

/-- A loop at the target, carried along an isomorphism. -/
theorem carryHom_outLoop {f g : a ⟶ b} (i : f ≅ g) (x : Aut f) (l : 𝟙 b ⟶ 𝟙 b)
    (hx : x.hom = outLoop f l) : (carryHom i x).hom = outLoop g l := by
  rw [carryHom_hom, hx, outLoop_natural, Iso.inv_hom_id_assoc]

/-- A loop at the source, carried along an isomorphism. -/
theorem carryHom_inLoop {f g : a ⟶ b} (i : f ≅ g) (x : Aut f) (l : 𝟙 a ⟶ 𝟙 a)
    (hx : x.hom = inLoop l f) : (carryHom i x).hom = inLoop l g := by
  rw [carryHom_hom, hx, inLoop_natural, Iso.inv_hom_id_assoc]

/-- The move which changes nothing is neutral before a move. -/
theorem agrees_refl_comp {Y Y' X : B} {f : Y ⟶ X} {f' : Y' ⟶ X} (μ : Move f f') :
    Move.Agrees ((Move.refl f).comp μ) μ :=
  ⟨ρ_ _, by ext; simp [Move.comp, Move.refl]⟩

end Abstract

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (q : ℕ)

/-- The path of a torus on the first of some letters. -/
abbrev torusPathAt (L : List PUnit.{u + 1}) : Layers RibbonLayer (letter :: L) (letter :: L) :=
  .cons (.cons letter (.of (.pair L))) (.cons (.of (.pants (letter :: L)))
    (.cons (.of (.pants L)) (.nil _)))

/-- The sentence of a torus. -/
abbrev torusSentence : Sentence GeneratorHom.{u} circle circle :=
  toLayered (RibbonGen₁.m.comp RibbonGen₁.Δ)

/-- A torus beside some letters is its path on the first of them. -/
def torusPathIso (h : D.RigidityLaw) (L : List PUnit.{u + 1}) :
    tensorHom (torus D) (𝟙 (nest (letterValue D) L)) ≅ pathValue D (torusPathAt L) :=
  (ρ_ _).symm ≪≫ (ribbonReading D h).square torusSentence L ≪≫ λ_ _

/-- A torus on the first letter of a row as a move: a pair behind that letter and two merges. -/
def torusMove (L : List PUnit.{u + 1}) :
    Move (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))
      (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L) ≫ newestPair (D := D) q) :=
  ((mergeMove D L).comp (mergeMove D (letter :: L))).comp (pairPast D q (pairFront D q L))

/-- The layers of a torus are the 1-cells of its move. -/
def torusLayersIso (L : List PUnit.{u + 1}) :
    pathValue D (torusPathAt L) ≅ (torusMove D q L).map :=
  whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L)) _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (pantsLayerIso D (letter :: L)) _ ≪≫
      whiskerLeftIso _ (whiskerRightIso (pantsLayerIso D L) _ ≪≫ ρ_ _))

/-- **Automorphisms of a torus on a row followed by the pair which the torus puts in.** -/
def torusFrame (h : D.RigidityLaw) (L : List PUnit.{u + 1}) :
    Aut (torus D) →*
      Aut (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L) ≫ newestPair (D := D) q) :=
  (torusMove D q L).mapHom.comp
    ((carryHom (torusPathIso D h L ≪≫ torusLayersIso D q L)).comp
      (besideHom (torus D) (nest (letterValue D) L)))

/-- A pair moved in front of a first letter. -/
def pairPastHead (L : List PUnit.{u + 1}) :
    Move (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: letter :: L))
      (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: letter :: L)) :=
  (flipMove D q (letter :: L)).comp (flipMove D q L).lift

variable {D q}

/-- A pair behind a letter is the pair in front of it, moved past it. -/
theorem agrees_pairPastFront (L : List PUnit.{u + 1}) :
    Move.Agrees (pairPast D q (pairFront D q L))
      ((pairPastHead D q L).comp (pairFront D q (letter :: L))) := by
  let σ := Forest.pass D.mul D.assoc D.braid (q + 1) 0 0
  let f := row D.mul D.unit (0 : Fin (q + 1)) L
  let E := ((Move.exchange f σ).lift (p := Forest.act D.mul (q + 1) 0)).comp
    (Move.exchange (cons (Forest.act D.mul (q + 1) 0) f) σ)
  have hp : Move.Agrees (E.comp (pairPast D q (pairFront D q L))) (pairFront D q (letter :: L)) :=
    agrees_pairPast (D.unit ≫ D.comul) (constNest 0 L) σ σ
  have hσ : ∀ {Y : N.carrier} (g : Y ⟶ Forest.slots D.obj (q + 1)),
      Move.Agrees ((Move.exchange g σ.flip).comp (Move.exchange g σ))
        (Move.refl (cons (Forest.act D.mul (q + 1) 0) (cons (Forest.act D.mul (q + 1) 0) g))) :=
    fun g => by
      have e := Move.agrees_exchange_flip (f := g) σ.flip
      rwa [Forest.Carries.flip_flip] at e
  have hE : Move.Agrees ((pairPastHead D q L).comp E)
      (Move.refl (cons (Forest.act D.mul (q + 1) 0) (cons (Forest.act D.mul (q + 1) 0)
        (cons (Forest.act D.mul (q + 1) 0) f)))) :=
    ((Move.agrees_assoc _ _ _).trans (Move.Agrees.comp_left _
      ((Move.agrees_assoc _ _ _).symm.trans (Move.Agrees.comp_right
        ((Move.agrees_lift_comp _ _).symm.trans ((hσ f).lift.trans (Move.agrees_lift_refl _)))
        _)))).trans ((Move.Agrees.comp_left _ (agrees_refl_comp _)).trans (hσ _))
  exact ((agrees_refl_comp _).symm.trans (hE.symm.comp_right _)).trans
    ((Move.agrees_assoc _ _ _).trans (Move.Agrees.comp_left _ hp))

variable (h : D.RigidityLaw)

/-- A cell of the path which matches an automorphism of the torus gives its frame. -/
theorem torusFrame_of_matches {L : List PUnit.{u + 1}} {τ : Aut (torus D)}
    {m : Aut (pathValue D (torusPathAt L))}
    (hm : (ribbonReading D h).Matches (f := torusSentence) (g := torusSentence) τ.hom L m.hom) :
    torusFrame D q h L τ = (torusMove D q L).mapHom (carryHom (torusLayersIso D q L) m) := by
  have e : carryHom (torusPathIso D h L) (besideHom (torus D) (nest (letterValue D) L) τ) = m :=
    carryHom_unitSquare _ hm
  rw [← e]
  exact congrArg (torusMove D q L).mapHom
    (carryHom_trans (torusPathIso D h L) (torusLayersIso D q L) _)

/-- A loop at the target of a torus is the loop of the letter, carried by the move. -/
theorem torusFrame_targetHom (L : List PUnit.{u + 1}) (x : Aut (𝟙 D.obj)) :
    torusFrame D q h L (targetHom (torus D) x) =
      (torusMove D q L).pull (letterLoop (Forest.act D.mul (q + 1) 0)
        (row D.mul D.unit (0 : Fin (q + 1)) L) x) := by
  refine Move.mapHom_outLoop _ _ _ (headLoop x.hom (nest (letterValue D) L)) ?_
    (letterLoop_hom _ _ x)
  exact carryHom_outLoop _ _ _ ((congrArg (tensorHom₂ · _) (targetHom_hom _ x)).trans
    (tensorHom₂_outLoop _ _ _))

/-- A loop at the source of a torus is the loop of the letter. -/
theorem torusFrame_sourceHom (L : List PUnit.{u + 1}) (x : Aut (𝟙 D.obj)) :
    torusFrame D q h L (sourceHom (torus D) x) =
      afterHom _ (newestPair (D := D) q) (letterLoop (Forest.act D.mul (q + 1) 0)
        (row D.mul D.unit (0 : Fin (q + 1)) L) x) := by
  refine Move.mapHom_inLoop _ _ _ (headLoop x.hom (nest (letterValue D) L)) ?_ ?_
  · exact carryHom_inLoop _ _ _ ((congrArg (tensorHom₂ · _) (sourceHom_hom _ x)).trans
      (tensorMap₂_inLoop_left _ _ _))
  · exact (congrArg (· ▷ newestPair (D := D) q) (letterLoop_hom _ _ x)).trans
      (inLoop_comp₁ _ _ _).symm

variable {h}

/-- **A loop of the two letters in the middle of a torus**, carried by its merge and the pair. -/
theorem torusFrame_insertHom {L : List PUnit.{u + 1}}
    {m' : pathValue D (.nil (letter :: letter :: L)) ≅ pathValue D (.nil (letter :: letter :: L))}
    {l : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))}
    (hm : (ribbonReading D h).Matches (f := .id (.tensor circle circle))
      (g := .id (.tensor circle circle)) l.hom L m'.hom)
    {y : Aut (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L))}
    (hy : y.hom = inLoop m'.hom (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L))) :
    torusFrame D q h L (insertHom D.comul D.mul l) =
      (pairPast D q (pairFront D q L)).pull ((mergeMove D (letter :: L)).pull y) := by
  let P : Sentence GeneratorHom.{u} (.tensor circle circle) circle := .of .pants
  let C : Sentence GeneratorHom.{u} circle (.tensor circle circle) := .of .copants
  let z := Layer.eval (letterValue D) (fun f => layerValue D f)
    (.of (.pants L) : Layer RibbonLayer.{u} (letter :: letter :: L) (letter :: L))
  let x : Aut (z ≫ 𝟙 _) := carryHom (λ_ _) (afterHom (𝟙 _) (z ≫ 𝟙 _) m')
  let M : Aut (pathValue D (torusPathAt L)) := beforeHom _ _ (beforeHom _ _ x)
  have h₁ := (matches_inv h (f := .comp (.id (.tensor circle circle)) P) (g := P)
      (λ_ (layeredValue D P)) (Iso.refl _)
      (LayerReading.matches_idComp (R := ribbonReading D h) P L)).trans
      ((hm.hcomp (LayerReading.Matches.refl P L)).trans
        (LayerReading.matches_idComp (R := ribbonReading D h) P L))
  have hM : (ribbonReading D h).Matches (f := torusSentence) (g := torusSentence)
      (insertHom D.comul D.mul l).hom L M.hom := by
    refine matches_congr h ((LayerReading.Matches.refl C L).hcomp h₁) ?_ ?_
    · exact (id_whiskerRight_comp _ _).trans
        (congrArg (layeredValue D C ◁ ·) (inLoop_whisker _ _))
    · refine Eq.trans ?_ (appendTwo_whiskerLeft _ _ _)
      refine congrArg (_ ≫ · ≫ _) ((id_whiskerRight_comp _ _).trans ?_)
      exact congrArg (_ ◁ ·)
        ((Category.id_comp _).trans ((Category.comp_id _).trans (inLoop_whisker _ _)))
  let y' : Aut (mergeMove D (q := q) L).map := carryHom (λ_ _) (afterHom (𝟙 _) _ m')
  rw [torusFrame_of_matches h hM]
  refine (congrArg _ (carryHom_threeLayers _ _ _ m'.hom (y := y') rfl rfl)).trans ?_
  refine (Move.mapHom_comp_second _ _ _).trans (congrArg _ ?_)
  refine (Move.mapHom_comp_second _ _ _).trans (congrArg _ ?_)
  exact Move.mapHom_inLoop _ y' y m'.hom rfl hy

variable (h) in
/-- A twist of the first of two letters among others matches the twist of the first factor. -/
theorem matches_factorTwist_first (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches (f := .id (.tensor circle circle))
      (g := .id (.tensor circle circle)) (factorAut D D.twist 1).hom L
      (twistHead D (letter :: L)).hom := by
  have h₁ := (matches_inv h (f := .tensor (.id circle) (.id circle))
      (g := .id (.tensor circle circle)) (tensorId D.obj D.obj) (Iso.refl _)
      (LayerReading.matches_tensorId (R := ribbonReading D h) circle circle L)).trans
    (((matches_twistHead h (letter :: L)).tensor (LayerReading.Matches.refl (.id circle) L)).trans
      (LayerReading.matches_tensorId (R := ribbonReading D h) circle circle L))
  refine matches_congr h h₁ ?_ ?_
  · rfl
  · simp [Layers.evalAppend, Word.liftCell, unitors_equal, unitors_inv_equal]
    exact (congrArg (_ ≫ ·) (liftCell_id_eq _)).trans (Category.comp_id _)

variable (h) in
/-- A twist of the second of two letters among others matches the twist of the second factor. -/
theorem matches_factorTwist_second (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches (f := .id (.tensor circle circle))
      (g := .id (.tensor circle circle)) (factorAut D 1 D.twist).hom L
      (liftOneCell (p := .nil (letter :: L)) (q := .nil (letter :: L)) letter
        (twistHead D L).hom) := by
  have h₁ := (matches_inv h (f := .tensor (.id circle) (.id circle))
      (g := .id (.tensor circle circle)) (tensorId D.obj D.obj) (Iso.refl _)
      (LayerReading.matches_tensorId (R := ribbonReading D h) circle circle L)).trans
    (((LayerReading.Matches.refl (.id circle) (letter :: L)).tensor (matches_twistHead h L)).trans
      (LayerReading.matches_tensorId (R := ribbonReading D h) circle circle L))
  refine matches_congr h h₁ ?_ ?_
  · rfl
  · simp [Layers.evalAppend, Word.liftCell, unitors_equal, unitors_inv_equal]

/-- The loop of a letter is the first interval. -/
theorem newestInterval_head (L : List PUnit.{u + 1}) :
    newestInterval D (q := q) (letter :: L) 0 1 =
      letterLoop (Forest.act D.mul (q + 1) 0) (row D.mul D.unit (0 : Fin (q + 1)) L)
        (D.twist : Aut (𝟙 D.obj)) :=
  headSegment_zero L (constNest 0 L)

/-- A loop of the second of two letters, as a cell of them. -/
theorem behindLetter_loop_hom (L : List PUnit.{u + 1}) :
    (behindLetter (Forest.act D.mul (q + 1) 0) _
        (newestInterval D (q := q) (letter :: L) 0 1)).hom =
      inLoop (liftOneCell (p := .nil (letter :: L)) (q := .nil (letter :: L)) letter
          (twistHead D L).hom) (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L)) := by
  have hl : (newestInterval D (q := q) (letter :: L) 0 1).hom =
      inLoop (twistHead D L).hom _ :=
    (congrArg Iso.hom (newestInterval_head L)).trans (letterLoop_hom _ _ _)
  refine (congrArg (· ▷ Forest.act D.mul (q + 1) 0)
    ((congrArg (tensorHom₂ (𝟙 (𝟙 D.obj)) ·) hl).trans
      (tensorMap₂_inLoop_right _ _ _))).trans ?_
  exact (inLoop_comp₁ _ _ _).symm

/-- The pair moved past the letter carries the last end to the middle one. -/
theorem pairPastHead_last (L : List PUnit.{u + 1}) :
    (pairPastHead D q L).pull (newestInterval D (letter :: letter :: letter :: L) 2 3) =
      newestInterval D (letter :: letter :: letter :: L) 1 2 := by
  let p := Forest.act D.mul (q + 1) 0
  let r := row D.mul D.unit (0 : Fin (q + 1)) L
  let σ := (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0).flip
  let z : Aut (cons p r) := newestInterval D (letter :: L) 0 1
  have e₁ : (flipMove D q (letter :: L)).pull
      (behindLetter p (cons p (cons p r)) (behindLetter p (cons p r) z)) =
        behindLetter p (cons p (cons p r)) (behindLetter p (cons p r) z) :=
    Move.pull_exchange_behind _ _
  have e₂ : (flipMove D q L).pull (behindLetter p (cons p r) z) =
      newestInterval D (letter :: letter :: L) 0 1 := by
    show (flipMove D q L).pull (behindLetter p (cons p r) (newestInterval D (letter :: L) 0 1)) = _
    rw [newestInterval_head, newestInterval_head]
    exact Move.pull_exchange_second _ _
  change (pairPastHead D q L).pull
      (behindLetter p (cons p (cons p r)) (behindLetter p (cons p r) z)) = _
  rw [pairPastHead, Move.pull_comp]
  refine (congrArg _ e₁).trans ?_
  refine (Move.pull_lift _ _).trans ?_
  exact congrArg (behindLetter p (cons p (cons p r))) e₂

variable (h) in
/-- **The right tube of a torus is the right end of its pair.** -/
theorem torusFrame_rightTube (L : List PUnit.{u + 1}) :
    torusFrame D q h L (rightTube D) =
      (pairFront D q (letter :: L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 1 2) := by
  let m' :
      pathValue D (.nil (letter :: letter :: L)) ≅ pathValue D (.nil (letter :: letter :: L)) :=
    (tensorId _ _).symm ≪≫ tensorIso (Iso.refl _) (twistHead D L) ≪≫ tensorId _ _
  refine (torusFrame_insertHom (m' := m') ?_
    (y := behindLetter _ _ (newestInterval D (letter :: L) 0 1)) ?_).trans ?_
  · exact matches_factorTwist_second h L
  · exact behindLetter_loop_hom L
  rw [(agrees_pairPastFront L).pull_eq, Move.pull_comp, ← pairPastHead_last]
  exact congrArg _ (congrArg _ (Move.pull_merge_behind _ _))

variable (h) in
/-- **The left tube of a torus is the left end with the letter, the right end skipped.** -/
theorem torusFrame_leftTube (L : List PUnit.{u + 1}) (hf : HasFlipAbsorbed.{w, v, u₁, u} D q) :
    torusFrame D q h L (leftTube D) =
      (pairFront D q (letter :: L)).pull ((flipMove D q L).lift.pull
        ((mergeMove D (letter :: L)).pull (newestInterval D (letter :: letter :: L) 0 1))) := by
  refine (torusFrame_insertHom (m' := twistHead D (letter :: L)) (matches_factorTwist_first h L)
    (y := newestInterval D (letter :: letter :: L) 0 1) (letterLoop_hom _ _ _)).trans ?_
  rw [(agrees_pairPastFront L).pull_eq, Move.pull_comp]
  refine congrArg _ ((Move.pull_comp _ _ _).trans (congrArg _ ?_))
  exact (Move.pull_comp _ _ _).symm.trans (congrFun (congrArg DFunLike.coe (hf _).pull_eq) _)

variable (h) in
/-- **A loop at the target of a torus is the interval of the pair and the letter.** -/
theorem torusFrame_target_twist (hl : HasPlanarColourLaws D (q + 1))
    (hf : HasFlipAbsorbed.{w, v, u₁, u} D q) (L : List PUnit.{u + 1}) :
    torusFrame D q h L (targetHom (torus D) (D.twist : Aut (𝟙 D.obj))) =
      (pairFront D q (letter :: L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 0 3) := by
  have hm := carriesFirst_merge (i := D.unit) (hl.self 0) L 0
  have hm' := carriesFirst_merge (i := D.unit) (hl.self 0) (letter :: L) 1
  have hp := CarriesFirst.comp (carriesFirst_exchange (hl.self 0) (hf (letter :: L)) 1)
    ((carriesFirst_exchange (hl.self 0) (hf L) 0).behind (hl.self 0))
  refine (torusFrame_targetHom h L _).trans ?_
  rw [torusMove, Move.pull_comp, (agrees_pairPastFront L).pull_eq, Move.pull_comp, Move.pull_comp,
    ← newestInterval_head]
  exact congrArg _ (((congrArg _ ((congrArg _ hm.pull).trans hm'.pull))).trans hp.pull)

variable (h) in
/-- **A loop at the source of a torus is the interval of the letter behind the pair.** -/
theorem torusFrame_source_twist (L : List PUnit.{u + 1}) :
    torusFrame D q h L (sourceHom (torus D) (D.twist : Aut (𝟙 D.obj))) =
      (pairFront D q (letter :: L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 2 3) := by
  refine (torusFrame_sourceHom h L _).trans ?_
  rw [← newestInterval_head]
  exact (pull_pairFront_behind _ _).symm

variable (h) in
/-- The left tube as intervals, where a pair skips its middle neighbour by intervals. -/
theorem torusFrame_leftTube_skip (L : List PUnit.{u + 1})
    (hf : HasFlipAbsorbed.{w, v, u₁, u} D q)
    (hs : (flipMove D q L).lift.pull
        ((mergeMove D (letter :: L)).pull (newestInterval D (letter :: letter :: L) 0 1)) =
      skipTwist D q (letter :: letter :: letter :: L) 0 3) :
    torusFrame D q h L (leftTube D) =
      (pairFront D q (letter :: L)).pull (skipTwist D q (letter :: letter :: letter :: L) 0 3) :=
  (torusFrame_leftTube h L hf).trans (congrArg _ hs)

end BordismPresentation.Push
