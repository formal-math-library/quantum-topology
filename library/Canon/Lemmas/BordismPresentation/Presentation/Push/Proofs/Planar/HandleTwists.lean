/-
The twists of a component as loops inserted in its path.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.HandleSentences
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ComponentCells

/-!
# The twists of a surface in its path

Along the reading of the standard component the twists of the tubes of a torus match twists in
the middle of that torus.  So in front of a state the twist of a right tube is the right end of
its pair.

## Main results

* `Push.componentFront_rightTube`: the image in front of a state.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorId tensorHom₂)
open Canon.SymmetricMonoidalComputad (Sentence LayerReading Word)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.RigidityLaw)

/-- A loop composed with an identity in front of a 1-cell is that loop. -/
theorem inLoop_whisker {B : Type*} [Bicategory B] {a b : B} (x : 𝟙 a ⟶ 𝟙 a) (f : a ⟶ b) :
    (λ_ f).inv ≫ (x ▷ f ≫ 𝟙 a ◁ 𝟙 f) ≫ (λ_ f).hom = inLoop x f := by
  simp [inLoop]

/-- An identity composed horizontally with a 2-cell whiskers it on the left. -/
theorem id_whiskerRight_comp {B : Type*} [Bicategory B] {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c}
    (θ : g ⟶ g') : 𝟙 f ▷ g ≫ f ◁ θ = f ◁ θ := by
  simp

/-- A 2-cell composed horizontally with an identity whiskers it on the right. -/
theorem whiskerRight_comp_id {B : Type*} [Bicategory B] {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f')
    (g : b ⟶ c) : η ▷ g ≫ f' ◁ 𝟙 g = η ▷ g := by
  simp

/-- Matching depends only on the two cells. -/
theorem matches_congr {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    {η η' : layeredValue D f ⟶ layeredValue D g} {l : List PUnit.{u + 1}}
    {m m' : pathValue D ((ribbonReading D h).layers f l) ⟶
      pathValue D ((ribbonReading D h).layers g l)}
    (hm : (ribbonReading D h).Matches η l m) (e : η = η') (e' : m = m') :
    (ribbonReading D h).Matches η' l m' := by
  subst e e'
  exact hm

/-- Inverses of matching cells match. -/
theorem matches_inv {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    (η : layeredValue D f ≅ layeredValue D g) {l : List PUnit.{u + 1}}
    (m : pathValue D ((ribbonReading D h).layers f l) ≅
      pathValue D ((ribbonReading D h).layers g l))
    (hm : (ribbonReading D h).Matches η.hom l m.hom) :
    (ribbonReading D h).Matches η.inv l m.inv :=
  LayerReading.Matches.inv hm

/-- A cell behind three layers, as a cell behind their path. -/
theorem evalAppend_three {L L' L'' M M' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    (f' : Layer RibbonLayer L' L'') (f'' : Layer RibbonLayer L'' M)
    {p : Layers RibbonLayer M M'} (m : pathValue D p ⟶ pathValue D p) :
    ((Layers.cons f (.cons f' (.cons f'' (.nil M)))).evalAppend (letterValue D)
        (fun g => layerValue D g) p).hom ≫
      pathValue D (Layers.cons f (.cons f' (.cons f'' (.nil M)))) ◁ m ≫
        ((Layers.cons f (.cons f' (.cons f'' (.nil M)))).evalAppend (letterValue D)
          (fun g => layerValue D g) p).inv =
      f.eval (letterValue D) (fun g => layerValue D g) ◁
        f'.eval (letterValue D) (fun g => layerValue D g) ◁
          f''.eval (letterValue D) (fun g => layerValue D g) ◁ m := by
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp only [Layers.eval, Layers.append]
  bicategory

/-- A loop between the second and the third layer, as a loop before the path from there on. -/
theorem evalAppend_middle {L L' L'' L''' M : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    (f' : Layer RibbonLayer L' L'') (f'' : Layer RibbonLayer L'' L''')
    (q : Layers RibbonLayer L''' M) (m : pathValue D (.nil L'') ⟶ pathValue D (.nil L'')) :
    let C : Layers RibbonLayer L L'' := .cons f (.cons f' (.nil L''))
    let P : Layers RibbonLayer L'' L''' := .cons f'' (.nil L''')
    ((Layers.evalAppend (letterValue D) (fun g => layerValue D g) (C.append P) q).hom ≫
        (((Layers.evalAppend (letterValue D) (fun g => layerValue D g) C P).hom ≫
            (𝟙 (pathValue D C) ▷ pathValue D P ≫ pathValue D C ◁ inLoop m (pathValue D P)) ≫
            (Layers.evalAppend (letterValue D) (fun g => layerValue D g) C P).inv) ▷ pathValue D q ≫
          pathValue D (C.append P) ◁ 𝟙 (pathValue D q)) ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g) (C.append P) q).inv) =
      f.eval (letterValue D) (fun g => layerValue D g) ◁
        f'.eval (letterValue D) (fun g => layerValue D g) ◁ behindCell (.cons f'' q) m := by
  dsimp only [inLoop, behindCell, pathValue, Layers.eval, Layers.append]
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp only [Layers.eval, Layers.append]
  bicategory

/-- A cell of the path of a row of handles matches an automorphism of the row of tori. -/
def MatchesRow (g : ℕ)
    (m : pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g))
    (a : Aut (tower D g)) : Prop :=
  ∃ η : layeredValue D (toLayered.{u} (handles g)) ⟶ layeredValue D (toLayered (handles g)),
    HEq η a.hom ∧ (ribbonReading D h).Matches η [] m

/-- A cell matched at the later tori is matched behind a first torus. -/
theorem MatchesRow.behindTorus {g : ℕ}
    {m : pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g)}
    {a : Aut (tower D g)} (ha : MatchesRow h g m a) :
    MatchesRow h (g + 1)
      (Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter (.of (.pair []))) ◁
        Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [letter])) ◁
          Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [])) ◁ m)
      (beforeHom (torus D) (tower D g) a) := by
  obtain ⟨η, hη, hm⟩ := ha
  let T := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ)
  refine ⟨layeredValue D T ◁ η, heq_whiskerLeft (torus D) (layeredValue_handles g) hη, ?_⟩
  have h₁ := (LayerReading.Matches.refl (R := ribbonReading D h) T []).hcomp hm
  refine matches_congr h h₁ ?_ ?_
  · exact id_whiskerRight_comp _ _
  · refine Eq.trans ?_ (evalAppend_three _ _ _ m)
    exact congrArg (fun z => _ ≫ z ≫ _) (id_whiskerRight_comp _ _)

/-- Cells of the two letters in the middle of a torus matching a loop of the two factors. -/
def MatchesPair (m : pathValue D (.nil [letter.{u}, letter]) ⟶ pathValue D (.nil [letter, letter]))
    (l : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))) : Prop :=
  (ribbonReading D h).Matches (f := .id (.tensor circle circle)) (g := .id (.tensor circle circle))
    l.hom [] m

/-- An identity of a tensor product conjugated is an identity. -/
theorem liftCell_id_eq {a b a' b' : N.carrier} {f : a ⟶ a'} {g : b ⟶ b'}
    {A : N.monoidal.tensorObj a b ⟶ N.monoidal.tensorObj a' b'}
    (e : A ≅ Canon.SymmetricMonoidalBicategoryData.tensorHom f g) :
    e.hom ≫ tensorHom₂ (𝟙 f) (𝟙 g) ≫ e.inv = 𝟙 A := by
  rw [Canon.HomFunctor.tensorHom₂_id, Category.id_comp, Iso.hom_inv_id]

/-- A twist of the second letter matches the twist of the second factor. -/
theorem matchesPair_liftTwist :
    MatchesPair.{w, v, u₁, u} h (liftOneCell (p := .nil [letter]) (q := .nil [letter]) letter
      (twistHead D []).hom) (factorAut D 1 D.twist) := by
  have h₁ := (matches_inv h (f := .tensor (.id circle) (.id circle))
      (g := .id (.tensor circle circle)) (tensorId D.obj D.obj) (Iso.refl _)
      (LayerReading.matches_tensorId (R := ribbonReading D h) circle circle [])).trans
    (((LayerReading.Matches.refl (.id circle) [letter]).tensor (matches_twistHead h [])).trans
      (LayerReading.matches_tensorId (R := ribbonReading D h) circle circle []))
  refine matches_congr h h₁ ?_ ?_
  · rfl
  · simp [Layers.evalAppend, Word.liftCell, unitors_equal, unitors_inv_equal]

/-- A loop of two letters in the middle of the first torus matches that loop in the torus. -/
theorem matchesRow_middle
    {m : pathValue D (.nil [letter.{u}, letter]) ⟶ pathValue D (.nil [letter, letter])}
    {l : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))} (hm : MatchesPair h m l) (g : ℕ) :
    MatchesRow h (g + 1) (torusTwistCell h m (g + 1) 1)
      (afterHom (torus D) (tower D g) (insertHom D.comul D.mul l)) := by
  let P : Sentence GeneratorHom.{u} (.tensor circle circle) circle := .of .pants
  let C : Sentence GeneratorHom.{u} circle (.tensor circle circle) := .of .copants
  let S := toLayered.{u} (handles g)
  refine ⟨(D.comul ◁ inLoop l.hom D.mul) ▷ layeredValue D S, ?_, ?_⟩
  · exact heq_whiskerRight_congr _ (layeredValue_handles g)
  · have h₁ := (matches_inv h (f := .comp (.id (.tensor circle circle)) P) (g := P)
      (λ_ (layeredValue D P)) (Iso.refl _)
      (LayerReading.matches_idComp (R := ribbonReading D h) P [])).trans
      ((hm.hcomp (LayerReading.Matches.refl P [])).trans
        (LayerReading.matches_idComp (R := ribbonReading D h) P []))
    have h₂ := ((LayerReading.Matches.refl C []).hcomp h₁).hcomp (LayerReading.Matches.refl S [])
    refine matches_congr h h₂ ?_ ?_
    · exact (whiskerRight_comp_id _ _).trans (congrArg (fun z => z ▷ layeredValue D S)
        ((id_whiskerRight_comp _ _).trans (congrArg (layeredValue D C ◁ ·) (inLoop_whisker _ _))))
    · refine Eq.trans ?_ (evalAppend_middle _ _ _ _ m)
      refine congrArg (fun z => _ ≫ ((_ ≫ (_ ≫ _ ◁ z) ≫ _) ▷ _ ≫ _) ≫ _) ?_
      exact (Category.id_comp _).trans ((Category.comp_id _).trans (inLoop_whisker _ _))

/-- A loop in the middle of a torus matches that loop in its torus. -/
theorem matchesRow_torusTwistCell
    {m : pathValue D (.nil [letter.{u}, letter]) ⟶ pathValue D (.nil [letter, letter])}
    {l : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))} (hm : MatchesPair h m l) :
    ∀ g k : ℕ, 1 ≤ k → k ≤ g →
      MatchesRow h g (torusTwistCell h m g k) (torusAt D g k (insertHom D.comul D.mul l))
  | g + 1, 1, _, _ => matchesRow_middle h hm g
  | g + 1, k + 2, _, hk =>
    (matchesRow_torusTwistCell hm g (k + 1) (by omega) (by omega)).behindTorus h
  | _, 0, hk, _ => absurd hk (Nat.not_succ_le_zero 0)
  | 0, k + 1, _, hk => absurd hk (Nat.not_succ_le_zero k)

/-- A matched cell of a row is carried to the closed path. -/
theorem MatchesRow.closed {g : ℕ}
    {m : pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g)}
    {a : Aut (tower D g)} (ha : MatchesRow h g m a) :
    eqToHom (sentence_closedComponent.{w, v, u₁, u} D g) ≫ (surfaceHom D g a).hom ≫
        eqToHom (sentence_closedComponent.{w, v, u₁, u} D g).symm ≫
          (closedPathIso h (closedComponentSentence g)).hom =
      (closedPathIso h (closedComponentSentence g)).hom ≫ componentCell h g m := by
  obtain ⟨η, hη, hm⟩ := ha
  let U : Sentence GeneratorHom.{u} .unit circle := .of .cup
  let E : Sentence GeneratorHom.{u} circle .unit := .of .cap
  have hc : (ribbonReading D h).Matches (f := .comp U (.comp (toLayered (handles g)) E))
      (g := .comp U (.comp (toLayered (handles g)) E))
      (layeredValue D U ◁ η ▷ layeredValue D E) [] (componentCell h g m) := by
    have h₁ := (LayerReading.Matches.refl (R := ribbonReading D h) U []).hcomp
      (hm.hcomp (LayerReading.Matches.refl E []))
    refine matches_congr h h₁ ?_ ?_
    · exact (id_whiskerRight_comp _ _).trans
        (congrArg (layeredValue D U ◁ ·) (whiskerRight_comp_id _ _))
    · refine ((congrArg (fun z => _ ≫ z ≫ _) (id_whiskerRight_comp _ _)).trans
        (evalAppend_single_whiskerLeft _ _)).trans ?_
      exact congrArg (Layer.eval _ _ _ ◁ ·)
        (congrArg (fun z => _ ≫ z ≫ _) (whiskerRight_comp_id _ _))
  obtain ⟨eN, hN⟩ : Classification.IsEqNorm (o := fun _ => D.obj)
      (val := @dataHom.{w, v, u₁, u} N D) (closedComponentSentence.{u} g) :=
    .comp (.comp ⟨rfl, rfl⟩ (isEqNorm_handles g)) ⟨rfl, rfl⟩
  have key : ∀ {a b : N.carrier} {A X Y S P : a ⟶ b} (i : A ≅ X) (eX : A = X) (eY : X = Y)
      (c : Y ≅ P) (eA : A = S) (η : Y ⟶ Y) (x : S ⟶ S) (m : P ⟶ P),
      i = eqToIso eX → HEq η x → η ≫ c.hom = c.hom ≫ m →
      eqToHom eA ≫ x ≫ eqToHom eA.symm ≫ (i ≪≫ eqToIso eY ≪≫ c).hom =
        (i ≪≫ eqToIso eY ≪≫ c).hom ≫ m := by
    intro a b A X Y S P i eX eY c eA η x m hi hx hm
    subst hi eX eY eA
    obtain rfl := eq_of_heq hx
    simpa using hm
  refine key _ eN _ _ _ _ _ _ hN ?_ hc.closedCell
  exact heq_whiskerLeft D.unit
    (congrArg (· ≫ D.counit) (layeredValue_handles g))
    (heq_whiskerRight (layeredValue_handles g) hη D.counit)

variable {h} (he : HasEndsLaws.{w, v, u₁, u} D) {q : ℕ}
  (hl : HasPlanarColourLaws D (q + 1)) (hf : HasFlipAbsorbed.{w, v, u₁, u} D q)
  (hu : HasUnitLaws D.mul D.unit (Forest.merge D.mul D.assoc (q + 1))
    (Forest.pass D.mul D.assoc D.braid (q + 1)) (Forest.absorb D.mul D.leftUnit (q + 1)) D.twist)
  (ps : List (Fin q × Fin q)) (g : ℕ) {k : ℕ}
include he hl hf hu

omit hf hu in
/-- **A right tube is the right end of its pair.** -/
theorem componentFront_rightTube (h₁ : 1 ≤ k) (hk : k ≤ g) :
    componentFront.{w, v, u₁, u} h q g ps
        (newestInterval D (newestEnds q g []) (2 * (g - k) + 1) (2 * (g - k) + 2)) =
      afterHom (surface D g) _ (surfaceHom D g (torusAt D g k (rightTube D))) := by
  rw [← unitPull_intervalTwist_ends hl g
    (show 2 * (g - k) + 1 ≤ 2 * (g - k) + 2 by omega) (show 2 * (g - k) + 2 ≤ 2 * g by omega)]
  exact componentFront_unitPull he (hasRowValue_rightTube he hl g k h₁ hk)
    ((matchesRow_torusTwistCell h (matchesPair_liftTwist h) g k h₁ hk).closed h)

end BordismPresentation.Push
