/-
The scan of a standard closed sentence is its bouquet.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet.Scan
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps

/-!
# The scan of a standard closed sentence

A closed sentence scans to a state without letters whose value is that of the sentence.  For a
standard sentence this state is the bouquet of its list and the isomorphism is that of the bouquet.

## Main definitions

* `Push.emptyState`, `Push.sentenceState`, `Push.sentenceIso`: the states of closed sentences.

## Main results

* `Push.pathCell_handles`: the scan of a row of handles in front of pairs.
* `Push.sentenceIso_closedStandard`: standard sentences scan to bouquets by their values.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers)
open Canon.SymmetricMonoidalComputad (LayerReading)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (h : D.RigidityLaw)

/-- The state without colours. -/
abbrev emptyState : State.{u} [] :=
  ⟨0, PUnit.unit, []⟩

/-- Its value is the identity. -/
def emptyIso : emptyState.{u}.value D ≅ 𝟙 N.monoidal.tensorUnit.unit :=
  λ_ _ ≪≫ λ_ _

/-- The state to which a closed sentence scans. -/
abbrev sentenceState (f : BinarySentence RibbonGen₁.{u} .unit .unit) : State.{u} [] :=
  scanPath ((ribbonReading D h).layers (toLayered f) []) emptyState

/-- The value of a closed sentence is the value of its state. -/
def sentenceIso (f : BinarySentence RibbonGen₁.{u} .unit .unit) :
    N.evalSentence (fun _ => D.obj) (dataHom D) f ≅ (sentenceState D h f).value D :=
  closedPathIso h f ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (emptyIso D).symm ≪≫
    pathCell D _ emptyState

variable {D}

/-- The cell of the scan of a concatenation, at a given state in between. -/
theorem pathCell_append_of_eq {L L' L'' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L')
    (r : Layers RibbonLayer L' L'') (t : State L'') {s : State L'} (e : scanPath r t = s)
    (e' : scanPath (p.append r) t = scanPath p s) :
    (pathCell D (p.append r) t).hom ≫ eqToHom (congrArg (fun z => State.value D z) e') =
      (p.evalAppend _ _ r).hom ▷ t.value D ≫ (α_ _ _ _).hom ≫
        pathValue D p ◁ ((pathCell D r t).hom ≫ eqToHom (congrArg (fun z => State.value D z) e)) ≫
          (pathCell D p s).hom := by
  subst e
  simp [pathCell_append p r t]

/-- Two effects which keep the colours and a pair, dropped in front of pairs. -/
theorem pairEffects_dropIso {A B : N.carrier} {q : ℕ} (ps : List (Fin q × Fin q)) (c d : Fin q)
    (P : A ⟶ B) (F : A ⟶ Forest.slots D.obj q) (G : B ⟶ Forest.slots D.obj q)
    (O : P ≫ G ≅ F ≫ (((Effects.nil.snoc .keep).snoc .keep).snoc (.pair c d)).hom D) :
    (α_ P G (tail D ps)).inv ≫ O.hom ▷ tail D ps ≫ (α_ _ _ _).hom ≫
        F ◁ ((((Effects.nil.snoc .keep).snoc .keep).snoc (.pair c d)).dropIso D ps).hom =
      (α_ P G (tail D ps)).inv ≫ (O ≪≫ whiskerLeftIso F
        (whiskerLeftIso (Forest.pairAct D.mul (D.unit ≫ D.comul) c d) (λ_ _ ≪≫ λ_ _) ≪≫
          ρ_ _)).hom ▷ tail D ps ≫ (α_ _ _ _).hom ≫ F ◁ (α_ _ _ _).inv := by
  revert O
  dsimp [Effects.dropIso, Effects.pairs, Effect.pairs, Effect.dropIso, Effects.hom,
    Effect.hom, tail]
  intro O
  dsimp [whiskerLeftIso, Iso.trans, Iso.symm]
  bicategory

set_option maxHeartbeats 800000 in
/-- The path of a torus in front of pairs puts the pair of its scan there. -/
theorem pathCell_torus (q : ℕ) (ps : List (Fin (q + 1) × Fin (q + 1))) :
    (pathCell D (torusPath.{w, v, u₁, u} D h) ⟨q + 1, newestLetter q, ps⟩).hom =
      (α_ _ _ _).inv ≫ (torusScan D h q).hom ▷ tail D ps ≫ (α_ _ _ _).hom ≫
        _ ◁ (α_ _ _ _).inv := by
  have e := eq_of_heq (Sigma.mk.inj
    (pathScan_state (D := D) (torusPath.{w, v, u₁, u} D h) (newestLetter q) ps)).2
  refine (congrArg Iso.hom e).trans ?_
  exact pairEffects_dropIso ps 0 0 _ _ _
    (pathOpenCell D (torusPath.{w, v, u₁, u} D h) (newestLetter q))

/-- One more torus in front of a row, scanned in front of pairs. -/
theorem handlesStep {B : Type*} [Bicategory B] {a c o : B} {PH P H : a ⟶ a} {F : a ⟶ c}
    {X Lg Pr RA : c ⟶ c} {E : c ⟶ o} (e : PH ≅ P ≫ H) (hS : H ≫ F ≅ F ≫ Lg)
    (tS : P ≫ F ≅ F ≫ X) (A : RA ≅ Lg ≫ Pr) :
    e.hom ▷ (F ≫ Pr ≫ E) ≫ (α_ P H _).hom ≫
        P ◁ ((α_ H F (Pr ≫ E)).inv ≫ hS.hom ▷ (Pr ≫ E) ≫ (α_ _ _ _).hom ≫
          F ◁ ((α_ Lg Pr E).inv ≫ A.inv ▷ E)) ≫
        (α_ P F (RA ≫ E)).inv ≫ tS.hom ▷ (RA ≫ E) ≫ (α_ _ _ _).hom ≫
          F ◁ (α_ X RA E).inv =
      (α_ PH F (Pr ≫ E)).inv ≫
        (whiskerRightIso e F ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P hS ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso tS Lg ≪≫ α_ _ _ _).hom ▷ (Pr ≫ E) ≫ (α_ _ _ _).hom ≫
        F ◁ ((α_ (X ≫ Lg) Pr E).inv ≫
          (whiskerLeftIso X A ≪≫ (α_ X Lg Pr).symm).inv ▷ E) := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  calc _ = 𝟙 _ ⊗≫ e.hom ▷ (F ≫ Pr ≫ E) ⊗≫ P ◁ hS.hom ▷ (Pr ≫ E) ⊗≫
        (((P ≫ F) ◁ ((α_ Lg Pr E).inv ≫ A.inv ▷ E)) ≫ tS.hom ▷ (RA ≫ E)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A row of handles in front of pairs puts the pairs of its scan there. -/
theorem pathCell_handles (q : ℕ) : ∀ (g : ℕ) (ps : List (Fin (q + 1) × Fin (q + 1))),
    (pathCell D (handlesPath.{w, v, u₁, u} D h g) ⟨q + 1, newestLetter q, ps⟩).hom ≫
        eqToHom (congrArg (fun z => State.value D z) (scanPath_handles D h q g ps)) =
      (α_ _ _ _).inv ≫ (handlesScan D h q g).hom ▷ tail D ps ≫ (α_ _ _ _).hom ≫
        _ ◁ ((α_ _ _ _).inv ≫ (pairsRunAppend D (loops q g) ps).inv ▷ _)
  | 0, ps => by
    have key : ∀ {a c o : N.carrier} (F : a ⟶ c) (Pr : c ⟶ c) (E : c ⟶ o),
        (λ_ (F ≫ Pr ≫ E)).hom ≫ 𝟙 _ =
          (α_ (𝟙 a) F (Pr ≫ E)).inv ≫ ((λ_ F).hom ≫ (ρ_ F).inv) ▷ (Pr ≫ E) ≫
            (α_ F (𝟙 c) (Pr ≫ E)).hom ≫
              F ◁ ((α_ (𝟙 c) Pr E).inv ≫ (λ_ Pr).hom ▷ E) := by
      intros
      bicategory
    exact key _ _ _
  | g + 1, ps => by
    refine (pathCell_append_of_eq (torusPath.{w, v, u₁, u} D h) (handlesPath D h g) _
      (scanPath_handles D h q g ps) (scanPath_handles D h q (g + 1) ps)).trans ?_
    rw [pathCell_handles q g ps]
    erw [pathCell_torus h q (loops q g ++ ps)]
    exact handlesStep (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (torusPath.{w, v, u₁, u} D h) (handlesPath D h g)) (handlesScan D h q g) (torusScan D h q)
      (pairsRunAppend D (loops q g) ps)

/-- A component scanned in front of what stands behind it. -/
theorem componentStep {B : Type*} [Bicategory B] {o w c c' : B} {S PP : o ⟶ o} {HC : w ⟶ o}
    {Cu : o ⟶ w} {H : w ⟶ w} {Ca : w ⟶ o} {A : o ⟶ c} {F : w ⟶ c'} {U : c ⟶ c'} {Kc : c' ⟶ c}
    {Lg Ps' RA : c' ⟶ c'} {Ps : c ⟶ c} {E : c ⟶ o} (j : S ≅ PP) (e₁ : PP ≅ (Cu ≫ 𝟙 w) ≫ HC)
    (e₂ : HC ≅ H ≫ Ca ≫ 𝟙 o) (cc : Ca ≫ A ≅ F ≫ Kc) (hS : H ≫ F ≅ F ≫ Lg)
    (uc : Cu ≫ F ≅ (A ≫ U) ≫ 𝟙 c') (cp : Kc ≫ Ps ≅ Ps' ≫ Kc) (R : RA ≅ Lg ≫ Ps') :
    (j.hom ≫ e₁.hom) ▷ (A ≫ Ps ≫ E) ≫ (α_ _ HC _).hom ≫
        (Cu ≫ 𝟙 w) ◁ (e₂.hom ▷ (A ≫ Ps ≫ E) ≫ (α_ H _ _).hom ≫
          H ◁ ((α_ Ca (𝟙 o) _).hom ≫ Ca ◁ (λ_ (A ≫ Ps ≫ E)).hom ≫
            (α_ Ca A (Ps ≫ E)).inv ≫ cc.hom ▷ (Ps ≫ E) ≫ (α_ _ _ _).hom ≫
              F ◁ ((α_ Kc Ps E).inv ≫ cp.hom ▷ E ≫ (α_ _ _ _).hom)) ≫
          (α_ H F (Ps' ≫ Kc ≫ E)).inv ≫ hS.hom ▷ (Ps' ≫ Kc ≫ E) ≫ (α_ _ _ _).hom ≫
            F ◁ ((α_ Lg Ps' (Kc ≫ E)).inv ≫ R.inv ▷ (Kc ≫ E))) ≫
        ((α_ Cu (𝟙 w) _).hom ≫ Cu ◁ (λ_ (F ≫ RA ≫ Kc ≫ E)).hom ≫
          (α_ Cu F _).inv ≫ uc.hom ▷ (RA ≫ Kc ≫ E) ≫ (α_ _ _ _).hom ≫
            (A ≫ U) ◁ (λ_ (RA ≫ Kc ≫ E)).hom) =
      (α_ A U (RA ≫ Kc ≫ E) ≪≫
        whiskerLeftIso A
          (whiskerLeftIso U (whiskerRightIso R _ ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso Lg ((α_ Ps' Kc E).symm ≪≫ whiskerRightIso cp.symm _ ≪≫ α_ _ _ _) ≪≫
              (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso
          (whiskerRightIso (j ≪≫ e₁ ≪≫ whiskerRightIso (ρ_ Cu) HC ≪≫
              whiskerLeftIso Cu (e₂ ≪≫ whiskerLeftIso H (ρ_ Ca))) A ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso Cu (α_ _ _ _ ≪≫ whiskerLeftIso H cc ≪≫
              (α_ _ _ _).symm ≪≫ whiskerRightIso hS Kc ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso (uc ≪≫ ρ_ _) (Lg ≫ Kc) ≪≫
            α_ _ _ _).symm (Ps ≫ E) ≪≫
        α_ _ _ _).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  calc _ = 𝟙 _ ⊗≫ (j.hom ≫ e₁.hom) ▷ (A ≫ Ps ≫ E) ⊗≫
        Cu ◁ e₂.hom ▷ (A ≫ Ps ≫ E) ⊗≫ Cu ◁ H ◁ cc.hom ▷ (Ps ≫ E) ⊗≫
        Cu ◁ (((H ≫ F) ◁ ((α_ Kc Ps E).inv ≫ cp.hom ▷ E ≫ (α_ _ _ _).hom)) ≫
          hS.hom ▷ (Ps' ≫ Kc ≫ E)) ⊗≫
        ((Cu ≫ F) ◁ ((α_ Lg Ps' (Kc ≫ E)).inv ≫ R.inv ▷ (Kc ≫ E)) ≫
          uc.hom ▷ (RA ≫ Kc ≫ E)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (j.hom ≫ e₁.hom) ▷ (A ≫ Ps ≫ E) ⊗≫
        Cu ◁ e₂.hom ▷ (A ≫ Ps ≫ E) ⊗≫ Cu ◁ H ◁ cc.hom ▷ (Ps ≫ E) ⊗≫
        Cu ◁ hS.hom ▷ (Kc ≫ Ps ≫ E) ⊗≫
        ((Cu ≫ F) ◁ (Lg ◁ cp.hom ▷ E) ≫ uc.hom ▷ (Lg ≫ (Ps' ≫ Kc) ≫ E)) ⊗≫
        ((A ≫ U) ≫ 𝟙 c') ◁ R.inv ▷ (Kc ≫ E) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The path of a standard component. -/
abbrev componentPath (g : ℕ) : Layers RibbonLayer ([] : List PUnit.{u + 1}) [] :=
  (ribbonReading D h).layers (toLayered (closedComponentSentence g)) []

/-- **A standard component scans to its surface** in front of any state without letters. -/
theorem componentState_scan (g : ℕ) (t : State.{u} []) :
    (closedPathIso h (closedComponentSentence g)).hom ▷ t.value D ≫
        (pathCell D (componentPath.{w, v, u₁, u} h g) t).hom ≫
          eqToHom (congrArg (fun z => State.value D z) (scanPath_closedComponent D h g t)) ≫
            (componentState D h g t).hom =
      eqToHom (MappingClass.sentence_closedComponent.{w, v, u₁, u} D g) ▷ t.value D := by
  obtain ⟨q, ⟨⟩, ps⟩ := t
  let t : State.{u} [] := ⟨q, PUnit.unit, ps⟩
  let ps' := ps.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ)
  let Cu : Layers RibbonLayer ([] : List PUnit.{u + 1}) [letter] := .cons (.of (.cup [])) (.nil _)
  let Ca : Layers RibbonLayer [letter] ([] : List PUnit.{u + 1}) := .cons (.of (.cap [])) (.nil _)
  let H := handlesPath.{w, v, u₁, u} D h g
  have e₂ : scanPath (H.append Ca) t =
      (⟨q + 1, newestLetter q, loops q g ++ ps'⟩ : State.{u} [letter]) :=
    (scanPath_append H Ca t).trans (scanPath_handles D h q g ps')
  have hm : ∀ {X : nest (letterValue D) [letter] ⟶ N.monoidal.tensorUnit.unit}
      {a b c : State.{u} [letter]} (e : a = b) (e' : b = c) (z : X ⟶ a.value D),
      z ≫ eqToHom (congrArg (fun z => State.value D z) (e.trans e')) =
        (z ≫ eqToHom (congrArg (fun z => State.value D z) e)) ≫
          eqToHom (congrArg (fun z => State.value D z) e') := by
    rintro X a b c rfl rfl z
    simp
  have h₁ := pathCell_append_of_eq (D := D) H Ca t
    (s := ⟨q + 1, newestLetter q, ps'⟩) rfl (scanPath_append H Ca t)
  have hgl : ∀ {X Y Y' : nest (letterValue D) [letter] ⟶ N.monoidal.tensorUnit.unit}
      {P : nest (letterValue D) [letter] ⟶ nest (letterValue D) [letter]}
      {W W' : nest (letterValue D) [letter] ⟶ N.monoidal.tensorUnit.unit}
      {X' : nest (letterValue D) [letter] ⟶ N.monoidal.tensorUnit.unit}
      (f : X ⟶ X') (f' : X' ⟶ P ≫ W) (z : W ⟶ W') (k : P ≫ W' ⟶ Y) (c : Y ⟶ Y')
      (R : P ≫ W' ⟶ Y'),
      k ≫ c = R → (f ≫ f' ≫ P ◁ (z ≫ 𝟙 W') ≫ k) ≫ c = f ≫ f' ≫ P ◁ z ≫ R := by
    rintro X Y Y' P W W' X' f f' z k c R rfl
    simp
  have h₂ := ((hm (scanPath_append H Ca t) (scanPath_handles D h q g ps')
    (pathCell D (H.append Ca) t).hom).trans ((congrArg (· ≫ _) h₁).trans
      (hgl _ _ _ _ _ _ (pathCell_handles h q g ps'))))
  have h₃ := pathCell_append_of_eq (D := D) Cu (H.append Ca) t e₂ (scanPath_closedComponent D h g t)
  have h₄ := h₃.trans (congrArg (fun z => _ ≫ _ ≫ pathValue D Cu ◁ z ≫ _) h₂)
  have key := componentStep (E := Forest.dropAll D.counit q)
      (eqToIso (MappingClass.sentence_closedComponent.{w, v, u₁, u} D g).symm
      ≪≫ closedPathIso h (closedComponentSentence g))
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f) Cu (H.append Ca))
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f) H Ca)
    (scanActCell D (.of (.cap [])) (PUnit.unit : NestColouring q []))
    (handlesScan D h q g) (scanActCell D (.of (.cup [])) (newestLetter q)) (capPairs D ps)
    (pairsRunAppend D (loops q g) ps')
  have fin : ∀ {X : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {S S' P Q : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {Y V : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (e : S = S') (a : S ≅ P) (k : P ≫ X ⟶ Y) (c : Y ⟶ V) (C : V ≅ S' ≫ X)
      (E₁ : P ⟶ Q) (R : Q ≫ X ⟶ V),
      k ≫ c = E₁ ▷ X ≫ R →
      ((eqToIso e.symm ≪≫ a).hom ≫ E₁) ▷ X ≫ R = C.inv →
      a.hom ▷ X ≫ k ≫ c ≫ C.hom = eqToHom e ▷ X := by
    rintro X S S' P Q Y V rfl a k c C E₁ R hk hr
    have h' : a.hom ▷ X ≫ E₁ ▷ X ≫ R = C.inv := by simpa using hr
    rw [reassoc_of% hk, reassoc_of% h']
    simp
  exact fin (MappingClass.sentence_closedComponent.{w, v, u₁, u} D g)
    (closedPathIso h (closedComponentSentence g))
    (pathCell D (componentPath.{w, v, u₁, u} h g) t).hom _
    (componentState D h g t)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f) Cu (H.append Ca)).hom _ h₄ key

/-- The path isomorphism of a composite is that of its factors. -/
theorem closedPathIso_comp (f g : BinarySentence RibbonGen₁.{u} .unit .unit) :
    closedPathIso h (f.comp g) =
      whiskerRightIso (closedPathIso h g) _ ≪≫ whiskerLeftIso _ (closedPathIso h f) ≪≫
        (Layers.evalAppend (letterValue D) (fun x => layerValue D x)
          ((ribbonReading D h).layers (toLayered g) [])
          ((ribbonReading D h).layers (toLayered f) [])).symm := by
  have key : ∀ {A A' B B' C C' P Q R : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (n₁ : A ≅ A') (n₂ : B ≅ B') (e₁ : A' = C) (e₂ : B' = C') (e : A' ≫ B' = C ≫ C')
      (c₁ : C ≅ P) (c₂ : C' ≅ Q) (k : P ≫ Q ≅ R),
      (whiskerRightIso n₁ B ≪≫ whiskerLeftIso A' n₂) ≪≫ eqToIso e ≪≫
          (whiskerRightIso c₁ C' ≪≫ whiskerLeftIso P c₂ ≪≫ k) =
        whiskerRightIso (n₁ ≪≫ eqToIso e₁ ≪≫ c₁) B ≪≫
          whiskerLeftIso P (n₂ ≪≫ eqToIso e₂ ≪≫ c₂) ≪≫ k := by
    intro A A' B B' C C' P Q R n₁ n₂ e₁ e₂ e c₁ c₂ k
    subst e₁ e₂
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso_refl,
      Iso.refl_hom, Category.id_comp, comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc]
    rw [whisker_exchange_assoc]
  refine (congrArg (fun z => _ ≪≫ _ ≪≫ z) ((ribbonReading D h).closedCell_comp
    (toLayered g) (toLayered f))).trans ?_
  exact key _ _ _ _ _ _ _ _

/-- One more component in front of a standard sentence, scanned. -/
theorem sentenceStep {B : Type*} [Bicategory B] {o : B} {X Y P Q PQ W W₀ Ve V V₀ Z S T : o ⟶ o}
    (a : X ≅ P) (b : Y ≅ Q) (app : PQ ≅ P ≫ Q) (ε : Ve ≅ 𝟙 o) (k : PQ ≫ Ve ⟶ Z)
    (cz : Z ⟶ W) (kr : Q ≫ Ve ⟶ V₀) (cr : V₀ ⟶ V) (kp : P ≫ V ⟶ W₀) (cp : W₀ ⟶ W)
    (CS : W ≅ S ≫ V) (Bi : V ≅ T) (eX : X = S) (eY : Y = T)
    (hk : k ≫ cz = app.hom ▷ Ve ≫ (α_ _ _ _).hom ≫ P ◁ (kr ≫ cr) ≫ kp ≫ cp)
    (hcomp : a.hom ▷ V ≫ kp ≫ cp ≫ CS.hom = eqToHom eX ▷ V)
    (ih : (b.hom ≫ (ρ_ Q).inv ≫ Q ◁ ε.inv ≫ kr) ≫ cr ≫ Bi.hom = eqToHom eY) :
    (((whiskerRightIso a Y ≪≫ whiskerLeftIso P b ≪≫ app.symm).hom) ≫ (ρ_ PQ).inv ≫
        PQ ◁ ε.inv ≫ k) ≫ cz ≫ CS.hom ≫ S ◁ Bi.hom =
      eqToHom (congrArg₂ (· ≫ ·) eX eY) := by
  subst eX eY
  have h₀ : PQ ◁ ε.inv ≫ app.hom ▷ Ve = app.hom ▷ 𝟙 o ≫ (P ≫ Q) ◁ ε.inv :=
    whisker_exchange _ _
  have h₁ : app.inv ≫ (ρ_ PQ).inv ≫ app.hom ▷ 𝟙 o = (ρ_ (P ≫ Q)).inv := by simp
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hk, reassoc_of% h₀, reassoc_of% h₁]
  simp only [eqToHom_refl, id_whiskerRight] at hcomp ih
  calc _ = 𝟙 _ ⊗≫ (a.hom ▷ Y ≫ P ◁ (b.hom ≫ (ρ_ Q).inv ≫ Q ◁ ε.inv ≫ kr ≫ cr)) ≫
        kp ≫ cp ≫ CS.hom ≫ X ◁ Bi.hom := by bicategory
    _ = 𝟙 _ ⊗≫ X ◁ (b.hom ≫ (ρ_ Q).inv ≫ Q ◁ ε.inv ≫ kr ≫ cr) ≫
        (a.hom ▷ V ≫ kp ≫ cp ≫ CS.hom) ≫ X ◁ Bi.hom := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ X ◁ ((b.hom ≫ (ρ_ Q).inv ≫ Q ◁ ε.inv ≫ kr) ≫ cr ≫ Bi.hom) := by
        rw [hcomp]; bicategory
    _ = _ := by rw [ih, eqToHom_refl]; bicategory

/-- **A standard closed sentence scans to its bouquet**, by the isomorphism of the bouquet. -/
theorem sentenceIso_closedStandard : ∀ hs : List ℕ,
    (sentenceIso.{w, v, u₁, 0} D h (closedStandard hs)).hom ≫
        eqToHom (congrArg (fun z => State.value D z) (scanPath_closedStandard D h hs)) ≫
          (bouquetIso D h hs).hom =
      eqToHom (StandardPiece.value_closedStandard D hs)
  | [] => by
    have e : closedPathIso.{w, v, u₁, 0} h (closedStandard []) = Iso.refl _ :=
      (congrArg (fun z => Iso.refl _ ≪≫ eqToIso _ ≪≫ z) (ribbonReading D h).closedCell_id).trans
        (Iso.ext ((Category.id_comp _).trans ((Category.comp_id _).trans rfl)))
    have key : ∀ {a : N.carrier},
        ((ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ (λ_ (𝟙 a ≫ 𝟙 a) ≪≫ λ_ (𝟙 a)).inv ≫ (λ_ _).hom) ≫
            ((λ_ (𝟙 a ≫ 𝟙 a)).hom ≫ (λ_ (𝟙 a)).hom) = 𝟙 (𝟙 a) := by
      intro a
      simp only [Iso.trans_inv]
      bicategory
    change ((closedPathIso h (closedStandard [])).hom ≫ (ρ_ _).inv ≫
      _ ◁ (emptyIso D).inv ≫ (λ_ _).hom) ≫ 𝟙 _ ≫ ((λ_ _).hom ≫ (λ_ _).hom) = 𝟙 _
    rw [e]
    exact (congrArg₂ (· ≫ ·) (Category.id_comp _) (Category.id_comp _)).trans key
  | g :: hs => by
    let p := componentPath.{w, v, u₁, 0} h g
    let r := (ribbonReading D h).layers (toLayered (closedStandard.{0} hs)) []
    let app := Layers.evalAppend (letterValue D) (fun x => layerValue D x) p r
    have ec := scanPath_closedComponent.{w, v, u₁, 0} D h g (bouquet hs)
    have ea : scanPath (p.append r) emptyState = scanPath p (bouquet hs) :=
      (scanPath_append p r emptyState).trans
        (congrArg (scanPath p) (scanPath_closedStandard D h hs))
    have hm : ∀ {X : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
        {a b c : State.{0} []} (e : a = b) (e' : b = c) (z : X ⟶ a.value D),
        z ≫ eqToHom (congrArg (fun z => State.value D z) (e.trans e')) =
          (z ≫ eqToHom (congrArg (fun z => State.value D z) e)) ≫
            eqToHom (congrArg (fun z => State.value D z) e') := by
      rintro X a b c rfl rfl z
      simp
    have hk : (pathCell D (p.append r) emptyState).hom ≫
          eqToHom (congrArg (fun z => State.value D z) (ea.trans ec)) =
        app.hom ▷ emptyState.{0}.value D ≫ (α_ _ _ _).hom ≫
          pathValue D p ◁ ((pathCell D r emptyState).hom ≫
            eqToHom (congrArg (fun z => State.value D z) (scanPath_closedStandard D h hs))) ≫
          ((pathCell D p (bouquet hs)).hom ≫
            eqToHom (congrArg (fun z => State.value D z) ec)) :=
      (hm ea ec (pathCell D (p.append r) emptyState).hom).trans
        ((congrArg (· ≫ eqToHom (congrArg (fun z => State.value D z) ec))
          (pathCell_append_of_eq (D := D) p r emptyState (scanPath_closedStandard D h hs) ea)).trans
            ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
              (congrArg _ (Category.assoc _ _ _))))))
    have hs₀ : closedPathIso.{w, v, u₁, 0} h (closedStandard (g :: hs)) = _ :=
      closedPathIso_comp h (closedStandard hs) (closedComponentSentence g)
    simp only [sentenceIso, hs₀]
    exact sentenceStep _ _ app (emptyIso D) _ _ _ _ _ _ _ _ _ _ hk
      (componentState_scan h g (bouquet hs)) (sentenceIso_closedStandard hs)

end BordismPresentation.Push
