/-
Normal forms of closed paragraphs from steps between states.
-/
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedForm
import Canon.Lemmas.BordismPresentation.Presentation.ClosedFaithful
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet.Comparison
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Tracked

/-!
# Pushes of closed paragraphs

A closed sentence scans to a state without letters, and when the steps have the ribbon moves the
value of a closed paragraph is a step between these states.  Every closed sentence has inverse
paragraphs to a standard one, whose state is a bouquet with the same value.  So if the steps
between bouquets are composites of some standard cells, these paragraphs carry every closed
paragraph to a composite of standard paragraphs.

## Main definitions

* `Push.IsComposite`: composites of standard cells.

## Main results

* `Push.exists_step`: closed paragraphs are steps.
* `Push.exists_pushes`: the normal forms and pushes.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The composites of a class of cells between standard closed composites. -/
inductive IsComposite
    (S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop) :
    ∀ {hs hs' : List ℕ}, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop
  /-- An identity. -/
  | id (hs : List ℕ) : IsComposite S₀ (𝟙 (StandardHandle.closed D hs))
  /-- One more cell. -/
  | append {hs hs' hs'' : List ℕ} {z : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'}
      {c : StandardHandle.closed D hs' ⟶ StandardHandle.closed D hs''} :
      IsComposite S₀ z → S₀ hs' hs'' c → IsComposite S₀ (z ≫ c)

variable {D} in
/-- Composites compose. -/
theorem IsComposite.comp {S₀ : ∀ hs hs' : List ℕ,
      (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop} {hs hs' hs'' : List ℕ}
    {y : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'}
    {z : StandardHandle.closed D hs' ⟶ StandardHandle.closed D hs''}
    (hy : IsComposite D S₀ y) (hz : IsComposite D S₀ z) : IsComposite D S₀ (y ≫ z) := by
  induction hz with
  | id => simpa using hy
  | append _ hc ih => simpa using ih.append hc

variable {D} {h : D.RigidityLaw}

/-- **Closed paragraphs are steps** once the tracked cells have the ribbon moves. -/
theorem exists_step (hQ : HasRibbonMoves (Tracked (Step.{w, v, u₁, u} D)) h)
    {f g : BinarySentence RibbonGen₁.{u} .unit .unit} (p : Paragraph RibbonGen₂.{u} f g) :
    ∃ z, Step D (sentenceState D h f) (sentenceState D h g) z ∧
      dataValue D p ≫ (sentenceIso D h g).hom = (sentenceIso D h f).hom ≫ z := by
  obtain ⟨m, hm, e⟩ := hQ.exists_closedPath p
  refine ⟨conjugateCell m emptyState, hm [] emptyState, ?_⟩
  have key : ∀ {X Y X' Y' S T : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (v : X ⟶ Y) (a : X ≅ X') (b : Y ≅ Y') (k : X' ⟶ Y') (i : X' ≅ S) (j : Y' ≅ T)
      (c : S ⟶ T), v ≫ b.hom = a.hom ≫ k → k ≫ j.hom = i.hom ≫ c →
      v ≫ (b ≪≫ j).hom = (a ≪≫ i).hom ≫ c := by
    intro X Y X' Y' S T v a b k i j c e e'
    simp [reassoc_of% e, e']
  have square : ∀ {X : N.carrier} {P Q : X ⟶ N.monoidal.tensorUnit.unit}
      {E : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {S T : X ⟶ N.monoidal.tensorUnit.unit} (m : P ⟶ Q) (i : E ≅ 𝟙 _) (α : P ≫ E ≅ S)
      (β : Q ≫ E ≅ T),
      m ≫ ((ρ_ Q).symm ≪≫ whiskerLeftIso Q i.symm ≪≫ β).hom =
        ((ρ_ P).symm ≪≫ whiskerLeftIso P i.symm ≪≫ α).hom ≫ α.inv ≫ m ▷ E ≫ β.hom := by
    intro X P Q E S T m i α β
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  exact key _ _ _ m _ _ _ e (square m (emptyIso D) _ _)

variable {κ : anomalyFreeModularPresentation.{0}.Model N}

/-- The value of a sentence in a model is its value for the data of the model. -/
theorem sentence_eq_value {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
    (f : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b) :
    κ.sentence f = StandardPiece.value (dataOfModel κ) f := by
  have e : @κ.hom = @dataHom _ (dataOfModel κ) := by
    funext a b x
    cases x <;> rfl
  show N.evalSentence κ.obj κ.hom f = _
  rw [e]
  rfl

open Generation in
/-- Composites of standard paragraphs compose. -/
theorem exists_append {S : ∀ hs hs' : List ℕ, Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs') → Prop}
    {hs hs' hs'' : List ℕ} {p : Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs')}
    {q : Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs') (closedStandard hs'')}
    (hp : IsStandardComposite S p) (hq : IsStandardComposite S q) :
    ∃ r, IsStandardComposite S r ∧ κ.paragraph r = κ.paragraph p ≫ κ.paragraph q := by
  induction hq with
  | idCell =>
    exact ⟨p, hp, (Category.comp_id _).symm.trans (congrArg _ (paragraph_idCell κ _).symm)⟩
  | @append hs₁ hs₂ q₁ c _ hc ih =>
    obtain ⟨r, hr, er⟩ := ih
    refine ⟨c.append r, .append hr hc, ?_⟩
    exact (N.evalParagraph_append κ.obj κ.hom κ.hom₂ c r).trans
      ((congrArg (· ≫ _) er).trans ((Category.assoc _ _ _).trans
        (congrArg _ (N.evalParagraph_append κ.obj κ.hom κ.hom₂ c q₁).symm)))

open Generation in
/-- **Normal forms and pushes**, from the ribbon moves and the steps between bouquets. -/
theorem exists_pushes {h : (dataOfModel κ).RigidityLaw}
    (hQ : HasRibbonMoves (Tracked (Step.{w, v, u₁, 0} (dataOfModel κ))) h)
    (S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed (dataOfModel κ) hs ⟶
      StandardHandle.closed (dataOfModel κ) hs') → Prop)
    (hstep : ∀ {hs hs' : List ℕ} (z : (bouquet.{0} hs).value (dataOfModel κ) ⟶
        (bouquet.{0} hs').value (dataOfModel κ)), Step (dataOfModel κ) _ _ z →
      IsComposite (dataOfModel κ) S₀
        ((bouquetIso (dataOfModel κ) h hs).inv ≫ z ≫ (bouquetIso (dataOfModel κ) h hs').hom))
    (S : ∀ hs hs' : List ℕ, Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs') → Prop)
    (hS : ∀ {hs hs' : List ℕ} {z}, S₀ hs hs' z →
      ∃ p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard hs)
          (closedStandard hs'),
        IsStandardComposite S p ∧ HEq (κ.paragraph p) z) :
    ∃ (hs : BinarySentence RibbonGen₁.{0} .unit .unit → List ℕ)
      (n : ∀ k, Paragraph anomalyFreeModularPresentation.{0}.gen₂ k (closedStandard (hs k)))
      (m : ∀ k, Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard (hs k)) k),
      (∀ k, κ.paragraph ((m k).append (n k)) = κ.paragraph (.idCell k)) ∧
      ∀ {k l : BinarySentence RibbonGen₁.{0} .unit .unit}
        (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k l),
        ∃ s, IsStandardComposite S s ∧
          κ.paragraph ((n l).append (p.append (m k))) = κ.paragraph s := by
  choose hs e he using fun k => exists_paragraphIsomorphic_closedStandard κ k
  choose n hn using fun k => (he k).1
  choose m hm using fun k => (he k).2
  let c : ∀ a : List ℕ,
      κ.sentence (closedStandard a) ≅ StandardHandle.closed (dataOfModel κ) a := fun a =>
    eqToIso ((sentence_eq_value _).trans (StandardPiece.value_closedStandard _ a))
  have hcast : ∀ {A A' B B' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (hA : A = A') (hB : B = B') {x : A ⟶ B} {y : A' ⟶ B'}, HEq x y →
      x = (eqToIso hA).hom ≫ y ≫ (eqToIso hB).inv := by
    intro A A' B B' hA hB x y e
    subst hA hB
    obtain rfl := eq_of_heq e
    simp
  have hjoin : ∀ {A B C A' B' C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (α : A ≅ A') (β : B ≅ B') (γ : C ≅ C') (x : A' ⟶ B') (y : B' ⟶ C') (X : A ⟶ B) (Y : B ⟶ C),
      X = α.hom ≫ x ≫ β.inv → Y = β.hom ≫ y ≫ γ.inv → X ≫ Y = α.hom ≫ (x ≫ y) ≫ γ.inv := by
    intro A B C A' B' C' α β γ x y X Y hX hY
    simp [hX, hY]
  have hcomp : ∀ {a b : List ℕ} {x : StandardHandle.closed (dataOfModel κ) a ⟶
      StandardHandle.closed (dataOfModel κ) b}, IsComposite (dataOfModel κ) S₀ x →
      ∃ s, IsStandardComposite S s ∧ κ.paragraph s = (c a).hom ≫ x ≫ (c b).inv := by
    intro a b x hx
    induction hx with
    | id =>
      exact ⟨_, .idCell _, (paragraph_idCell κ _).trans
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (c _).hom_inv_id).symm⟩
    | @append a' b x y _ hy ih =>
      obtain ⟨s, hs', es⟩ := ih
      obtain ⟨q, hq, eq⟩ := hS hy
      obtain ⟨r, hr, er⟩ := exists_append hs' hq
      exact ⟨r, hr, er.trans (hjoin (c a) (c a') (c b) x y _ _ es (hcast _ _ eq))⟩
  refine ⟨hs, n, m, fun k => ?_, fun {k l} p => ?_⟩
  · exact (N.evalParagraph_append κ.obj κ.hom κ.hom₂ (m k) (n k)).trans
      (((congrArg₂ (· ≫ ·) (hn k) (hm k)).trans (e k).hom_inv_id).trans
        (paragraph_idCell κ k).symm)
  · obtain ⟨z, hz, ez⟩ := exists_step.{w, v, u₁, 0} hQ ((n l).append (p.append (m k)))
    have ha := scanPath_closedStandard (dataOfModel κ) h (hs k)
    have hb := scanPath_closedStandard (dataOfModel κ) h (hs l)
    have hzs : Step (dataOfModel κ) (bouquet (hs k)) (bouquet (hs l))
        ((eqToIso (congrArg (State.value _) ha)).inv ≫ z ≫
          (eqToIso (congrArg (State.value _) hb)).hom) := by
      have key : ∀ {s s' t t' : State.{0} []} (hs : s = s') (ht : t = t')
          (z : s.value (dataOfModel κ) ⟶ t.value (dataOfModel κ)), Step (dataOfModel κ) s t z →
          Step (dataOfModel κ) s' t' ((eqToIso (congrArg (State.value _) hs)).inv ≫ z ≫
            (eqToIso (congrArg (State.value _) ht)).hom) := by
        intro s s' t t' hs ht z hz
        subst hs ht
        simpa using hz
      exact key ha hb z hz
    obtain ⟨s, hs', es⟩ := hcomp (hstep _ hzs)
    refine ⟨s, hs', ?_⟩
    have hend : ∀ {A B A' B' P R P' R' U V : N.monoidal.tensorUnit.unit ⟶
        N.monoidal.tensorUnit.unit}
        (hA : A = A') (hB : B = B') (hP : A' = P) (hR : B' = R) (σ : A' ≅ U) (τ : B' ≅ V)
        (hU : U ≅ P') (hV : V ≅ R') (β : P' ≅ P) (β' : R' ≅ R) (X : A ⟶ B) (Y : A' ⟶ B')
        (z : U ⟶ V), σ.hom ≫ hU.hom ≫ β.hom = eqToHom hP →
          τ.hom ≫ hV.hom ≫ β'.hom = eqToHom hR → HEq X Y → Y ≫ τ.hom = σ.hom ≫ z →
        (eqToIso (hA.trans hP)).hom ≫ (β.inv ≫ (hU.inv ≫ z ≫ hV.hom) ≫ β'.hom) ≫
            (eqToIso (hB.trans hR)).inv = X := by
      intro A B A' B' P R P' R' U V hA hB hP hR σ τ hU hV β β' X Y z hσ hτ e e'
      subst hA hB hP hR
      obtain rfl := eq_of_heq e
      simp only [eqToHom_refl] at hσ hτ
      have hσ' : β.inv ≫ hU.inv = σ.hom := by
        rw [← Category.id_comp (β.inv ≫ hU.inv), ← hσ]
        simp
      simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
        Category.assoc, reassoc_of% hσ']
      rw [← reassoc_of% e', hτ, Category.comp_id]
    exact ((es.trans (hend (sentence_eq_value _) (sentence_eq_value _)
      (StandardPiece.value_closedStandard _ _) (StandardPiece.value_closedStandard _ _)
      _ _ _ _ _ _ _ _ z (sentenceIso_closedStandard h (hs k)) (sentenceIso_closedStandard h (hs l))
      (MappingClass.paragraph_heq_dataValue κ _) ez))).symm

end BordismPresentation.Push
