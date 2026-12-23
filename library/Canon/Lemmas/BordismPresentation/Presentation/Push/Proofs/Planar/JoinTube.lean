/-
The twist of the tube joining two tori in front of a state.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExactSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.JoinCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TorusFrame

/-!
# The tube joining two tori

The twist II of `m ≫ Δ` is the middle circle of the segment opened by the left Frobeniusator, whose
cell of paths is exact.  So between two tori of a component it matches the cell which scans to the
word joining their pairs.

## Main results

* `Push.matchesSegment_openedCell`: the twist II as a cell of paths.
* `Push.componentFront_joinTube`: the joining word is the image of the tube joining two tori.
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

/-- A twist of the second of three letters matches the twist of the middle circle. -/
theorem matches_middleTwist :
    (ribbonReading.{w, v, u₁, u} D h).Matches (f := .id (.tensor circle (.tensor circle circle)))
      (g := .id (.tensor circle (.tensor circle circle)))
      (Planar.pairLoop N.monoidal.toTensorAssociator (𝟙 _)
        (Planar.pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 (𝟙 D.obj)))) []
      (liftOneCell (p := .nil [letter, letter]) (q := .nil [letter, letter]) letter
        (twistHead D [letter]).hom) := by
  have h₁ := (matches_inv h (f := .tensor (.id circle) (.id (.tensor circle circle)))
      (g := .id (.tensor circle (.tensor circle circle))) (tensorId D.obj _) (Iso.refl _)
      (LayerReading.matches_tensorId (R := ribbonReading D h) circle (.tensor circle circle)
        [])).trans
    (((LayerReading.Matches.refl (.id circle) [letter, letter]).tensor
      (matches_factorTwist_first h [])).trans
        (LayerReading.matches_tensorId (R := ribbonReading D h) circle (.tensor circle circle) []))
  refine matches_congr h h₁ ?_ ?_
  · rfl
  · simp [Layers.evalAppend, Word.liftCell, unitors_equal, unitors_inv_equal]

/-- A loop in front of a layer between the second and third of three layers. -/
theorem evalAppend_opened {L L' L'' M : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    (f' : Layer RibbonLayer L' L'') (q : Layers RibbonLayer L'' M)
    (m : pathValue D (.nil L'') ⟶ pathValue D (.nil L'')) :
    let C : Layers RibbonLayer L L'' := .cons f (.cons f' (.nil L''))
    (Layers.evalAppend (letterValue D) (fun g => layerValue D g) C q).hom ≫
        (𝟙 (pathValue D C) ▷ pathValue D q ≫ pathValue D C ◁ inLoop m (pathValue D q)) ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g) C q).inv =
      f.eval (letterValue D) (fun g => layerValue D g) ◁
        f'.eval (letterValue D) (fun g => layerValue D g) ◁ behindCell q m := by
  dsimp only [inLoop, behindCell, pathValue, Layers.eval, Layers.append]
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp only [Layers.eval, Layers.append]
  bicategory

/-- **The twist II matches the twist of the middle letter read through the Frobeniusator.** -/
theorem matchesSegment_openedCell
    (n : pathValue D openedPath.{u} ≅ pathValue D segmentPath.{u})
    (hn : (ribbonReading.{w, v, u₁, u} D h).Matches
      (f := .comp (.tensor (.id circle) (.of .copants))
        (.comp (.assocInv circle circle circle) (.tensor (.of .pants) (.id circle))))
      (g := .comp (.of .pants) (.of .copants)) (frobeniusatorLeftIso D h).hom [] n.hom) :
    (ribbonReading.{w, v, u₁, u} D h).Matches (f := .comp (.of .pants) (.of .copants))
      (g := .comp (.of .pants) (.of .copants)) D.dehnTwistII [] (segmentCell n) := by
  let C : Sentence GeneratorHom.{u} (.tensor circle circle)
      (.tensor circle (.tensor circle circle)) :=
    .tensor (.id circle) (.of .copants)
  let R : Sentence GeneratorHom.{u} (.tensor circle (.tensor circle circle))
      (.tensor circle circle) :=
    .comp (.assocInv circle circle circle) (.tensor (.of .pants) (.id circle))
  have h₁ := (matches_inv h (f := .comp (.id _) R) (g := R) (λ_ (layeredValue D R)) (Iso.refl _)
      (LayerReading.matches_idComp (R := ribbonReading D h) R [])).trans
    (((matches_middleTwist h).hcomp (LayerReading.Matches.refl R [])).trans
      (LayerReading.matches_idComp (R := ribbonReading D h) R []))
  have h₂ := ((matches_inv h (f := .comp C R) (g := .comp (.of .pants) (.of .copants))
      (frobeniusatorLeftIso D h) (l := []) n hn).trans
    ((LayerReading.Matches.refl C []).hcomp h₁)).trans hn
  refine matches_congr h h₂ ?_ ?_
  · refine Eq.trans ?_ (dehnTwistII_eq D).symm
    refine (Category.assoc _ _ _).trans
      (congrArg (fun z => (frobeniusatorLeftIso D h).inv ≫ z ≫ (frobeniusatorLeftIso D h).hom) ?_)
    exact (id_whiskerRight_comp _ _).trans
      (congrArg (layeredValue D C ◁ ·) (inLoop_whisker _ _))
  · refine (Category.assoc _ _ _).trans (congrArg (fun z => n.inv ≫ z ≫ n.hom) ?_)
    refine Eq.trans ?_ (evalAppend_opened (.cons letter (.cons letter (.of (.pair []))))
      (.cons letter (.of (.pants [letter]))) (.cons (.of (.pants [letter])) (.nil _))
      (liftOneCell (p := .nil [letter, letter]) (q := .nil [letter, letter]) letter
        (twistHead D [letter]).hom))
    refine congrArg (fun z => _ ≫ (_ ≫ _ ◁ z) ≫ _) ?_
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (inLoop_whisker _ _))

/-- An automorphism of the segment in the middle of two tori in front of the others. -/
theorem joinHom_afterHom {B : Type*} [Bicategory B] {a b c : B} {C : a ⟶ b} {P : b ⟶ a}
    {S : a ⟶ c} (x : P ≫ C ⟶ P ≫ C) :
    (α_ C P ((C ≫ P) ≫ S)).hom ≫ C ◁ (P ◁ (α_ C P S).hom) ≫ C ◁ (α_ P C (P ≫ S)).inv ≫
        C ◁ (x ▷ (P ≫ S)) ≫
        C ◁ (α_ P C (P ≫ S)).hom ≫ C ◁ (P ◁ (α_ C P S).inv) ≫ (α_ C P ((C ≫ P) ≫ S)).inv =
      (α_ (C ≫ P) (C ≫ P) S).inv ≫ ((α_ C P (C ≫ P)).hom ≫
        C ◁ ((α_ P C P).inv ≫ x ▷ P ≫ (α_ P C P).hom) ≫ (α_ C P (C ≫ P)).inv) ▷ S ≫
        (α_ (C ≫ P) (C ≫ P) S).hom := by
  bicategory

/-- A cell behind two layers, as a cell behind their path. -/
theorem evalAppend_two {L L' L'' M : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    (f' : Layer RibbonLayer L' L'') {p : Layers RibbonLayer L'' M}
    (m : pathValue D p ⟶ pathValue D p) :
    let C : Layers RibbonLayer L L'' := .cons f (.cons f' (.nil L''))
    (Layers.evalAppend (letterValue D) (fun g => layerValue D g) C p).hom ≫
        (𝟙 (pathValue D C) ▷ pathValue D p ≫ pathValue D C ◁ m) ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g) C p).inv =
      f.eval (letterValue D) (fun g => layerValue D g) ◁
        f'.eval (letterValue D) (fun g => layerValue D g) ◁ m := by
  dsimp only [pathValue, Layers.eval, Layers.append]
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp only [Layers.eval, Layers.append]
  bicategory

/-- A cell of the segment matched with an automorphism of `m ≫ Δ` matches it between two tori. -/
theorem matchesRow_joinCell {m : pathValue D segmentPath.{u} ⟶ pathValue D segmentPath.{u}}
    {x : Aut (D.mul ≫ D.comul)}
    (hm : (ribbonReading.{w, v, u₁, u} D h).Matches (f := .comp (.of .pants) (.of .copants))
      (g := .comp (.of .pants) (.of .copants)) x.hom [] m) :
    ∀ g k : ℕ, 1 ≤ k → k < g →
      MatchesRow h g (joinCell h m g k) (joinAt D g k (joinHom D x))
  | g + 1, k + 2, _, hk =>
    (matchesRow_joinCell hm g (k + 1) (by omega) (by omega)).behindTorus h
  | g + 2, 1, _, _ => by
    let C : Sentence GeneratorHom.{u} circle (.tensor circle circle) := .of .copants
    let P : Sentence GeneratorHom.{u} (.tensor circle circle) circle := .of .pants
    let S := toLayered.{u} (handles g)
    let R := ribbonReading.{w, v, u₁, u} D h
    have k₀ : ∀ {L L' L'' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L')
        (q : Layers RibbonLayer L' L''),
        (Layers.evalAppend (letterValue D) (fun f => layerValue D f) p q).hom ≫
          (𝟙 (pathValue D p) ▷ pathValue D q ≫ pathValue D p ◁ 𝟙 (pathValue D q)) ≫
          (Layers.evalAppend (letterValue D) (fun f => layerValue D f) p q).inv = 𝟙 _ := by
      intros; simp
    have a₁ : R.Matches (f := .comp (.comp C P) (.comp (.comp C P) S))
        (g := .comp C (.comp P (.comp (.comp C P) S))) (α_ _ _ _).hom [] (𝟙 _) :=
      LayerReading.matches_compAssoc C P (.comp (.comp C P) S) []
    have a₂ : R.Matches (f := .comp (.comp C P) S) (g := .comp C (.comp P S))
        (α_ _ _ _).hom [] (𝟙 _) :=
      LayerReading.matches_compAssoc C P S []
    have a₃ : R.Matches (f := .comp (.comp P C) (.comp P S)) (g := .comp P (.comp C (.comp P S)))
        (α_ _ _ _).hom [] (𝟙 _) :=
      LayerReading.matches_compAssoc P C (.comp P S) []
    have b₁ := matches_inv h (f := .comp (.comp C P) (.comp (.comp C P) S))
      (g := .comp C (.comp P (.comp (.comp C P) S))) (l := []) (α_ _ _ _) (Iso.refl _) a₁
    have b₂ := matches_inv h (f := .comp (.comp C P) S) (g := .comp C (.comp P S))
      (l := []) (α_ _ _ _) (Iso.refl _) a₂
    have b₃ := matches_inv h (f := .comp (.comp P C) (.comp P S))
      (g := .comp P (.comp C (.comp P S))) (l := []) (α_ _ _ _) (Iso.refl _) a₃
    have i₂ := matches_congr h ((LayerReading.Matches.refl (R := R) C []).hcomp
      (matches_congr h ((LayerReading.Matches.refl (R := R) P []).hcomp a₂) rfl (k₀ _ _)))
      rfl (k₀ _ _)
    have i₃ := matches_congr h ((LayerReading.Matches.refl (R := R) C []).hcomp b₃) rfl (k₀ _ _)
    have hx := (LayerReading.Matches.refl (R := R) C []).hcomp
      (hm.hcomp (LayerReading.Matches.refl (R := R) (.comp P S) []))
    have j₃ := matches_congr h ((LayerReading.Matches.refl (R := R) C []).hcomp a₃) rfl (k₀ _ _)
    have j₂ := matches_congr h ((LayerReading.Matches.refl (R := R) C []).hcomp
      (matches_congr h ((LayerReading.Matches.refl (R := R) P []).hcomp b₂) rfl (k₀ _ _)))
      rfl (k₀ _ _)
    have ht := a₁.trans (i₂.trans (i₃.trans (hx.trans (j₃.trans (j₂.trans b₁)))))
    refine ⟨_, ?_, matches_congr h ht rfl ?_⟩
    · have key : ∀ {A A' : D.obj ⟶ D.obj} (_ : A = A'),
          HEq ((α_ (torus D) (torus D) A).inv ≫ (joinHom D x).hom ▷ A ≫
              (α_ (torus D) (torus D) A).hom)
            ((α_ (torus D) (torus D) A').inv ≫ (joinHom D x).hom ▷ A' ≫
              (α_ (torus D) (torus D) A').hom) := by
        rintro A _ rfl; rfl
      refine HEq.trans (heq_of_eq ?_) (key (layeredValue_handles g))
      refine Eq.trans ?_ (joinHom_afterHom x.hom)
      simp only [id_whiskerRight_comp, whiskerRight_comp_id]
      rfl
    · refine Eq.trans ?_ (evalAppend_two (.cons letter (.of (.pair []))) (.of (.pants [letter]))
        (appendCell m (.cons (.of (.pants [])) (handlesPath D h g))))
      have key : ∀ {a b : N.carrier} {Q : a ⟶ b} (z : Q ⟶ Q),
          𝟙 Q ≫ 𝟙 Q ≫ 𝟙 Q ≫ z ≫ 𝟙 Q ≫ 𝟙 Q ≫ 𝟙 Q = z := by
        intros; simp
      refine (key _).trans (congrArg (fun z => _ ≫ (_ ≫ _ ◁ z) ≫ _) ?_)
      exact congrArg (fun z => _ ≫ z ≫ _) (whiskerRight_comp_id _ _)
  | 1, 1, _, hk => absurd hk (lt_irrefl 1)
  | _ + 1, 0, hk, _ => absurd hk (Nat.not_succ_le_zero 0)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)

/-- **The joining word of the pairs of two tori is the twist of the tube joining them.** -/
theorem componentFront_joinTube {q : ℕ} (he : HasEndsLaws.{w, v, u₁, u} D) (hD : D.IsRibbon)
    (hN : IsHeadNatural D)
    (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
    (hh : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    (hl : HasPlanarColourLaws D (q + 1))
    (ha : ∀ L : List PUnit.{u + 1}, IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
      (row D.mul D.unit (0 : Fin (q + 1)) L))
    (hb : ∀ L : List PUnit.{u + 1}, IsExchangeAbsorbed D (Forest.merge D.mul D.assoc (q + 1) 0)
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0) (row D.mul D.unit (0 : Fin (q + 1)) L))
    (hf : HasFlipAbsorbed.{w, v, u₁, u} D q)
    (hs : ∀ L : List PUnit.{u + 1},
      ((flipMove D q L).lift (p := Forest.act D.mul (q + 1) 0)).pull
          ((mergeMove D (letter :: L)).pull (newestInterval D (letter :: letter :: L) 0 1)) =
        skipTwist D q (letter :: letter :: letter :: L) 0 3)
    (ps : List (Fin q × Fin q)) (g : ℕ) {j : ℕ} (hj : j + 1 < g) :
    componentFront.{w, v, u₁, u} (rigidityLaw_of_isRibbon hD) q g ps
        (joinElement (newestInterval D (newestEnds q g [])) j) =
      afterHom (surface D g) _ (surfaceHom D g (joinAt D g (g - 1 - j) (joinTube D hD))) := by
  obtain ⟨n, hn, hm⟩ := exists_exact_frobeniusatorLeft.{w, v, u₁, u} hD hN ht []
  have hg : g - 1 - (g - 1 - j) = j := by omega
  have h₁ := hasRowValue_joinCell he hD hh hl ha hb hf hs ps (h := rigidityLaw_of_isRibbon hD) n
    hn g
    (g - 1 - j) (by omega) (by omega)
  rw [hg] at h₁
  have h₂ := componentFront_unitPull he h₁ ((matchesRow_joinCell (rigidityLaw_of_isRibbon hD)
    (x := segmentTwist D hD) (matchesSegment_openedCell (rigidityLaw_of_isRibbon hD) n hm)
    g (g - 1 - j)
    (by omega) (by omega)).closed (rigidityLaw_of_isRibbon hD))
  rw [map_joinElement (unitPull D g) (I' := newestInterval D (newestEnds q g []))
    (i := 0) fun s t _ hst ht => (by
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add]
      exact unitPull_intervalTwist_ends hl g hst (by omega)), Nat.zero_add] at h₂
  exact h₂

end BordismPresentation.Push
