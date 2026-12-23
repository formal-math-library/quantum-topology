/-
Steps made of moves of pairs and planar loops.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Reduced
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StepScanned

/-!
# Pair steps

A pair step is a composite of pushes and pulls along moves of pairs and of planar loops; no pull
joins or splits colours.  Pair steps are stable under scanning and reduce as soon as their
generators do.  When the loop of a split and its join back is a pair step behind a layer, it is
one past the effect of that layer.

## Main definitions

* `Push.PairStep`: the pair steps.

## Main results

* `Push.isScanStable_pairStep`: they are stable under scanning.
* `Push.scanned_pullPush`: a pull followed by its push is carried past effects.
* `Push.IsMergeBase.reduces_pairStep`: they reduce when moves of pairs and planar loops do.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A move of pairs is a move. -/
theorem IsPairMove.isTailMove {q r : ℕ} {T : TailMove D q r} (hT : IsPairMove D T) :
    IsTailMove D T := by
  induction hT with
  | loop c ps => exact .loop c ps
  | reorder a b c d ps => exact .reorder a b c d ps
  | behind _ ih => exact .behind ih
  | cons a b _ ih => exact .cons a b ih

/-- A move of pairs past an effect is one. -/
theorem isPairMove_moved {q r p : ℕ} {T : TailMove D q r} (hT : IsPairMove D T) :
    (e : Effect q p) → IsPairMove D (T.moved e)
  | .keep => (moved_keep T).symm ▸ hT
  | .colour => (moved_colour T).symm ▸ hT.behind
  | .pair a b => (moved_pair T a b).symm ▸ hT.cons a b

variable (D) in
/-- The steps made of moves of pairs and planar loops. -/
inductive PairStep : ∀ ⦃L : List PUnit.{u + 1}⦄ (s t : State L),
    (s.value D ⟶ t.value D) → Prop
  /-- An identity. -/
  | id {L : List PUnit.{u + 1}} (s : State L) : PairStep s s (𝟙 _)
  /-- A composite. -/
  | comp {L : List PUnit.{u + 1}} {r s t : State L} {y : r.value D ⟶ s.value D}
      {z : s.value D ⟶ t.value D} : PairStep r s y → PairStep s t z → PairStep r t (y ≫ z)
  /-- A push. -/
  | push {q r : ℕ} {T : TailMove D q r} {L : List PUnit.{u + 1}} (c : NestColouring q L) :
      IsPairMove D T → PairStep ⟨q, c, T.source⟩ ⟨r, c.map T.map.toFun, T.target⟩ (T.push c)
  /-- A pull. -/
  | pull {q r : ℕ} {T : TailMove D q r} {L : List PUnit.{u + 1}} (c : NestColouring q L) :
      IsPairMove D T → PairStep ⟨r, c.map T.map.toFun, T.target⟩ ⟨q, c, T.source⟩ (T.pull c)
  /-- A planar loop. -/
  | planar {L : List PUnit.{u + 1}} {s : State L} {z : s.value D ⟶ s.value D} :
      IsPlanar D s z → PairStep s s z

section Scan

variable (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
  (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
    D.leftUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)

include hb ht hj ha

/-- **Pair steps are stable under scanning.** -/
theorem isScanStable_pairStep : IsScanStable (PairStep.{w, v, u₁, u} D) where
  id := .id
  comp := .comp
  layer f s t z hz := by
    induction hz with
    | id s => simpa using PairStep.id (D := D) (scanState f s)
    | comp _ _ ih ih' => simpa using (ih f).comp (ih' f)
    | push c hT =>
      exact layer_push_mem f c PairStep.comp PairStep.planar
        (isScanNatural_of_isBraidNatural _ _ hb (isBraidNatural_map ht hj ha hT.isTailMove))
        (.push _ (isPairMove_moved hT _))
    | pull c hT =>
      exact layer_pull_mem f c PairStep.comp PairStep.planar
        (isScanNatural_of_isBraidNatural _ _ hb (isBraidNatural_map ht hj ha hT.isTailMove))
        (.pull _ (isPairMove_moved hT _))
    | planar hz => exact .planar (hz.scan f)

end Scan

section Conjugate

variable {C : Type*} [Category C] {X Y Z P Q : C}

/-- A conjugated loop, given the conjugates of its two halves. -/
theorem conj_halves {pull : X ⟶ Y} {push : Y ⟶ X} {w : X ⟶ X} (hw : w = pull ≫ push)
    (a : Y ≅ P) (b : X ≅ Q) {pull' : Q ⟶ P} {push' : P ⟶ Q} (i : Z ≅ Q) (z : Z ≅ Z)
    (e₁ : b.inv ≫ pull ≫ a.hom = (i.inv ≫ z.inv ≫ i.hom) ≫ pull')
    (e₂ : a.inv ≫ push ≫ b.hom = push' ≫ i.inv ≫ z.hom ≫ i.hom) :
    pull' ≫ push' =
      (i.inv ≫ z.hom ≫ i.hom) ≫ (b.inv ≫ w ≫ b.hom) ≫ i.inv ≫ z.inv ≫ i.hom := by
  subst hw
  have e : b.inv ≫ (pull ≫ push) ≫ b.hom =
      ((i.inv ≫ z.inv ≫ i.hom) ≫ pull') ≫ push' ≫ i.inv ≫ z.hom ≫ i.hom := by
    rw [← e₁, ← e₂]; simp
  rw [e]
  simp

end Conjugate

/-- A pull followed by its push is a member of a scan-stable class with the planar loops past the
effect of a layer when it is one in front of the layer. -/
theorem scanned_pullPush {S : StepClass.{w, v, u₁, u} D} (hS : IsScanStable S)
    (hplanar : ∀ {L : List PUnit.{u + 1}} {s : State L} {z : s.value D ⟶ s.value D},
      IsPlanar D s z → S s s z)
    {q r : ℕ} {T : TailMove D q r} (hN : IsScanNatural.{w, v, u₁, u} T.map T.cups)
    {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') (c : NestColouring q L')
    (h : S ⟨r, c.map T.map.toFun, T.target⟩ ⟨r, c.map T.map.toFun, T.target⟩
      (T.pull c ≫ T.push c)) :
    S ⟨_, (scanAct f c).colouring.map (T.moved (scanAct f c).effect).map.toFun,
        (T.moved (scanAct f c).effect).target⟩
      ⟨_, (scanAct f c).colouring.map (T.moved (scanAct f c).effect).map.toFun,
        (T.moved (scanAct f c).effect).target⟩
      ((T.moved (scanAct f c).effect).pull (scanAct f c).colouring ≫
        (T.moved (scanAct f c).effect).push (scanAct f c).colouring) := by
  obtain ⟨z, hz, e⟩ := hN f c
  let g := f.eval (letterValue D) fun g => layerValue D g
  let P (A : Σ s : NestScanned r L, g ≫ Forest.openForest D.mul D.unit r (c.map T.map.toFun) ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) : Prop :=
    S ⟨A.1.count, A.1.colouring, A.1.effect.pairs T.target⟩
      ⟨A.1.count, A.1.colouring, A.1.effect.pairs T.target⟩
      (((α_ _ _ _).symm ≪≫ whiskerRightIso A.2 (tail D T.target) ≪≫
          scanValue D A.1 T.target).inv ≫ g ◁ (T.pull c ≫ T.push c) ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso A.2 (tail D T.target) ≪≫
          scanValue D A.1 T.target).hom)
  have hA : P _ := (congrArg P e).mp (hS.layer f h)
  refine (congrArg (@S L _ _) ?_).mpr
    (hS.comp (hplanar (hz T.target).1) (hS.comp hA (hplanar (hz T.target).2)))
  refine conj_halves (Bicategory.whiskerLeft_comp g (T.pull c) (T.push c))
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (scanActCell D f c) (tail D T.source) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((scanAct f c).effect.dropIso D T.source))
    _ (scanValue D (movedScan T.map T.cups f c) T.target)
    (whiskerRightIso z (tail D T.target)) ?_ ?_
  · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (layer_pull_eq (scanActCell D f c) (Forest.mapCell T.map T.cups c)
      ((scanAct f c).effect.moved D T.map T.cups).square
      (Forest.mapCell ((scanAct f c).effect.moved D T.map T.cups).map
        ((scanAct f c).effect.moved D T.map T.cups).cups (scanAct f c).colouring) z T.inv
      ((scanAct f c).effect.dropIso D T.source)
      (((scanAct f c).effect.moved D T.map T.cups).effect.dropIso D T.target)))
  · exact layer_push_eq (scanActCell D f c) (Forest.mapCell T.map T.cups c)
      ((scanAct f c).effect.moved D T.map T.cups).square
      (Forest.mapCell ((scanAct f c).effect.moved D T.map T.cups).map
        ((scanAct f c).effect.moved D T.map T.cups).cups (scanAct f c).colouring) z T.hom
      ((scanAct f c).effect.dropIso D T.source)
      (((scanAct f c).effect.moved D T.map T.cups).effect.dropIso D T.target)

/-- **Pair steps without letters reduce** when the moves of pairs and the planar loops do. -/
theorem IsMergeBase.reduces_pairStep
    {W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop} (hW : IsMergeBase D W)
    (hpush : ∀ {q r : ℕ} {T : TailMove D q r}, IsPairMove D T →
      Reduces D W (T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit))
    (hpull : ∀ {q r : ℕ} {T : TailMove D q r}, IsPairMove D T →
      Reduces D W (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit))
    (hplanar : ∀ {s : State.{u} []} {z : s.value D ⟶ s.value D}, IsPlanar D s z →
      Reduces D W z)
    {s t : State.{u} []} {z : s.value D ⟶ t.value D} (hz : PairStep D s t z) :
    Reduces D W z := by
  have key : ∀ {L : List PUnit.{u + 1}} {s t : State L} {z : s.value D ⟶ t.value D},
      PairStep D s t z → ∀ hL : L = [], match L, hL, s, t, z with
        | _, rfl, _, _, z => Reduces D W z := by
    intro L s t z hz
    induction hz with
    | id s =>
      rintro rfl
      exact hW.reduces_forward (.id s)
    | comp _ _ ih ih' =>
      rintro rfl
      exact hW.reduces_comp (ih rfl) (ih' rfl)
    | push c hT =>
      rintro rfl
      exact hpush hT
    | pull c hT =>
      rintro rfl
      exact hpull hT
    | planar hz =>
      rintro rfl
      exact hplanar hz
  exact key hz rfl

end BordismPresentation.Push
