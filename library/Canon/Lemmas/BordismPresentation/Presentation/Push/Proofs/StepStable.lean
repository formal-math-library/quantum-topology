/-
Steps are carried along layers.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StepStable.Moved
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Tracked

/-!
# Steps are carried along layers

When the scan of every layer commutes with the maps of colours of the moves up to planar loops,
a push or pull behind a layer is the push or pull of the move past the effect of that layer
followed by a planar loop, so the steps are stable under scanning.

## Main definitions

* `Push.scanValue`: a scanned open forest in front of pairs and dropped colours.
* `Push.IsPlanarEffect`: the cells of a scanned open forest which give planar loops.
* `Push.IsScanNatural`: a map of colours commutes with scanning up to these.

## Main results

* `Push.layer_push_mem`, `Push.layer_pull_mem`, `Push.isScanStable_step_of_natural`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r : ℕ}
  {L L' : List PUnit.{u + 1}}

/-- A scanned open forest in front of the pairs and the dropped colours is the value of the state
with the pairs after the effect. -/
def scanValue (s : NestScanned q L) (ps : List (Fin q × Fin q)) :
    (Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) ≫ tail D ps ≅
      (⟨s.count, s.colouring, s.effect.pairs ps⟩ : State L).value D :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (s.effect.dropIso D ps)

/-- An automorphism of a scanned open forest which gives planar loops at all pairs, both ways. -/
def IsPlanarEffect (s : NestScanned q L)
    (z : Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) : Prop :=
  ∀ ps,
    IsPlanar D ⟨s.count, s.colouring, s.effect.pairs ps⟩
        ((scanValue D s ps).inv ≫ z.hom ▷ tail D ps ≫ (scanValue D s ps).hom) ∧
      IsPlanar D ⟨s.count, s.colouring, s.effect.pairs ps⟩
        ((scanValue D s ps).inv ≫ z.inv ▷ tail D ps ≫ (scanValue D s ps).hom)

/-- Composites give planar loops. -/
theorem IsPlanarEffect.trans {s : NestScanned q L}
    {y z : Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D}
    (hy : IsPlanarEffect D s y) (hz : IsPlanarEffect D s z) : IsPlanarEffect D s (y ≪≫ z) :=
  fun ps => ⟨by simpa using (hy ps).1.comp (hz ps).1, by simpa using (hz ps).2.comp (hy ps).2⟩

/-- Inverses give planar loops. -/
theorem IsPlanarEffect.symm {s : NestScanned q L}
    {y : Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D}
    (hy : IsPlanarEffect D s y) : IsPlanarEffect D s y.symm :=
  fun ps => ⟨(hy ps).2, (hy ps).1⟩

variable {D} (F : ColourMap D q r) (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
  (f : Layer RibbonLayer L L') (c : NestColouring q L')

/-- The scan at a colouring carried along a map of colours. -/
abbrev movedScan : NestScanned r L :=
  ⟨((scanAct f c).effect.moved D F h).count, ((scanAct f c).effect.moved D F h).effect,
    (scanAct f c).colouring.map ((scanAct f c).effect.moved D F h).map.toFun⟩

/-- A layer in front of a carried colouring, scanned before it is carried. -/
def movedCell :
    f.eval (letterValue D) (fun g => layerValue D g) ≫
        Forest.openForest D.mul D.unit r (c.map F.toFun) ≅
      Forest.openForest D.mul D.unit (movedScan F h f c).count (movedScan F h f c).colouring ≫
        (movedScan F h f c).effect.hom D :=
  whiskerLeftIso _ (Forest.mapCell F h c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (scanActCell D f c) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((scanAct f c).effect.moved D F h).square ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (Forest.mapCell ((scanAct f c).effect.moved D F h).map
      ((scanAct f c).effect.moved D F h).cups (scanAct f c).colouring) _

/-- A map of colours commutes with the scan of each layer up to planar loops. -/
def IsScanNatural : Prop :=
  ∀ ⦃L L' : List PUnit.{u + 1}⦄ (f : Layer RibbonLayer L L') (c : NestColouring q L'),
    ∃ z, IsPlanarEffect D (movedScan F h f c) z ∧
      (⟨scanAct f (c.map F.toFun), scanActCell D f (c.map F.toFun)⟩ :
          Σ s : NestScanned r L, f.eval (letterValue D) (fun g => layerValue D g) ≫
            Forest.openForest D.mul D.unit r (c.map F.toFun) ≅
              Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) =
        ⟨movedScan F h f c, movedCell F h f c ≪≫ z⟩

variable {F h}

/-- A cell on the tails passes a layer by the squares of the scan, exactly. -/
theorem layer_push_eq {B : Type*} [Bicategory B] {W W' Q R Q₁ R₁ U : B} {g : W ⟶ W'}
    {O : W' ⟶ Q} {O' : W' ⟶ R} {F : Q ⟶ R} {C : W ⟶ Q₁} {E : Q₁ ⟶ Q} {M : Q₁ ⟶ R₁} {E' : R₁ ⟶ R}
    {C' : W ⟶ R₁} (S : g ≫ O ≅ C ≫ E) (P : O ≫ F ≅ O') (sq : E ≫ F ≅ M ≫ E')
    (P' : C ≫ M ≅ C') (z : C' ≫ E' ≅ C' ≫ E') {t : Q ⟶ U} {t' : R ⟶ U} (τ : t ⟶ F ≫ t')
    {t₁ : Q₁ ⟶ U} {t₁' : R₁ ⟶ U} (d : E ≫ t ≅ t₁) (d' : E' ≫ t' ≅ t₁') :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso S t ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C d).inv ≫
        g ◁ (O ◁ τ ≫ (α_ _ _ _).inv ≫ P.hom ▷ t') ≫ (α_ _ _ _).inv ≫
          ((whiskerLeftIso g P.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S F ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso C sq ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso P' E') ≪≫ z).hom ▷ t' ≫
            (α_ _ _ _ ≪≫ whiskerLeftIso C' d').hom =
      (C ◁ (d.inv ≫ E ◁ τ ≫ (α_ _ _ _).inv ≫ sq.hom ▷ t' ≫ (α_ _ _ _).hom ≫ M ◁ d'.hom) ≫
          (α_ _ _ _).inv ≫ P'.hom ▷ t₁') ≫
        (α_ _ _ _ ≪≫ whiskerLeftIso C' d').inv ≫ z.hom ▷ t' ≫
          (α_ _ _ _ ≪≫ whiskerLeftIso C' d').hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ C ◁ d.inv ⊗≫ (S.inv ▷ t ≫ (g ≫ O) ◁ τ) ⊗≫ (g ◁ (P.hom ≫ P.inv)) ▷ t' ⊗≫
          S.hom ▷ F ▷ t' ⊗≫ C ◁ sq.hom ▷ t' ⊗≫ P'.hom ▷ E' ▷ t' ⊗≫ z.hom ▷ t' ⊗≫
            C' ◁ d'.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ C ◁ d.inv ⊗≫ (C ≫ E) ◁ τ ⊗≫ (S.inv ≫ S.hom) ▷ F ▷ t' ⊗≫
          C ◁ sq.hom ▷ t' ⊗≫ P'.hom ▷ E' ▷ t' ⊗≫ z.hom ▷ t' ⊗≫ C' ◁ d'.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ C ◁ d.inv ⊗≫ (C ≫ E) ◁ τ ⊗≫ C ◁ sq.hom ▷ t' ⊗≫
          C ◁ M ◁ d'.hom ⊗≫ ((C ≫ M) ◁ d'.inv ≫ P'.hom ▷ (E' ≫ t')) ⊗≫ z.hom ▷ t' ⊗≫
            C' ◁ d'.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      have e : C ◁ M ◁ d'.hom ⊗≫ (C ≫ M) ◁ d'.inv = 𝟙 (C ≫ M ≫ E' ≫ t') ⊗≫ 𝟙 _ := by
        calc _ = 𝟙 _ ⊗≫ C ◁ M ◁ (d'.hom ≫ d'.inv) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [Iso.hom_inv_id]; bicategory
      calc
        _ = 𝟙 _ ⊗≫ C ◁ d.inv ⊗≫ (C ≫ E) ◁ τ ⊗≫ C ◁ sq.hom ▷ t' ⊗≫
              (𝟙 (C ≫ M ≫ E' ≫ t') ⊗≫ 𝟙 ((C ≫ M) ≫ E' ≫ t')) ⊗≫ P'.hom ▷ (E' ≫ t') ⊗≫
                z.hom ▷ t' ⊗≫ C' ◁ d'.hom ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [← e]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A cell backward on the tails passes a layer by the squares of the scan, exactly. -/
theorem layer_pull_eq {B : Type*} [Bicategory B] {W W' Q R Q₁ R₁ U : B} {g : W ⟶ W'}
    {O : W' ⟶ Q} {O' : W' ⟶ R} {F : Q ⟶ R} {C : W ⟶ Q₁} {E : Q₁ ⟶ Q} {M : Q₁ ⟶ R₁} {E' : R₁ ⟶ R}
    {C' : W ⟶ R₁} (S : g ≫ O ≅ C ≫ E) (P : O ≫ F ≅ O') (sq : E ≫ F ≅ M ≫ E')
    (P' : C ≫ M ≅ C') (z : C' ≫ E' ≅ C' ≫ E') {t : Q ⟶ U} {t' : R ⟶ U} (τ : F ≫ t' ⟶ t)
    {t₁ : Q₁ ⟶ U} {t₁' : R₁ ⟶ U} (d : E ≫ t ≅ t₁) (d' : E' ≫ t' ≅ t₁') :
    (α_ _ _ _ ≪≫ whiskerLeftIso C' d').inv ≫
        ((whiskerLeftIso g P.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S F ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso C sq ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso P' E') ≪≫ z).inv ▷ t' ≫
          (α_ _ _ _).hom ≫ g ◁ (P.inv ▷ t' ≫ (α_ _ _ _).hom ≫ O ◁ τ) ≫
            ((α_ _ _ _).symm ≪≫ whiskerRightIso S t ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C d).hom =
      ((α_ _ _ _ ≪≫ whiskerLeftIso C' d').inv ≫ z.inv ▷ t' ≫
          (α_ _ _ _ ≪≫ whiskerLeftIso C' d').hom) ≫
        P'.inv ▷ t₁' ≫ (α_ _ _ _).hom ≫
          C ◁ (M ◁ d'.inv ≫ (α_ _ _ _).inv ≫ sq.inv ▷ t' ≫ (α_ _ _ _).hom ≫ E ◁ τ ≫ d.hom) := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ C' ◁ d'.inv ⊗≫ z.inv ▷ t' ⊗≫ P'.inv ▷ E' ▷ t' ⊗≫ C ◁ sq.inv ▷ t' ⊗≫
          S.inv ▷ F ▷ t' ⊗≫ (g ◁ (P.hom ≫ P.inv)) ▷ t' ⊗≫ ((g ≫ O) ◁ τ ≫ S.hom ▷ t) ⊗≫
            C ◁ d.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ C' ◁ d'.inv ⊗≫ z.inv ▷ t' ⊗≫ P'.inv ▷ E' ▷ t' ⊗≫ C ◁ sq.inv ▷ t' ⊗≫
          (S.inv ≫ S.hom) ▷ F ▷ t' ⊗≫ (C ≫ E) ◁ τ ⊗≫ C ◁ d.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ C' ◁ d'.inv ⊗≫ z.inv ▷ t' ⊗≫ (P'.inv ▷ (E' ≫ t') ≫ (C ≫ M) ◁ d'.hom) ⊗≫
          C ◁ M ◁ d'.inv ⊗≫ C ◁ sq.inv ▷ t' ⊗≫ (C ≫ E) ◁ τ ⊗≫ C ◁ d.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      have e : (C ≫ M) ◁ d'.hom ⊗≫ C ◁ M ◁ d'.inv = 𝟙 ((C ≫ M) ≫ E' ≫ t') ⊗≫ 𝟙 _ := by
        calc _ = 𝟙 _ ⊗≫ (C ≫ M) ◁ (d'.hom ≫ d'.inv) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [Iso.hom_inv_id]; bicategory
      calc
        _ = 𝟙 _ ⊗≫ C' ◁ d'.inv ⊗≫ z.inv ▷ t' ⊗≫ P'.inv ▷ (E' ≫ t') ⊗≫
              (𝟙 ((C ≫ M) ≫ E' ≫ t') ⊗≫ 𝟙 (C ≫ M ≫ E' ≫ t')) ⊗≫ C ◁ sq.inv ▷ t' ⊗≫
                (C ≫ E) ◁ τ ⊗≫ C ◁ d.hom ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [← e]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {S : StepClass.{w, v, u₁, u} D}
  (hcomp : ∀ {r s t : State L} {y : r.value D ⟶ s.value D} {z : s.value D ⟶ t.value D},
    S r s y → S s t z → S r t (y ≫ z))
  (hplanar : ∀ {s : State L} {z : s.value D ⟶ s.value D}, IsPlanar D s z → S s s z)

include hcomp hplanar in
/-- A push behind a layer is the push of the move past the effect and a planar loop. -/
theorem layer_push_mem {T : TailMove D q r} (hN : IsScanNatural.{w, v, u₁, u} T.map T.cups)
    (hpush : S ⟨(scanAct f c).count, (scanAct f c).colouring,
        (T.moved (scanAct f c).effect).source⟩
      ⟨_, (scanAct f c).colouring.map (T.moved (scanAct f c).effect).map.toFun,
        (T.moved (scanAct f c).effect).target⟩
      ((T.moved (scanAct f c).effect).push (scanAct f c).colouring)) :
    S (scanState f ⟨q, c, T.source⟩) (scanState f ⟨r, c.map T.map.toFun, T.target⟩)
      ((stateCell D f ⟨q, c, T.source⟩).inv ≫
        f.eval (letterValue D) (fun g => layerValue D g) ◁ T.push c ≫
          (stateCell D f ⟨r, c.map T.map.toFun, T.target⟩).hom) := by
  obtain ⟨z, hz, e⟩ := hN f c
  suffices key : ∀ A : Σ s : NestScanned r L, f.eval (letterValue D) (fun g => layerValue D g) ≫
      Forest.openForest D.mul D.unit r (c.map T.map.toFun) ≅
        Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D,
      A = ⟨movedScan T.map T.cups f c, movedCell T.map T.cups f c ≪≫ z⟩ →
      S (scanState f ⟨q, c, T.source⟩)
        ⟨A.1.count, A.1.colouring, A.1.effect.pairs T.target⟩
        ((stateCell D f ⟨q, c, T.source⟩).inv ≫
          f.eval (letterValue D) (fun g => layerValue D g) ◁ T.push c ≫
            (α_ _ _ _).inv ≫ A.2.hom ▷ tail D T.target ≫ (scanValue D A.1 T.target).hom) by
    have ht : (stateCell D f (⟨r, c.map T.map.toFun, T.target⟩ : State L')).hom =
        (α_ _ _ _).inv ≫ (scanActCell D f (c.map T.map.toFun)).hom ▷ tail D T.target ≫
          (scanValue D (scanAct f (c.map T.map.toFun)) T.target).hom := by
      simp only [stateCell, scanValue]
      rfl
    rw [ht]
    exact key _ e
  rintro _ rfl
  refine (congrArg (@S L _ _) ?_).mpr (hcomp hpush (hplanar (hz T.target).1))
  exact layer_push_eq (scanActCell D f c) (Forest.mapCell T.map T.cups c)
    ((scanAct f c).effect.moved D T.map T.cups).square
    (Forest.mapCell ((scanAct f c).effect.moved D T.map T.cups).map
      ((scanAct f c).effect.moved D T.map T.cups).cups (scanAct f c).colouring) z T.hom
    ((scanAct f c).effect.dropIso D T.source)
    (((scanAct f c).effect.moved D T.map T.cups).effect.dropIso D T.target)

include hcomp hplanar in
/-- A pull behind a layer is a planar loop and the pull of the move past the effect. -/
theorem layer_pull_mem {T : TailMove D q r} (hN : IsScanNatural.{w, v, u₁, u} T.map T.cups)
    (hpull : S ⟨_, (scanAct f c).colouring.map (T.moved (scanAct f c).effect).map.toFun,
        (T.moved (scanAct f c).effect).target⟩
      ⟨(scanAct f c).count, (scanAct f c).colouring, (T.moved (scanAct f c).effect).source⟩
      ((T.moved (scanAct f c).effect).pull (scanAct f c).colouring)) :
    S (scanState f ⟨r, c.map T.map.toFun, T.target⟩) (scanState f ⟨q, c, T.source⟩)
      ((stateCell D f ⟨r, c.map T.map.toFun, T.target⟩).inv ≫
        f.eval (letterValue D) (fun g => layerValue D g) ◁ T.pull c ≫
          (stateCell D f ⟨q, c, T.source⟩).hom) := by
  obtain ⟨z, hz, e⟩ := hN f c
  suffices key : ∀ A : Σ s : NestScanned r L, f.eval (letterValue D) (fun g => layerValue D g) ≫
      Forest.openForest D.mul D.unit r (c.map T.map.toFun) ≅
        Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D,
      A = ⟨movedScan T.map T.cups f c, movedCell T.map T.cups f c ≪≫ z⟩ →
      S ⟨A.1.count, A.1.colouring, A.1.effect.pairs T.target⟩
        (scanState f ⟨q, c, T.source⟩)
        ((scanValue D A.1 T.target).inv ≫ A.2.inv ▷ tail D T.target ≫ (α_ _ _ _).hom ≫
          f.eval (letterValue D) (fun g => layerValue D g) ◁ T.pull c ≫
            (stateCell D f ⟨q, c, T.source⟩).hom) by
    have ht : stateCell D f (⟨r, c.map T.map.toFun, T.target⟩ : State L') =
        (α_ _ _ _).symm ≪≫ whiskerRightIso (scanActCell D f (c.map T.map.toFun))
          (tail D T.target) ≪≫ scanValue D (scanAct f (c.map T.map.toFun)) T.target :=
      rfl
    refine (congrArg (@S L _ _) ?_).mpr (key _ e)
    rw [ht]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _) |>.trans rfl
  rintro _ rfl
  refine (congrArg (@S L _ _) ?_).mpr (hcomp (hplanar (hz T.target).2) hpull)
  exact layer_pull_eq (scanActCell D f c) (Forest.mapCell T.map T.cups c)
    ((scanAct f c).effect.moved D T.map T.cups).square
    (Forest.mapCell ((scanAct f c).effect.moved D T.map T.cups).map
      ((scanAct f c).effect.moved D T.map T.cups).cups (scanAct f c).colouring) z T.inv
    ((scanAct f c).effect.dropIso D T.source)
    (((scanAct f c).effect.moved D T.map T.cups).effect.dropIso D T.target)

/-- Steps are carried along layers once the maps of the moves commute with the scans. -/
theorem isScanStable_step_of_natural
    (hN : ∀ {q r : ℕ} {T : TailMove D q r}, IsTailMove D T →
      IsScanNatural.{w, v, u₁, u} T.map T.cups) :
    IsScanStable (Step.{w, v, u₁, u} D) where
  id := .id
  comp := .comp
  layer f s t z hz := by
    induction hz with
    | id s => simpa using Step.id (D := D) (scanState f s)
    | comp _ _ ih ih' => simpa using (ih f).comp (ih' f)
    | push c hT =>
      exact layer_push_mem f c Step.comp Step.planar (hN hT)
        (.push _ (isTailMove_moved hT _))
    | pull c hT =>
      exact layer_pull_mem f c Step.comp Step.planar (hN hT)
        (.pull _ (isTailMove_moved hT _))
    | planar hz => exact .planar (hz.scan f)

end BordismPresentation.Push
