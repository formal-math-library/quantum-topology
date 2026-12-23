/-
Planar loops of scanned open forests.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MonodromyPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.MapLaws

/-!
# Planar loops of scanned open forests

The loops of a scanned open forest coming from planar loops of open forests, in front of the
effect or scanned by a layer, keep their kind past a further letter and give planar loops at all
pairs.  Exchanges of two letters of one colour by the passage and by its flip differ by such a loop.

## Main definitions

* `Push.frontScanned`, `Push.frontLoop`: a scanned forest and its loops past a further letter.
* `Push.IsEffectPlanar`: the loops.

## Main results

* `Push.IsEffectPlanar.front`, `Push.IsEffectPlanar.isPlanarEffect`.
* `Push.exists_exchangeCell_flip`: exchanges of one colour.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer tensorIso tensorHom tensorHom₂
  compTensorLeft)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}
  {L L' : List PUnit.{u + 1}}

/-- A scanned open forest past a further letter. -/
abbrev frontScanned (s : NestScanned q L) (x : Fin q) : NestScanned q (PUnit.unit :: L) :=
  ⟨s.count, s.effect, (s.effect.shift x, s.colouring)⟩

/-- A loop of a scanned open forest past a further letter. -/
def frontLoop (s : NestScanned q L) (x : Fin q)
    (z : Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) :
    Forest.openForest D.mul D.unit s.count (frontScanned s x).colouring ≫ s.effect.hom D ≅
      Forest.openForest D.mul D.unit s.count (frontScanned s x).colouring ≫ s.effect.hom D :=
  Forest.mapStep (s.effect.carries D x) (Iso.refl _) ≪≫
    whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) z) _ ≪≫
      (Forest.mapStep (s.effect.carries D x) (Iso.refl _)).symm

/-- The loops of scanned open forests from planar loops in front of the effect and scanned by
layers. -/
inductive IsEffectPlanar : ∀ {q : ℕ} {L : List PUnit.{u + 1}} (s : NestScanned q L),
    (Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) → Prop
  /-- A loop of the open forest. -/
  | ofOpen {q : ℕ} {L : List PUnit.{u + 1}} (s : NestScanned q L)
      {z : Forest.openForest D.mul D.unit s.count s.colouring ≅
        Forest.openForest D.mul D.unit s.count s.colouring} :
      IsOpenPlanar D s.colouring z → IsEffectPlanar s (whiskerRightIso z _)
  /-- A loop scanned by a layer. -/
  | scan {q : ℕ} {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
      {c : NestColouring q L'} {s : NestScanned q L}
      {S : f.eval (letterValue D) (fun g => layerValue D g) ≫
        Forest.openForest D.mul D.unit q c ≅
          Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D}
      {z : Forest.openForest D.mul D.unit q c ≅ Forest.openForest D.mul D.unit q c} :
      (⟨scanAct f c, scanActCell D f c⟩ :
          Σ s : NestScanned q L, f.eval (letterValue D) (fun g => layerValue D g) ≫
            Forest.openForest D.mul D.unit q c ≅
              Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) = ⟨s, S⟩ →
      IsOpenPlanar D c z → IsEffectPlanar s (S.symm ≪≫ whiskerLeftIso _ z ≪≫ S)
  /-- An inverse. -/
  | symm {q : ℕ} {L : List PUnit.{u + 1}} {s : NestScanned q L}
      {z : Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
        Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D} :
      IsEffectPlanar s z → IsEffectPlanar s z.symm
  /-- A composite. -/
  | trans {q : ℕ} {L : List PUnit.{u + 1}} {s : NestScanned q L}
      {y z : Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
        Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D} :
      IsEffectPlanar s y → IsEffectPlanar s z → IsEffectPlanar s (y ≪≫ z)

variable {D}

/-- The identity is a loop. -/
theorem isEffectPlanar_refl (s : NestScanned q L) : IsEffectPlanar D s (Iso.refl _) := by
  convert IsEffectPlanar.ofOpen s (IsOpenPlanar.refl (D := D) s.colouring) using 1
  ext
  simp

/-- A scanned loop in front of what follows. -/
theorem scan_conj_eq {B : Type*} [Bicategory B] {W W' Q U : B} {g : W ⟶ W'} {O : W' ⟶ Q}
    {O₁ : W ⟶ Q} {t : Q ⟶ U} {V : W ⟶ U} (S : g ≫ O ≅ O₁) (y : O ≅ O) (d : O₁ ≫ t ≅ V) :
    d.inv ≫ (S.symm ≪≫ whiskerLeftIso g y ≪≫ S).hom ▷ t ≫ d.hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso S t ≪≫ d).inv ≫ g ◁ y.hom ▷ t ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso S t ≪≫ d).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp

/-- The loops give planar loops at all pairs. -/
theorem IsEffectPlanar.isPlanarEffect {s : NestScanned q L}
    {z : Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D}
    (hz : IsEffectPlanar D s z) : IsPlanarEffect D s z := by
  induction hz with
  | ofOpen s hz => exact hz.isPlanarEffect s
  | symm _ ih => exact IsPlanarEffect.symm D ih
  | trans _ _ ih ih' => exact IsPlanarEffect.trans D ih ih'
  | @scan L' f c s S z h hz =>
    intro ps
    suffices key : ∀ (A : Σ s : NestScanned q L, f.eval (letterValue D)
          (fun g => layerValue D g) ≫ Forest.openForest D.mul D.unit q c ≅
            Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D)
        (y : Forest.openForest D.mul D.unit q c ≅ Forest.openForest D.mul D.unit q c),
        A = ⟨s, S⟩ →
        IsPlanar D ⟨A.1.count, A.1.colouring, A.1.effect.pairs ps⟩
          (((α_ _ _ _).symm ≪≫ whiskerRightIso A.2 _ ≪≫ scanValue D A.1 ps).inv ≫
            f.eval (letterValue D) (fun g => layerValue D g) ◁ y.hom ▷ tail D ps ≫
              ((α_ _ _ _).symm ≪≫ whiskerRightIso A.2 _ ≪≫ scanValue D A.1 ps).hom) →
        IsPlanar D ⟨s.count, s.colouring, s.effect.pairs ps⟩ ((scanValue D s ps).inv ≫
          (S.symm ≪≫ whiskerLeftIso _ y ≪≫ S).hom ▷ tail D ps ≫ (scanValue D s ps).hom) from
      ⟨key _ z h ((hz.isPlanar ps).1.scan f), by
        have e : (S.symm ≪≫ whiskerLeftIso _ z ≪≫ S).inv =
            (S.symm ≪≫ whiskerLeftIso _ z.symm ≪≫ S).hom := by simp
        rw [e]
        exact key _ z.symm h ((hz.isPlanar ps).2.scan f)⟩
    rintro _ y rfl hy
    exact (congrArg (IsPlanar D _) (scan_conj_eq S y (scanValue D s ps))).mpr hy

section Front

variable {W W' X Y : N.carrier} {g : W ⟶ W'} {O : W' ⟶ Y} {O₁ : W ⟶ X} {E : X ⟶ Y}
  {p : Canon.SymmetricMonoidalBicategoryData.tensorObj D.obj X ⟶ X}
  {p' : Canon.SymmetricMonoidalBicategoryData.tensorObj D.obj Y ⟶ Y}

/-- A cancellation in the middle of a loop. -/
theorem whiskered_stepLoop {B : Type*} [Bicategory B] {A X₁ X₂ Y₁ Z₁ : B} {P : A ⟶ X₁}
    {G : X₁ ⟶ Z₁} {p₁ : Z₁ ⟶ Y₁} {p₀ : X₁ ⟶ X₂} {K : A ⟶ Z₁} {E₁ : X₂ ⟶ Y₁}
    (e : G ≫ p₁ ≅ p₀ ≫ E₁) (C : P ≫ G ≅ K) (ω : P ⟶ P) (κ : K ⟶ K)
    (h : ω ▷ G ≫ C.hom = C.hom ≫ κ) :
    (α_ P p₀ E₁).hom ≫ P ◁ e.inv ≫ (α_ P G p₁).inv ≫ C.hom ▷ p₁ ≫ κ ▷ p₁ ≫
        C.inv ▷ p₁ ≫ (α_ P G p₁).hom ≫ P ◁ e.hom ≫ (α_ P p₀ E₁).inv =
      ω ▷ p₀ ▷ E₁ := by
  rw [← comp_whiskerRight_assoc, ← h, comp_whiskerRight_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (P ◁ e.inv ≫ ω ▷ (G ≫ p₁)) ⊗≫
          (C.hom ≫ C.inv) ▷ p₁ ⊗≫ P ◁ e.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ω ▷ (p₀ ≫ E₁) ⊗≫ P ◁ (e.inv ≫ e.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A loop of the forest past a letter and a carrying cell. -/
theorem mapStep_whiskerRight (e : Forest.Carries p p' E) (w : O₁ ≅ O₁) :
    Forest.mapStep e (Iso.refl (O₁ ≫ E)) ≪≫
        whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (whiskerRightIso w E)) p' ≪≫
          (Forest.mapStep e (Iso.refl (O₁ ≫ E))).symm =
      whiskerRightIso (whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) w) p) E := by
  have hn : tensorHom₂ (𝟙 (𝟙 D.obj)) w.hom ▷ tensorHom (𝟙 D.obj) E ≫
        (compTensorLeft D.obj O₁ E).hom =
      (compTensorLeft D.obj O₁ E).hom ≫ tensorHom₂ (𝟙 (𝟙 D.obj)) (w.hom ▷ E) :=
    Canon.HomFunctor.compTensorLeft_natural_left D.obj w.hom E
  ext
  simp only [Forest.mapStep]
  generalize compTensorLeft D.obj O₁ E = C at hn ⊢
  simp only [Canon.SymmetricMonoidalBicategoryData.tensorIso_refl, Iso.trans_refl,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  exact whiskered_stepLoop (p₁ := p') (p₀ := p) (E₁ := E) e C (tensorHom₂ (𝟙 (𝟙 D.obj)) w.hom)
    (tensorHom₂ (𝟙 (𝟙 D.obj)) (w.hom ▷ E)) hn

/-- A scanned loop past a letter and a carrying cell. -/
theorem mapStep_conj (e : Forest.Carries p p' E) (S : g ≫ O ≅ O₁ ≫ E) (y : O ≅ O) :
    Forest.mapStep e (Iso.refl (O₁ ≫ E)) ≪≫
        whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj))
          (S.symm ≪≫ whiskerLeftIso g y ≪≫ S)) p' ≪≫
          (Forest.mapStep e (Iso.refl (O₁ ≫ E))).symm =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft D.obj g O ≪≫
          tensorIso (Iso.refl _) S ≪≫ (compTensorLeft D.obj O₁ E).symm) p' ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm).symm ≪≫
        whiskerLeftIso (tensorHom (𝟙 D.obj) g)
          (whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) y) p') ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft D.obj g O ≪≫
          tensorIso (Iso.refl _) S ≪≫ (compTensorLeft D.obj O₁ E).symm) p' ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm) := by
  have hT : ∀ {x y : N.carrier} {k k₁ k₂ : x ⟶ y} (η : k ⟶ k₁) (θ : k₁ ⟶ k₂),
      tensorHom₂ (𝟙 (𝟙 D.obj)) (η ≫ θ) =
        tensorHom₂ (𝟙 (𝟙 D.obj)) η ≫ tensorHom₂ (𝟙 (𝟙 D.obj)) θ := by
    intro x y k k₁ k₂ η θ
    rw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp]
  have hn : tensorHom (𝟙 D.obj) g ◁ tensorHom₂ (𝟙 (𝟙 D.obj)) y.hom ≫
        (compTensorLeft D.obj g O).hom =
      (compTensorLeft D.obj g O).hom ≫ tensorHom₂ (𝟙 (𝟙 D.obj)) (g ◁ y.hom) :=
    Canon.HomFunctor.compTensorLeft_natural_right D.obj g y.hom
  have hy : tensorHom₂ (𝟙 (𝟙 D.obj)) (g ◁ y.hom) =
      (compTensorLeft D.obj g O).inv ≫ tensorHom (𝟙 D.obj) g ◁
        tensorHom₂ (𝟙 (𝟙 D.obj)) y.hom ≫ (compTensorLeft D.obj g O).hom := by
    rw [hn, Iso.inv_hom_id_assoc]
  ext
  simp only [Forest.mapStep]
  generalize compTensorLeft D.obj O₁ E = C, compTensorLeft D.obj g O = C' at hy ⊢
  simp only [Canon.SymmetricMonoidalBicategoryData.tensorIso_refl, Iso.trans_refl,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    comp_whiskerRight, Category.assoc, hT, hy]
  bicategory

end Front

/-- Loops stay planar past a further letter. -/
theorem IsEffectPlanar.front {s : NestScanned q L}
    {z : Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D}
    (hz : IsEffectPlanar D s z) (x : Fin q) :
    IsEffectPlanar D (frontScanned s x) (frontLoop D s x z) := by
  induction hz with
  | @ofOpen s w hw =>
    exact (congrArg (IsEffectPlanar D _) (mapStep_whiskerRight _ w)).mpr
      (.ofOpen (frontScanned s x) (hw.front _))
  | @symm s z _ ih =>
    refine (congrArg (IsEffectPlanar D _) ?_).mpr ih.symm
    ext
    simp [frontLoop]
  | @trans s y z _ _ ih ih' =>
    refine (congrArg (IsEffectPlanar D _) ?_).mpr (ih.trans ih')
    ext
    simp only [frontLoop]
    generalize Forest.mapStep (s.effect.carries D x)
      (Iso.refl (Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D)) = M
    simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc,
      ← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp]
    congr 4
    exact Prod.ext (Category.id_comp _).symm rfl
  | @scan L' f c s S w h hw =>
    refine (congrArg (IsEffectPlanar D _) (mapStep_conj _ S w)).mpr
      (IsEffectPlanar.scan (Layer.cons PUnit.unit f)
        (c := ((x, c) : NestColouring q (PUnit.unit :: L'))) (s := frontScanned s x)
        (S := Forest.liftCellMap x (s.effect.carries D x) S) ?_ (hw.front x))
    exact congrArg (fun A : Σ s : NestScanned q L, f.eval (letterValue D)
        (fun g => layerValue D g) ≫ Forest.openForest D.mul D.unit q c ≅
          Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D =>
      (⟨frontScanned A.1 x, Forest.liftCellMap x (A.1.effect.carries D x) A.2⟩ :
        Σ s : NestScanned q (PUnit.unit :: L),
          (Layer.cons PUnit.unit f).eval (letterValue D) (fun g => layerValue D g) ≫
            Forest.openForest D.mul D.unit q (L := PUnit.unit :: L') (x, c) ≅
          Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D)) h

/-- A loop after a cell is carried past a further letter as a loop after it. -/
theorem liftCellMap_trans {x : Fin q} {g : nest (letterValue D) L ⟶ nest (letterValue D) L'}
    {c : NestColouring q L'} (s : NestScanned q L)
    (S : g ≫ Forest.openForest D.mul D.unit q c ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D)
    (z : Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) :
    Forest.liftCellMap x (s.effect.carries D x) (S ≪≫ z) =
      Forest.liftCellMap x (s.effect.carries D x) S ≪≫ frontLoop D s x z := by
  have hT : tensorHom₂ (𝟙 (𝟙 D.obj)) (S.hom ≫ z.hom) =
      tensorHom₂ (𝟙 (𝟙 D.obj)) S.hom ≫ tensorHom₂ (𝟙 (𝟙 D.obj)) z.hom := by
    rw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp]
  ext
  simp only [Forest.liftCellMap, frontLoop, Forest.mapStep]
  generalize compTensorLeft D.obj g (Forest.openForest D.mul D.unit q c) = C,
    compTensorLeft D.obj (Forest.openForest D.mul D.unit s.count s.colouring)
      (s.effect.hom D) = C'
  simp [hT, Canon.SymmetricMonoidalBicategoryData.tensorIso_refl]

/-- The flip of the passage of a colour by itself differs from it by the loop of the monodromy. -/
theorem passSelf_flip_inv (c : Fin q) :
    (Forest.passSelf D.mul D.assoc D.braid q c).flip.hom ≫
      (Forest.passSelf D.mul D.assoc D.braid q c).inv =
        Forest.selfLoop D.mul D.braid D.assoc c := by
  have k : ∀ {B : Type u₁} [Bicategory.{w, v} B] {A X Z : B} {σ : A ⟶ A} {T : A ⟶ X} {R : X ⟶ Z}
      (J : σ ≫ σ ≅ 𝟙 A) (p : T ≫ R ≅ (σ ≫ T) ≫ R) (y : T ≫ R ⟶ T ≫ R),
      σ ◁ ((α_ σ T R).inv ≫ p.inv) ≫ (α_ σ T R).inv ≫ p.inv =
        (α_ σ σ (T ≫ R)).inv ≫ J.hom ▷ (T ≫ R) ≫ (λ_ (T ≫ R)).hom ≫ y →
      ((λ_ (T ≫ R)).symm ≪≫ whiskerRightIso J.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ σ T R).symm ≪≫ p.symm) ≪≫ (α_ σ T R).symm).hom ≫ p.inv = y := by
    intro B _ A X Z σ T R J p y h
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc, h, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  refine k _ _ _ ?_
  exact Forest.whiskered_passTwice _ _ (Forest.pantsBraid D.mul D.braid _) _
    (Forest.pantsBraid_twice D.mul D.braid (Forest.slots D.obj q))

/-- Exchanges of one colour by the passage and by its flip differ by the loop of two equal
colours. -/
theorem exchangeCell_passSelf_hom (c : Fin q) (cs : NestColouring q L) :
    (Forest.exchangeCell (i := D.unit) (Forest.passSelf D.mul D.assoc D.braid q c) cs).hom =
      (Forest.exchangeCell (i := D.unit) (Forest.passSelf D.mul D.assoc D.braid q c).flip cs).hom ≫
        Forest.pairWordLoop (Forest.selfLoop D.mul D.braid D.assoc c) cs := by
  rw [← passSelf_flip_inv c]
  generalize Forest.passSelf D.mul D.assoc D.braid q c = p
  generalize p.flip = p'
  simp only [Forest.exchangeCell, Forest.pairWordLoop]
  generalize compTensorLeft D.obj (tensorHom (𝟙 D.obj) (Forest.openForest D.mul D.unit q cs))
    (Forest.act D.mul q c) = K
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- Exchanges of one colour by the passage and by its flip differ by a planar loop. -/
theorem exists_exchangeCell_flip
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (c : Fin q) (cs : NestColouring q L) :
    ∃ z, IsOpenPlanar D (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs) z ∧
      Forest.exchangeCell (i := D.unit) (Forest.passSelf D.mul D.assoc D.braid q c) cs =
        Forest.exchangeCell (Forest.passSelf D.mul D.assoc D.braid q c).flip cs ≪≫ z := by
  obtain ⟨z, hz, e⟩ := exists_isOpenPlanar_selfLoop D hb c cs
  exact ⟨z, hz, Iso.ext (by rw [Iso.trans_hom, e, exchangeCell_passSelf_hom c cs])⟩

end BordismPresentation.Push
