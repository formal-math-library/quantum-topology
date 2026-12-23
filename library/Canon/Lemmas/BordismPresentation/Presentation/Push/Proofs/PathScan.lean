/-
Open forests pulled back along paths, and letters in front of them.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Tracked
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths

/-!
# The scan of a path on open forests

An open forest pulled back along a path is an open forest followed by the effects of the layers on
the slots, and a letter put in front of the path is carried by them.  So to show that a cell of
paths is tracked it suffices to follow it on open forests without letters in front, for a class of
cells of open forests which is closed under letters in front and gives steps of states.

## Main definitions

* `Push.Effects`: the effects of a path, with their 1-cell of slots, carried actions and pairs.
* `Push.pathScan`, `Push.pathOpenCell`: the scan of a path on open forests.
* `Push.openConjugate`: a cell of paths between the scanned open forests.

## Main results

* `Push.pathScan_lift`, `Push.pathScan_state`: a letter in front, and the scans of states.
* `Push.tracked_of_open`: the criterion.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ tensorId
  tensorIso compTensorLeft compTensorLeft_assoc compTensorLeft_id_comp compTensorLeft_comp_id)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- The effects of the layers of a path. -/
inductive Effects (q : ℕ) : ℕ → Type
  /-- No effect. -/
  | nil : Effects q q
  /-- A further effect of an earlier layer. -/
  | snoc {n p : ℕ} (E : Effects q n) (e : Effect n p) : Effects q p

/-- A colour present before some effects, among those present after them. -/
def Effects.shift {q : ℕ} : {p : ℕ} → Effects q p → Fin q → Fin p
  | _, .nil, c => c
  | _, .snoc E e, c => e.shift (E.shift c)

/-- The pairs after some effects, in their colours. -/
def Effects.pairs {q : ℕ} : {p : ℕ} → Effects q p → List (Fin q × Fin q) → List (Fin p × Fin p)
  | _, .nil, ps => ps
  | _, .snoc E e, ps => e.pairs (E.pairs ps)

/-- The effects of a path and the colouring of its source. -/
structure PathScanned (q : ℕ) (L : List PUnit.{u + 1}) where
  /-- The number of colours after the effects. -/
  count : ℕ
  /-- The effects. -/
  effects : Effects q count
  /-- The colouring of the list. -/
  colouring : NestColouring count L

/-- The scan of a path on open forests, the last layer first. -/
def pathScan {q : ℕ} : {L L' : List PUnit.{u + 1}} → Layers RibbonLayer L L' →
    NestColouring q L' → PathScanned q L
  | _, _, .nil _, c => ⟨q, .nil, c⟩
  | _, _, .cons f p, c =>
    ⟨(scanAct f (pathScan p c).colouring).count,
      (pathScan p c).effects.snoc (scanAct f (pathScan p c).colouring).effect,
      (scanAct f (pathScan p c).colouring).colouring⟩

/-- A scan with a coloured letter in front. -/
abbrev PathScanned.front {q : ℕ} {L : List PUnit.{u + 1}} (s : PathScanned q L) (a : Fin q)
    (x : PUnit.{u + 1}) : PathScanned q (x :: L) :=
  ⟨s.count, s.effects, (s.effects.shift a, s.colouring)⟩

/-- The state of a scan and pairs. -/
abbrev PathScanned.state {q : ℕ} {L : List PUnit.{u + 1}} (s : PathScanned q L)
    (ps : List (Fin q × Fin q)) : State L :=
  ⟨s.count, s.colouring, s.effects.pairs ps⟩

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The 1-cell of slots of some effects. -/
def Effects.hom {q : ℕ} : {p : ℕ} → Effects q p →
    (Forest.slots D.obj p ⟶ Forest.slots D.obj q)
  | _, .nil => 𝟙 _
  | _, .snoc E e => e.hom D ≫ E.hom

/-- Effects carry the colours present before them. -/
def Effects.carries {q : ℕ} : {p : ℕ} → (E : Effects q p) → (c : Fin q) →
    Forest.Carries (Forest.act D.mul p (E.shift c)) (Forest.act D.mul q c) (E.hom D)
  | _, .nil, _ => Forest.Carries.id _
  | _, .snoc E e, c => Forest.Carries.comp (e.carries D (E.shift c)) (E.carries c)

/-- Effects in front of pairs and dropped colours add their colours and pairs. -/
def Effects.dropIso {q : ℕ} : {p : ℕ} → (E : Effects q p) → (ps : List (Fin q × Fin q)) →
    (E.hom D ≫ pairsRun D ps ≫ Forest.dropAll D.counit q ≅
      pairsRun D (E.pairs ps) ≫ Forest.dropAll D.counit p)
  | _, .nil, _ => λ_ _
  | _, .snoc E e, ps => α_ _ _ _ ≪≫ whiskerLeftIso _ (E.dropIso ps) ≪≫ e.dropIso D (E.pairs ps)

/-- The 1-cell of a scan: the open forest and the effects. -/
abbrev PathScanned.value {q : ℕ} {L : List PUnit.{u + 1}} (s : PathScanned q L) :
    nest (letterValue D) L ⟶ Forest.slots D.obj q :=
  Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effects.hom D

/-- The cell of the scan of a path. -/
def pathOpenCell {q : ℕ} : {L L' : List PUnit.{u + 1}} → (p : Layers RibbonLayer L L') →
    (c : NestColouring q L') →
    BicatSquare (Forest.openForest D.mul D.unit (pathScan p c).count (pathScan p c).colouring)
      (Forest.openForest D.mul D.unit q c) (pathValue D p) ((pathScan p c).effects.hom D)
  | _, _, .nil _, _ => BicatSquare.idSides _
  | _, _, .cons f p, c =>
    BicatSquare.comp (scanActCell D f (pathScan p c).colouring) (pathOpenCell p c)

section TensorLeft

variable {M : Type u₁} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {l a b a' b' a'' b'' : M} {u : a ⟶ b} {v : a' ⟶ b'} {w' : a'' ⟶ b''}

/-- A square with an object put in front. -/
abbrev frontSquare (l : M) {f : a ⟶ a'} {g : b ⟶ b'} (s : BicatSquare u v f g) :
    BicatSquare (tensorHom (𝟙 l) u) (tensorHom (𝟙 l) v) (tensorHom (𝟙 l) f)
      (tensorHom (𝟙 l) g) :=
  compTensorLeft l f v ≪≫ tensorIso (Iso.refl _) s ≪≫ (compTensorLeft l u g).symm

/-- An object in front respects composites of squares. -/
theorem frontSquare_comp {f : a ⟶ a'} {g : b ⟶ b'} {f' : a' ⟶ a''} {g' : b' ⟶ b''}
    (s : BicatSquare u v f g) (t : BicatSquare v w' f' g') :
    frontSquare l (BicatSquare.comp s t) =
      BicatSquare.changeSides (compTensorLeft l f f') (compTensorLeft l g g')
        (BicatSquare.comp (frontSquare l s) (frontSquare l t)) := by
  have hT : ∀ {x y : M} {k k₁ k₂ : x ⟶ y} (η : k ⟶ k₁) (θ : k₁ ⟶ k₂),
      tensorHom₂ (𝟙 (𝟙 l)) (η ≫ θ) = tensorHom₂ (𝟙 (𝟙 l)) η ≫ tensorHom₂ (𝟙 (𝟙 l)) θ := by
    intro x y k k₁ k₂ η θ
    rw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp]
  have n₁ := Canon.HomFunctor.compTensorLeft_natural_right l f t.hom
  have n₂ := Canon.HomFunctor.compTensorLeft_natural_left l s.hom g'
  have e₁ : (compTensorLeft l (f ≫ f') w').hom ≫
      tensorHom₂ (𝟙 (𝟙 l)) (α_ f f' w').hom =
      (compTensorLeft l f f').inv ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (compTensorLeft l f' w').hom ≫ (compTensorLeft l f (f' ≫ w')).hom := by
    rw [← compTensorLeft_assoc l f f' w', inv_hom_whiskerRight_assoc]
  have e₂ : (compTensorLeft l f (v ≫ g')).hom ≫ tensorHom₂ (𝟙 (𝟙 l)) (α_ f v g').inv =
      _ ◁ (compTensorLeft l v g').inv ≫ (α_ _ _ _).inv ≫ (compTensorLeft l f v).hom ▷ _ ≫
        (compTensorLeft l (f ≫ v) g').hom := by
    refine (Iso.cancel_iso_hom_right _ _ (tensorIso (Iso.refl (𝟙 l)) (α_ f v g'))).1 ?_
    change ((compTensorLeft l f (v ≫ g')).hom ≫ tensorHom₂ (𝟙 (𝟙 l)) (α_ f v g').inv) ≫
        tensorHom₂ (𝟙 (𝟙 l)) (α_ f v g').hom = (_ ◁ (compTensorLeft l v g').inv ≫
      (α_ _ _ _).inv ≫ (compTensorLeft l f v).hom ▷ _ ≫ (compTensorLeft l (f ≫ v) g').hom) ≫
        tensorHom₂ (𝟙 (𝟙 l)) (α_ f v g').hom
    simp only [Category.assoc]
    rw [compTensorLeft_assoc l f v g', ← hT, Iso.inv_hom_id, Canon.HomFunctor.tensorHom₂_id,
      Category.comp_id, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  have e₃ : (compTensorLeft l (u ≫ g) g').hom ≫ tensorHom₂ (𝟙 (𝟙 l)) (α_ u g g').hom ≫
      (compTensorLeft l u (g ≫ g')).inv =
      (compTensorLeft l u g).inv ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (compTensorLeft l g g').hom := by
    rw [← cancel_epi ((compTensorLeft l u g).hom ▷ tensorHom (𝟙 l) g'),
      reassoc_of% (compTensorLeft_assoc l u g g'), Iso.hom_inv_id, Category.comp_id,
      hom_inv_whiskerRight_assoc]
  ext
  change (compTensorLeft l (f ≫ f') w').hom ≫ tensorHom₂ (𝟙 (𝟙 l))
      ((α_ f f' w').hom ≫ f ◁ t.hom ≫ (α_ f v g').inv ≫ s.hom ▷ g' ≫ (α_ u g g').hom) ≫
        (compTensorLeft l u (g ≫ g')).inv =
    (compTensorLeft l f f').inv ▷ _ ≫
      ((α_ _ _ _).hom ≫ _ ◁ ((compTensorLeft l f' w').hom ≫ tensorHom₂ (𝟙 (𝟙 l)) t.hom ≫
          (compTensorLeft l v g').inv) ≫ (α_ _ _ _).inv ≫
        ((compTensorLeft l f v).hom ≫ tensorHom₂ (𝟙 (𝟙 l)) s.hom ≫
          (compTensorLeft l u g).inv) ▷ _ ≫ (α_ _ _ _).hom) ≫
      _ ◁ (compTensorLeft l g g').hom
  simp only [hT, Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight]
  rw [reassoc_of% e₁, ← reassoc_of% n₁, reassoc_of% e₂, ← reassoc_of% n₂, e₃]

/-- An object in front of a square with identity sides. -/
theorem frontSquare_idSides :
    frontSquare l (BicatSquare.idSides u) =
      BicatSquare.changeSides (tensorId l a).symm (tensorId l b).symm
        (BicatSquare.idSides (tensorHom (𝟙 l) u)) := by
  ext
  have h₁ : (compTensorLeft l (𝟙 a) u).hom ≫ tensorHom₂ (𝟙 (𝟙 l)) (λ_ u).hom =
      (tensorId l a).hom ▷ _ ≫ (λ_ _).hom := by
    rw [← compTensorLeft_id_comp l u, hom_inv_whiskerRight_assoc]
  have h₂ : tensorHom₂ (𝟙 (𝟙 l)) (ρ_ u).inv ≫ (compTensorLeft l u (𝟙 b)).inv =
      (ρ_ _).inv ≫ _ ◁ (tensorId l b).inv := by
    refine (Iso.cancel_iso_hom_right _ _ (compTensorLeft l u (𝟙 b) ≪≫
      tensorIso (Iso.refl (𝟙 l)) (ρ_ u))).1 ?_
    change (tensorHom₂ (𝟙 (𝟙 l)) (ρ_ u).inv ≫ (compTensorLeft l u (𝟙 b)).inv) ≫
        (compTensorLeft l u (𝟙 b)).hom ≫ tensorHom₂ (𝟙 (𝟙 l)) (ρ_ u).hom =
      ((ρ_ _).inv ≫ _ ◁ (tensorId l b).inv) ≫
        (compTensorLeft l u (𝟙 b)).hom ≫ tensorHom₂ (𝟙 (𝟙 l)) (ρ_ u).hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [compTensorLeft_comp_id, ← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp,
      Iso.inv_hom_id, Canon.HomFunctor.tensorHom₂_id, Iso.inv_hom_id]
  change (compTensorLeft l (𝟙 a) u).hom ≫ tensorHom₂ (𝟙 (𝟙 l))
      ((λ_ u).hom ≫ (ρ_ u).inv) ≫ (compTensorLeft l u (𝟙 b)).inv =
    (tensorId l a).hom ▷ _ ≫ ((λ_ _).hom ≫ (ρ_ _).inv) ≫ _ ◁ (tensorId l b).inv
  rw [← Category.comp_id (𝟙 (𝟙 l)), Canon.HomFunctor.tensorHom₂_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂]

/-- A cell between two squares, read with an object in front which two actions carry along. -/
theorem frontConjugate {y : M} {ou : a ⟶ b} {ou' : a ⟶ b'} {f f' : a ⟶ a'}
    {F : b ⟶ y} {F' : b' ⟶ y} {oc : a' ⟶ y} {P : SymmetricMonoidalBicategoryData.tensorObj l b ⟶ b}
    {P' : SymmetricMonoidalBicategoryData.tensorObj l b' ⟶ b'}
    {R : SymmetricMonoidalBicategoryData.tensorObj l y ⟶ y}
    (e : BicatSquare P R (tensorHom (𝟙 l) F) F) (e' : BicatSquare P' R (tensorHom (𝟙 l) F') F')
    (s : BicatSquare ou oc f F) (s' : BicatSquare ou' oc f' F') (m : f ⟶ f')
    {g g' : SymmetricMonoidalBicategoryData.tensorObj l a ⟶
      SymmetricMonoidalBicategoryData.tensorObj l a'}
    (G : g ≅ tensorHom (𝟙 l) f) (G' : g' ≅ tensorHom (𝟙 l) f') :
    (BicatSquare.changeSides G.symm (Iso.refl F) (BicatSquare.paste (frontSquare l s) e)).inv ≫
        (G.hom ≫ tensorHom₂ (𝟙 (𝟙 l)) m ≫ G'.inv) ▷ (tensorHom (𝟙 l) oc ≫ R) ≫
        (BicatSquare.changeSides G'.symm (Iso.refl F')
          (BicatSquare.paste (frontSquare l s') e')).hom =
      ((α_ _ _ _).hom ≫ _ ◁ e.inv ≫ (α_ _ _ _).inv ≫ (compTensorLeft l ou F).hom ▷ R) ≫
        tensorHom₂ (𝟙 (𝟙 l)) (s.inv ≫ m ▷ oc ≫ s'.hom) ▷ R ≫
        ((compTensorLeft l ou' F').inv ▷ R ≫ (α_ _ _ _).hom ≫ _ ◁ e'.hom ≫ (α_ _ _ _).inv) := by
  have hT : ∀ {x x' : M} {k k₁ k₂ : x ⟶ x'} (η : k ⟶ k₁) (θ : k₁ ⟶ k₂),
      tensorHom₂ (𝟙 (𝟙 l)) (η ≫ θ) = tensorHom₂ (𝟙 (𝟙 l)) η ≫ tensorHom₂ (𝟙 (𝟙 l)) θ := by
    intro x x' k k₁ k₂ η θ
    rw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp]
  have hn := Canon.HomFunctor.compTensorLeft_natural_left l m oc
  simp only [BicatSquare.changeSides, BicatSquare.paste, frontSquare]
  generalize compTensorLeft l ou F = A, compTensorLeft l ou' F' = A', compTensorLeft l f oc = C,
    compTensorLeft l f' oc = C' at hn ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, hT,
    comp_whiskerRight, Category.assoc, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, inv_hom_whiskerRight_assoc]
  rw [associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc (tensorHom₂ (𝟙 (𝟙 l)) m ▷ tensorHom (𝟙 l) oc), hn]
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]

end TensorLeft

/-- Two cells with their drops, composed along a further 1-cell. -/
theorem scanBridge {B : Type u₁} [Bicategory.{w, v} B] {L L₁ L₂ Q n r I : B} {y : L ⟶ L₁}
    {p : L₁ ⟶ L₂} {oc : L₂ ⟶ Q} {os : L₁ ⟶ n} {E : n ⟶ Q} {ot : L ⟶ r} {e : r ⟶ n} {X : Q ⟶ I}
    {Y : n ⟶ I} {Z : r ⟶ I} (C : p ≫ oc ⟶ os ≫ E) (F : y ≫ os ⟶ ot ≫ e) (dI : E ≫ X ⟶ Y)
    (dJ : e ≫ Y ⟶ Z) :
    (α_ _ _ _).hom ≫ y ◁ ((α_ _ _ _).inv ≫ C ▷ X ≫ (α_ _ _ _).hom ≫ os ◁ dI) ≫
        ((α_ _ _ _).inv ≫ F ▷ Y ≫ (α_ _ _ _).hom ≫ ot ◁ dJ) =
      (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ y ◁ C ≫ (α_ _ _ _).inv ≫ F ▷ E ≫
          (α_ _ _ _).hom) ▷ X ≫ (α_ _ _ _).hom ≫
        ot ◁ ((α_ _ _ _).hom ≫ e ◁ dI ≫ dJ) := by
  calc _ = 𝟙 _ ⊗≫ y ◁ C ▷ X ⊗≫ ((y ≫ os) ◁ dI ≫ F ▷ Y) ⊗≫ ot ◁ dJ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {D}

/-- The scan of a path with a letter in front carries the colour of the letter. -/
theorem pathScan_lift (x : PUnit.{u + 1}) {q : ℕ} (a : Fin q) :
    ∀ {L L' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L') (c : NestColouring q L'),
      (⟨pathScan (p.lift x) (a, c), pathOpenCell D (p.lift x) (a, c)⟩ :
        Σ s : PathScanned q (x :: L), BicatSquare
          (Forest.openForest D.mul D.unit s.count s.colouring)
          (Forest.openForest D.mul D.unit q (L := x :: L') (a, c)) (pathValue D (p.lift x))
          (s.effects.hom D)) =
      ⟨(pathScan p c).front a x, BicatSquare.changeSides (p.evalLift _ _ x).symm (Iso.refl _)
        (Forest.liftCellMap a ((pathScan p c).effects.carries D a) (pathOpenCell D p c))⟩
  | _, _, .nil _, c => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [pathOpenCell, pathScan, Layers.evalLift, Effects.carries, Iso.symm_symm_eq]
    change BicatSquare.idSides _ = BicatSquare.changeSides _ _
      (BicatSquare.paste (frontSquare D.obj (BicatSquare.idSides _)) (Forest.Carries.id _))
    rw [frontSquare_idSides, Forest.Carries.id, BicatSquare.paste_changeSides,
      BicatSquare.paste_idSides]
    ext
    simp [BicatSquare.changeSides, Effects.hom]
    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _).symm)
  | _, _, .cons f p, c => by
    let step : (Σ s : PathScanned q (x :: _), BicatSquare
          (Forest.openForest D.mul D.unit s.count s.colouring)
          (Forest.openForest D.mul D.unit q (L := x :: _) (a, c)) (pathValue D (p.lift x))
          (s.effects.hom D)) →
        (Σ s : PathScanned q (x :: _), BicatSquare
          (Forest.openForest D.mul D.unit s.count s.colouring)
          (Forest.openForest D.mul D.unit q (L := x :: _) (a, c))
          (pathValue D ((Layers.cons f p).lift x)) (s.effects.hom D)) :=
      fun z => ⟨⟨(scanAct (.cons x f) z.1.colouring).count,
          z.1.effects.snoc (scanAct (.cons x f) z.1.colouring).effect,
          (scanAct (.cons x f) z.1.colouring).colouring⟩,
        BicatSquare.comp (scanActCell D (.cons x f) z.1.colouring) z.2⟩
    refine (congrArg step (pathScan_lift x a p c)).trans ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    change BicatSquare.comp (BicatSquare.paste (frontSquare D.obj
        (scanActCell D f (pathScan p c).colouring))
        ((scanAct f (pathScan p c).colouring).effect.carries D _))
      (BicatSquare.changeSides _ _ (BicatSquare.paste (frontSquare D.obj _) _)) =
      BicatSquare.changeSides _ _ (BicatSquare.paste (frontSquare D.obj
        (BicatSquare.comp _ _)) (BicatSquare.changeSides (compTensorLeft D.obj _ _) (Iso.refl _)
          (BicatSquare.comp _ _)))
    rw [frontSquare_comp, BicatSquare.paste_changeSides]
    erw [BicatSquare.comp_paste, BicatSquare.comp_changeSides_right,
      BicatSquare.changeSides_changeSides]
    congr 1 <;> ext <;> simp [Layers.evalLift]
    exact (Category.comp_id _).symm

/-- The scan of a path in a state is its scan on open forests. -/
theorem pathScan_state {q : ℕ} : ∀ {L L' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L')
    (c : NestColouring q L') (ps : List (Fin q × Fin q)),
    (⟨scanPath p ⟨q, c, ps⟩, pathCell D p ⟨q, c, ps⟩⟩ :
      Σ s : State L, pathValue D p ≫ (⟨q, c, ps⟩ : State L').value D ≅ s.value D) =
      ⟨(pathScan p c).state ps,
        (α_ _ _ _).symm ≪≫ whiskerRightIso (pathOpenCell D p c) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((pathScan p c).effects.dropIso D ps)⟩
  | _, _, .nil _, c, ps => by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    change (λ_ _).hom = (α_ _ _ _).inv ≫ ((λ_ _).hom ≫ (ρ_ _).inv) ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (λ_ _).hom
    simp
  | _, _, .cons f p, c, ps => by
    let step : (Σ s : State _, pathValue D p ≫ (⟨q, c, ps⟩ : State _).value D ≅ s.value D) →
        (Σ s : State _, pathValue D (Layers.cons f p) ≫ (⟨q, c, ps⟩ : State _).value D ≅
          s.value D) :=
      fun z => ⟨scanState f z.1, α_ _ _ _ ≪≫ whiskerLeftIso _ z.2 ≪≫ stateCell D f z.1⟩
    refine (congrArg step (pathScan_state p c ps)).trans ?_
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    exact scanBridge (pathOpenCell D p c).hom
      (scanActCell D f (pathScan p c).colouring).hom ((pathScan p c).effects.dropIso D ps).hom
      ((scanAct f (pathScan p c).colouring).effect.dropIso D ((pathScan p c).effects.pairs ps)).hom

/-- A cell of paths between the scanned open forests. -/
def openConjugate {q : ℕ} {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    (m : pathValue D p ⟶ pathValue D p') (c : NestColouring q L') :
    (pathScan p c).value D ⟶ (pathScan p' c).value D :=
  (pathOpenCell D p c).inv ≫ m ▷ _ ≫ (pathOpenCell D p' c).hom

/-- A scanned open forest with a letter in front: the circle tensored, then the colour acting. -/
def frontIso {q : ℕ} {L : List PUnit.{u + 1}} (s : PathScanned q L) (a : Fin q)
    (x : PUnit.{u + 1}) :
    (s.front a x).value D ≅
      tensorHom (𝟙 D.obj) (s.value D) ≫ Forest.act D.mul q a :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (s.effects.carries D a).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft D.obj _ _) _

/-- A cell of scanned open forests with a letter in front. -/
def frontCell {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}
    (z : s.value D ⟶ s'.value D) (a : Fin q) (x : PUnit.{u + 1}) :
    (s.front a x).value D ⟶ (s'.front a x).value D :=
  (frontIso s a x).hom ≫ tensorHom₂ (𝟙 (𝟙 D.obj)) z ▷ _ ≫ (frontIso s' a x).inv

/-- A cell of scanned open forests as a cell of states. -/
def stateStep {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}
    (z : s.value D ⟶ s'.value D) (ps : List (Fin q × Fin q)) :
    (s.state ps).value D ⟶ (s'.state ps).value D :=
  _ ◁ (s.effects.dropIso D ps).inv ≫ (α_ _ _ _).inv ≫ z ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (s'.effects.dropIso D ps).hom

/-- A cell of paths is tracked once it is followed on open forests in a class which is closed
under letters in front and gives steps of states. -/
theorem tracked_of_open {S : StepClass.{w, v, u₁, u} D}
    (O : ∀ {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L},
      (s.value D ⟶ s'.value D) → Prop)
    (hfront : ∀ {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}
      {z : s.value D ⟶ s'.value D} (a : Fin q) (x : PUnit.{u + 1}), O z → O (frontCell z a x))
    (hstate : ∀ {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}
      {z : s.value D ⟶ s'.value D} (ps : List (Fin q × Fin q)), O z →
        S (s.state ps) (s'.state ps) (stateStep z ps))
    {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    {m : pathValue D p ⟶ pathValue D p'}
    (hm : ∀ (q : ℕ) (c : NestColouring q L'), O (openConjugate m c)) : Tracked S m := by
  intro K
  induction K generalizing L L' with
  | nil =>
    rintro ⟨q, c, ps⟩
    have key : ∀ (zp : Σ s : State L,
          pathValue D p ≫ (⟨q, c, ps⟩ : State L').value D ≅ s.value D)
        (zq : Σ s : State L,
          pathValue D p' ≫ (⟨q, c, ps⟩ : State L').value D ≅ s.value D),
        zp = ⟨(pathScan p c).state ps, (α_ _ _ _).symm ≪≫
            whiskerRightIso (pathOpenCell D p c) _ ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso _ ((pathScan p c).effects.dropIso D ps)⟩ →
        zq = ⟨(pathScan p' c).state ps, (α_ _ _ _).symm ≪≫
            whiskerRightIso (pathOpenCell D p' c) _ ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso _ ((pathScan p' c).effects.dropIso D ps)⟩ →
        S zp.1 zq.1 (zp.2.inv ≫ m ▷ _ ≫ zq.2.hom) := by
      rintro _ _ rfl rfl
      convert hstate ps (hm q c) using 1
      simp [stateStep, openConjugate, State.value]
    exact key _ _ (pathScan_state p c ps) (pathScan_state p' c ps)
  | cons x K ih =>
    refine ih fun q c => ?_
    obtain ⟨a, c⟩ := c
    have key : ∀ (zp : Σ s : PathScanned q (x :: L), BicatSquare
          (Forest.openForest D.mul D.unit s.count s.colouring)
          (Forest.openForest D.mul D.unit q (L := x :: L') (a, c)) (pathValue D (p.lift x))
          (s.effects.hom D))
        (zq : Σ s : PathScanned q (x :: L), BicatSquare
          (Forest.openForest D.mul D.unit s.count s.colouring)
          (Forest.openForest D.mul D.unit q (L := x :: L') (a, c)) (pathValue D (p'.lift x))
          (s.effects.hom D)),
        zp = ⟨(pathScan p c).front a x, BicatSquare.changeSides (p.evalLift _ _ x).symm
          (Iso.refl _)
          (Forest.liftCellMap a ((pathScan p c).effects.carries D a) (pathOpenCell D p c))⟩ →
        zq = ⟨(pathScan p' c).front a x, BicatSquare.changeSides (p'.evalLift _ _ x).symm
          (Iso.refl _)
          (Forest.liftCellMap a ((pathScan p' c).effects.carries D a) (pathOpenCell D p' c))⟩ →
        O (zp.2.inv ≫ liftOneCell x m ▷ _ ≫ zq.2.hom) := by
      rintro _ _ rfl rfl
      convert hfront a x (hm q c) using 1
      have h := frontConjugate (R := Forest.act D.mul q a)
        ((pathScan p c).effects.carries D a) ((pathScan p' c).effects.carries D a)
        (pathOpenCell D p c) (pathOpenCell D p' c) m
        (p.evalLift (letterValue D) (fun g => layerValue D g) x)
        (p'.evalLift (letterValue D) (fun g => layerValue D g) x)
      refine h.trans ?_
      simp only [frontCell, frontIso, openConjugate, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
        Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
        whiskerRightIso_inv, Category.assoc]
    exact key _ _ (pathScan_lift x a p c) (pathScan_lift x a p' c)

end BordismPresentation.Push
