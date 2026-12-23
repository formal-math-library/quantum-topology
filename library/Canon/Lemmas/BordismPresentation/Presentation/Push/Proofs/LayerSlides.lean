/-
A reading of a 1-cell slides past a path once it slides past each of its layers.
-/
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Elbows
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Slides
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Layers

/-!
# Layers slide past later layers

The exchange of the squares of a 1-cell past a concatenation is composed of the exchanges past
its two parts, and that past the empty path is a comparison of unitors.  So a family of squares
slides in a congruence as soon as it slides past each single layer.

## Main results

* `Canon.SymmetricMonoidalComputad.LayerReading.exchange_append`: the exchange past a
  concatenation.
* `Canon.SymmetricMonoidalComputad.LayerReading.mem_exchange_of_layers`: sliding past single
  layers suffices.
* `BordismPresentation.Push.slides_generator`: the generators slide.
-/

universe w v u t g

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

/-- The interchange with a composite in the second factor is the composite of the
interchanges. -/
theorem SymmetricMonoidalBicategoryData.interchange_comp {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategoryData B] {a a' b b' b'' : B} (f : a ⟶ a') (g : b ⟶ b')
    (g' : b' ⟶ b'') :
    tensorHom f (𝟙 b) ◁ (compTensorLeft a' g g').hom ≫ (interchange f (g ≫ g')).hom =
      ((α_ _ _ _).inv ≫ (interchange f g).hom ▷ tensorHom (𝟙 a') g' ≫ (α_ _ _ _).hom ≫
        tensorHom (𝟙 a) g ◁ (interchange f g').hom ≫ (α_ _ _ _).inv) ≫
        (compTensorLeft a g g').hom ▷ tensorHom f (𝟙 b'') := by
  have hT : ∀ {x x' : B} (k : x ⟶ x'),
      (BicatSquare.tensor (BicatSquare.idSides f) (BicatSquare.id k)) =
        (interchange f k).symm := fun k => by
    ext
    simp [BicatSquare.tensor]
  have h₁ := BicatSquare.tensor_comp (BicatSquare.idSides f) (BicatSquare.idSides f)
    (BicatSquare.id g) (BicatSquare.id g')
  have h₂ := BicatSquare.IsNatural.tensor
    (BicatSquare.isNatural_idSides_comp (BicatSquare.idSides f))
    (BicatSquare.isNatural_refl (BicatSquare.id (g ≫ g')))
  rw [← BicatSquare.id_comp, h₁, BicatSquare.id_comp, hT, hT, hT] at h₂
  have h := (BicatSquare.isNatural_changeSides _ _ _).trans h₂
  simp only [BicatSquare.IsNatural, Iso.symm_hom, Iso.comp_inv_eq] at h
  refine (cancel_epi (BicatSquare.comp (interchange f g).symm (interchange f g').symm).hom).1 ?_
  rw [← Category.assoc]
  refine h.symm.trans ?_
  rw [← Category.assoc]
  refine (Category.id_comp _).symm.trans (congrArg (fun z => z ≫ _) ?_)
  generalize interchange f g = I
  generalize interchange f g' = J
  simp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]

/-- The interchange with an identity in the second factor is the comparison of unitors. -/
theorem SymmetricMonoidalBicategoryData.interchange_id_right {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategoryData B] {a a' : B} (f : a ⟶ a') (b : B) :
    tensorHom f (𝟙 b) ◁ (tensorId a' b).inv ≫ (interchange f (𝟙 b)).hom =
      ((ρ_ (tensorHom f (𝟙 b))).hom ≫ (λ_ _).inv) ≫
        (tensorId a b).inv ▷ tensorHom f (𝟙 b) := by
  have hr : tensorHom f (𝟙 b) ◁ (tensorId a' b).inv ≫ (tensorComp f (𝟙 b) (𝟙 a') (𝟙 b)).hom ≫
      tensorHom₂ (ρ_ f).hom (λ_ (𝟙 b)).hom = (ρ_ (tensorHom f (𝟙 b))).hom := by
    rw [unitors_equal, show tensorHom₂ (ρ_ f).hom (ρ_ (𝟙 b)).hom =
      tensor.map₂ (ρ_ (f ×ₘ 𝟙 b : (a, b) ⟶ (a', b))).hom from rfl, tensor.map₂_right_unitor]
    simp
  have hl : (tensorId a b).inv ▷ tensorHom f (𝟙 b) ≫ (tensorComp (𝟙 a) (𝟙 b) f (𝟙 b)).hom ≫
      tensorHom₂ (λ_ f).hom (λ_ (𝟙 b)).hom = (λ_ (tensorHom f (𝟙 b))).hom := by
    rw [show tensorHom₂ (λ_ f).hom (λ_ (𝟙 b)).hom =
      tensor.map₂ (λ_ (f ×ₘ 𝟙 b : (a, b) ⟶ (a', b))).hom from rfl, tensor.map₂_left_unitor]
    simp
  have hl' : (λ_ (tensorHom f (𝟙 b))).inv ≫ (tensorId a b).inv ▷ tensorHom f (𝟙 b) =
      tensorHom₂ (λ_ f).inv (λ_ (𝟙 b)).inv ≫ (tensorComp (𝟙 a) (𝟙 b) f (𝟙 b)).inv := by
    rw [Iso.inv_comp_eq, ← hl]
    simp only [Category.assoc]
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp (λ_ f).hom (λ_ f).inv (λ_ (𝟙 b)).hom
      (λ_ (𝟙 b)).inv)]
    simp only [Iso.hom_inv_id, HomFunctor.tensorHom₂_id, Category.id_comp, Category.comp_id]
  change _ ≫ (tensorComp _ _ _ _).hom ≫
      tensorHom₂ ((ρ_ f).hom ≫ (λ_ f).inv) ((λ_ (𝟙 b)).hom ≫ (ρ_ (𝟙 b)).inv) ≫
        (tensorComp _ _ _ _).inv = _
  rw [← unitors_inv_equal, HomFunctor.tensorHom₂_comp, Category.assoc, reassoc_of% hr,
    Category.assoc, hl']

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {x y : Word O} {f : x.eval obj ⟶ y.eval obj}

/-- The exchange past the empty path is the comparison of unitors. -/
theorem exchange_nil {m : List O} {p : Layers G (x.flatten m) (y.flatten m)}
    (s : BicatSquare (x.reading obj m) (y.reading obj m) (tensorHom f (𝟙 (nest obj m)))
      (p.eval obj layerHom)) :
    (exchange s s (Layers.nil (G := G) m)).hom =
      _ ◁ eqToHom (congrArg (Layers.eval obj layerHom) (y.liftLayers_nil (G := G) m)) ≫
        (ρ_ (p.eval obj layerHom)).hom ≫ (λ_ _).inv ≫
          eqToHom (congrArg (Layers.eval obj layerHom) (x.liftLayers_nil (G := G) m)).symm ▷ _ := by
  refine (BicatSquare.IsNatural.eq_transport (x.readingInverse obj m) ?_).symm
  rw [Word.slide_eq_nil y (Layers.nil (G := G) m) rfl,
    Word.slide_eq_nil x (Layers.nil (G := G) m) rfl,
    BicatSquare.comp_changeSides_right, BicatSquare.comp_changeSides_left]
  refine ((BicatSquare.isNatural_comp_idSides s).trans
    (BicatSquare.isNatural_idSides_comp s).inv_cells).changeSides ?_ ?_
  · simpa [tensorIso_refl] using interchange_id_right f (nest obj m)
  · simp

/-- The exchange past a concatenation is the exchange past its first part, then that past its
second. -/
theorem exchange_append {m m' m'' : List O} {p : Layers G (x.flatten m) (y.flatten m)}
    {p' : Layers G (x.flatten m') (y.flatten m')}
    {p'' : Layers G (x.flatten m'') (y.flatten m'')}
    (s : BicatSquare (x.reading obj m) (y.reading obj m) (tensorHom f (𝟙 (nest obj m)))
      (p.eval obj layerHom))
    (s' : BicatSquare (x.reading obj m') (y.reading obj m') (tensorHom f (𝟙 (nest obj m')))
      (p'.eval obj layerHom))
    (s'' : BicatSquare (x.reading obj m'') (y.reading obj m'')
      (tensorHom f (𝟙 (nest obj m''))) (p''.eval obj layerHom))
    (q : Layers G m m') (r : Layers G m' m'') :
    (exchange s s'' (q.append r)).hom =
      _ ◁ (eqToHom (congrArg (Layers.eval obj layerHom) (y.liftLayers_append q r)) ≫
          (Layers.evalAppend obj layerHom (y.liftLayers q) (y.liftLayers r)).hom) ≫
        (α_ _ _ _).inv ≫ (exchange s s' q).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (exchange s' s'' r).hom ≫ (α_ _ _ _).inv ≫
        ((Layers.evalAppend obj layerHom (x.liftLayers q) (x.liftLayers r)).inv ≫
          eqToHom (congrArg (Layers.eval obj layerHom) (x.liftLayers_append q r).symm)) ▷ _ := by
  refine (BicatSquare.IsNatural.eq_transport (x.readingInverse obj m) ?_).symm
  rw [Word.slide_append y q r _ rfl, Word.slide_append x q r _ rfl,
    BicatSquare.comp_changeSides_right, BicatSquare.comp_changeSides_left]
  have hn := (((BicatSquare.isNatural_comp_assoc s (y.slide obj layerHom q)
      (y.slide obj layerHom r)).inv_cells).trans
    (((isNatural_exchange s s' q).comp (BicatSquare.isNatural_refl (y.slide obj layerHom r))).trans
    ((BicatSquare.isNatural_comp_assoc (x.slide obj layerHom q) s'
      (y.slide obj layerHom r)).trans
    (((BicatSquare.isNatural_refl (x.slide obj layerHom q)).comp
        (isNatural_exchange s' s'' r)).trans
      (BicatSquare.isNatural_comp_assoc (x.slide obj layerHom q) (x.slide obj layerHom r)
        s'').inv_cells))))
  refine hn.changeSides ?_ ?_
  · have hN := HomFunctor.interchange_natural f
      (Layers.evalAppend obj layerHom q r).inv (a := x.eval obj)
    have hC := interchange_comp f (q.eval obj layerHom) (r.eval obj layerHom)
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso_refl,
      Iso.trans_refl, Iso.symm_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight,
      Category.assoc, Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
      Category.comp_id] at hN hC ⊢
    erw [hN, reassoc_of% hC]
    rfl
  · simp

variable {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}
  (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
  {p : ∀ m : List O, Layers G (x.flatten m) (y.flatten m)}
  (s : ∀ m : List O, BicatSquare (x.reading obj m) (y.reading obj m)
    (tensorHom f (𝟙 (nest obj m))) ((p m).eval obj layerHom))

include h

/-- Squares slide past every path in a congruence containing their exchanges with single
layers. -/
theorem mem_exchange_of_layers
    (hs : ∀ {m m' : List O} (l : Layer G m m'),
      P (p := (p m).append (y.liftLayers (Layers.single l)))
        (q := (x.liftLayers (Layers.single l)).append (p m'))
        ((p m).evalAppend obj layerHom _ ≪≫ exchange (s m) (s m') (Layers.single l) ≪≫
          ((x.liftLayers (Layers.single l)).evalAppend obj layerHom (p m')).symm))
    {m m' : List O} (q : Layers G m m') :
    P (p := (p m).append (y.liftLayers q)) (q := (x.liftLayers q).append (p m'))
      ((p m).evalAppend obj layerHom (y.liftLayers q) ≪≫ exchange (s m) (s m') q ≪≫
        ((x.liftLayers q).evalAppend obj layerHom (p m')).symm) := by
  induction q with
  | nil m =>
    have hq := h.trans (h.prependPath (p m) (h.eqToIso (y.liftLayers_nil (G := G) m)))
      (h.trans (h.symm (h.mem_unitor_comparison (p := p m)
          ((λ_ _) ≪≫ (ρ_ _).symm) rfl))
        (h.append (p m) (h.eqToIso (x.liftLayers_nil (G := G) m).symm)))
    convert hq using 1
    ext
    simp [exchange_nil]
  | @cons m m₁ m' l r ih =>
    let q := Layers.single l
    have hq := h.trans
        (h.eqToIso ((congrArg (p m).append (y.liftLayers_append q r)).trans
          (Layers.append_assoc (p m) (y.liftLayers q) (y.liftLayers r)).symm))
      (h.trans (h.append (y.liftLayers r) (hs l))
        (h.trans (h.eqToIso (Layers.append_assoc (x.liftLayers q) (p m₁) (y.liftLayers r)))
          (h.trans (h.prependPath (x.liftLayers q) ih)
            (h.eqToIso ((Layers.append_assoc (x.liftLayers q) (x.liftLayers r) (p m')).symm.trans
              (congrArg (·.append (p m')) (x.liftLayers_append q r)).symm)))))
    refine (congrArg (fun i => P (p := (p m).append (y.liftLayers (q.append r)))
      (q := (x.liftLayers (q.append r)).append (p m')) i) (Iso.ext ?_)).mpr hq
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [exchange_append (s m) (s m₁) (s m') q r]
    generalize y.liftLayers_append q r = ey
    generalize x.liftLayers_append q r = ex
    generalize exchange (s m) (s m₁) q = E₁
    generalize exchange (s m₁) (s m') r = E₂
    revert ey ex
    generalize y.liftLayers (q.append r) = Y, x.liftLayers (q.append r) = X
    intro ey ex
    subst ey ex
    have h₁ := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (p m) (y.liftLayers q)
      (y.liftLayers r)
    have h₂ := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (x.liftLayers q) (p m₁)
      (y.liftLayers r)
    have h₃ := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (x.liftLayers q)
      (x.liftLayers r) (p m')
    have h₁' : ((p m).evalAppend obj layerHom ((y.liftLayers q).append (y.liftLayers r))).hom ≫
          _ ◁ ((y.liftLayers q).evalAppend obj layerHom (y.liftLayers r)).hom ≫ (α_ _ _ _).inv =
        eqToHom (congrArg (Layers.eval obj layerHom)
            (Layers.append_assoc (p m) (y.liftLayers q) (y.liftLayers r)).symm) ≫
          (((p m).append (y.liftLayers q)).evalAppend obj layerHom (y.liftLayers r)).hom ≫
          ((p m).evalAppend obj layerHom (y.liftLayers q)).hom ▷ _ := by
      rw [← cancel_mono (α_ _ _ _).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← h₁,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h₃' : (α_ _ _ _).inv ≫
          ((x.liftLayers q).evalAppend obj layerHom (x.liftLayers r)).inv ▷ _ ≫
          (((x.liftLayers q).append (x.liftLayers r)).evalAppend obj layerHom (p m')).inv =
        _ ◁ ((x.liftLayers r).evalAppend obj layerHom (p m')).inv ≫
          ((x.liftLayers q).evalAppend obj layerHom ((x.liftLayers r).append (p m'))).inv ≫
          eqToHom (congrArg (Layers.eval obj layerHom)
            (Layers.append_assoc (x.liftLayers q) (x.liftLayers r) (p m')).symm) := by
      rw [← cancel_mono (eqToHom (congrArg (Layers.eval obj layerHom)
          (Layers.append_assoc (x.liftLayers q) (x.liftLayers r) (p m'))) ≫
        ((x.liftLayers q).evalAppend obj layerHom ((x.liftLayers r).append (p m'))).hom ≫
        _ ◁ ((x.liftLayers r).evalAppend obj layerHom (p m')).hom)]
      conv_lhs => rw [h₃]
      simp
    simp only [CategoryTheory.eqToIso.hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.trans_hom, Iso.symm_hom, Category.id_comp, Category.comp_id, eqToHom_refl,
      comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc, q] at h₁' h₂ h₃' ⊢
    rw [reassoc_of% h₁', h₃', reassoc_of% h₂]
    simp

end SymmetricMonoidalComputad.LayerReading

end Canon

namespace BordismPresentation.Push

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers IsLayerCongruence)
open Canon.SymmetricMonoidalComputad (Word Sentence PathReading LayerReading)

attribute [local instance] Canon.Bridge.symMon

noncomputable section

universe u₁

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The generators of the left frame, and the copants which it replaces. -/
inductive FrameHom : Word PUnit.{u + 1} → Word PUnit.{u + 1} → Type u
  /-- The pants. -/
  | pants : FrameHom (.tensor circle circle) circle
  /-- A pair. -/
  | pair : FrameHom .unit (.tensor circle circle)
  /-- The copants. -/
  | copants : FrameHom circle (.tensor circle circle)

/-- The value of a generator of the left frame. -/
@[reducible]
def frameValue : {a b : Word PUnit.{u + 1}} → FrameHom a b →
    (a.eval (letterValue D) ⟶ b.eval (letterValue D))
  | _, _, .pants => D.mul
  | _, _, .pair => D.unit ≫ D.comul
  | _, _, .copants => D.comul

/-- The readings of the generators of the left frame. -/
def frameGenerator (hR : D.RigidityLaw) : {a b : Word PUnit.{u + 1}} → (g : FrameHom a b) →
    PathReading (letterValue D) RibbonLayer (fun f => layerValue D f) a b (frameValue D g)
  | _, _, .pants => pantsReading D
  | _, _, .pair => pairReading D
  | _, _, .copants => .ofIso (MappingClass.leftFrameIso D hR).symm (frameReading D)

variable (P : ∀ {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'},
    (p.eval (letterValue D) (fun f => layerValue D f) ≅
      q.eval (letterValue D) (fun f => layerValue D f)) → Prop)

/-- A congruence has the interchanges of a reading when it contains its exchange with each single
layer. -/
def HasInterchanges {a b : Word PUnit.{u + 1}}
    {g : a.eval (letterValue D) ⟶ b.eval (letterValue D)}
    (r : PathReading (letterValue D) RibbonLayer (fun f => layerValue D f) a b g) : Prop :=
  ∀ {m m' : List PUnit.{u + 1}} (l : Layer RibbonLayer m m'),
    P (p := (r.path m).append (b.liftLayers (Layers.single l)))
      (q := (a.liftLayers (Layers.single l)).append (r.path m'))
      ((r.path m).evalAppend (letterValue D) (fun f => layerValue D f) _ ≪≫
        LayerReading.exchange (r.square m) (r.square m') (Layers.single l) ≪≫
          ((a.liftLayers (Layers.single l)).evalAppend (letterValue D) (fun f => layerValue D f)
            (r.path m')).symm)

variable {P}

/-- The reading of the sentences of the left frame. -/
abbrev frameSentenceReading (hR : D.RigidityLaw) :
    LayerReading (letterValue D) (fun g => frameValue D g) RibbonLayer (fun f => layerValue D f) :=
  .ofGenerators (fun g => (frameGenerator D hR g).path) (fun g => (frameGenerator D hR g).square)

/-- The left frame as a sentence. -/
abbrev frameSentence : Sentence FrameHom.{u} circle (.tensor circle circle) :=
  .comp (.rightUnitor circle) (.comp (.tensor (.id circle) (.of .pair))
    (.comp (.assocInv circle circle circle) (.tensor (.of .pants) (.id circle))))

/-- The reading of the left frame is that of its sentence. -/
theorem pathReading_frameSentence (hR : D.RigidityLaw) :
    (frameSentenceReading D hR).pathReading frameSentence = frameReading D :=
  rfl

/-- The copants are matched with their frame, by no move. -/
theorem isMatched_leftFrame (hR : D.RigidityLaw)
    (h : IsLayerCongruence (obj := letterValue D) (hom := fun f => layerValue D f) P) :
    (frameSentenceReading D hR).IsMatched P (f := frameSentence) (g := .of .copants)
      (MappingClass.leftFrameIso D hR) :=
  LayerReading.isMatched_of_pathReading _ (pathReading_frameSentence D hR) rfl fun l =>
    ⟨Iso.refl _, h.refl _, BicatSquare.isNatural_changeSides ((frameReading D).square l) _ _⟩

/-- The pants, the pair and the copants slide once the interchanges of pants and pairs with
single layers are in the congruence. -/
theorem slides_frameHom (hR : D.RigidityLaw)
    (h : IsLayerCongruence (obj := letterValue D) (hom := fun f => layerValue D f) P)
    (hpants : HasInterchanges D P (pantsReading D)) (hpair : HasInterchanges D P (pairReading D))
    {a b : Word PUnit.{u + 1}} (g : FrameHom a b) :
    (frameSentenceReading D hR).Slides P (.of g) := by
  have hm : (frameSentenceReading D hR).Slides P (.of .pants) := fun q =>
    LayerReading.mem_exchange_of_layers h (pantsReading D).square hpants q
  have hp : (frameSentenceReading D hR).Slides P (.of .pair) := fun q =>
    LayerReading.mem_exchange_of_layers h (pairReading D).square hpair q
  cases g with
  | pants => intro m m' q; exact hm q
  | pair => intro m m' q; exact hp q
  | copants =>
    intro m m' q
    have hi : (frameSentenceReading D hR).Slides P (.id circle) := LayerReading.slides_id h circle
    have hr : (frameSentenceReading D hR).Slides P (.rightUnitor circle) :=
      LayerReading.slides_rightUnitor h circle
    have ha : (frameSentenceReading D hR).Slides P (.assocInv circle circle circle) :=
      LayerReading.slides_assocInv h circle circle circle
    have hf : (frameSentenceReading D hR).Slides P frameSentence := LayerReading.Slides.comp h hr
      (LayerReading.Slides.comp h (LayerReading.Slides.tensor h hi hp)
        (LayerReading.Slides.comp h ha (LayerReading.Slides.tensor h hm hi)))
    exact LayerReading.Slides.of_isMatched h (isMatched_leftFrame D hR h) hf q

/-- Every generator slides once the interchanges of pants, cups, caps and pairs with single
layers are in the congruence. -/
theorem slides_generator (hR : D.RigidityLaw)
    (h : IsLayerCongruence (obj := letterValue D) (hom := fun f => layerValue D f) P)
    (hpants : HasInterchanges D P (pantsReading D)) (hcup : HasInterchanges D P (cupReading D))
    (hcap : HasInterchanges D P (capReading D)) (hpair : HasInterchanges D P (pairReading D))
    {a b : Word PUnit.{u + 1}} (g : GeneratorHom a b) :
    (ribbonReading D hR).Slides P (.of g) := by
  cases g with
  | pants =>
    exact fun q => LayerReading.mem_exchange_of_layers h (pantsReading D).square hpants q
  | cup => exact fun q => LayerReading.mem_exchange_of_layers h (cupReading D).square hcup q
  | cap => exact fun q => LayerReading.mem_exchange_of_layers h (capReading D).square hcap q
  | copants => intro m m' q; exact slides_frameHom D hR h hpants hpair .copants q

end

end BordismPresentation.Push
