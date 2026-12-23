import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Slides
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.TwistedComposites
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModelSentences

/-!
# Closed 1-morphisms of the free fully dual pair

The adjoints of the evaluation are states, the coevaluation followed by a power of the Serre
automorphism, and such powers slide along the coevaluation. So a sentence in the four generators,
read between nested products of classes, is a composite of elbows, exchanges and powers of the
Serre automorphism. Every closed 1-morphism is then a product of circles of states.

## Main results

* `CobordismLow.FreeFramed.exists_iso_circles`: closed 1-morphisms are products of circles of
  states.
-/

namespace CobordismLow

open CategoryTheory MonoidalCategory Canon Canon.MonoidalElbows Canon.ClassCategory
open Canon.SymmetricMonoidalBicategoryData (tensorObj tensorHom unit)

namespace TwistedComposites

open Canon.SymmetricMonoidalComputad

universe w v u o

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {O : Type o}
  (obj : O → B) {a b : O} (S : ∀ x, (letterClass obj x ⟶ letterClass obj x) → Prop)
  (e : letterClass obj a ⊗ letterClass obj b ⟶ 𝟙_ (ClassCategory B))
  (c : 𝟙_ (ClassCategory B) ⟶ letterClass obj a ⊗ letterClass obj b)

/-- Read between nested products, a morphism between words is a composite of elbows, exchanges
and twists. -/
def IsRead {v w : Word O} (f : (⟨v.eval obj⟩ : ClassCategory B) ⟶ ⟨w.eval obj⟩) : Prop :=
  ∀ L, IsComposite (letterClass obj) S e c
    ((chart obj v L).inv ≫ f ▷ nest (letterClass obj) L ≫ (chart obj w L).hom)

variable {obj S e c}

/-- If an endomorphism of the first factor followed by one of the second fixes a coevaluation, the
second is a left inverse of the first moved along it. -/
theorem move_twist {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}
    {c : 𝟙_ C ⟶ X ⊗ Y} {f f' : X ⟶ X} {g : Y ⟶ Y} (hinv : f' ≫ f = 𝟙 X)
    (h : c ≫ f' ▷ Y ≫ X ◁ g = c) : c ≫ X ◁ g = c ≫ f ▷ Y :=
  calc c ≫ X ◁ g = c ≫ (f' ≫ f) ▷ Y ≫ X ◁ g := by
        rw [hinv, id_whiskerRight, Category.id_comp]
    _ = (c ≫ f' ▷ Y ≫ X ◁ g) ≫ f ▷ Y := by
        simp only [comp_whiskerRight, Category.assoc, whisker_exchange]
    _ = c ≫ f ▷ Y := by rw [h]

/-- What is equal to a composite is one. -/
theorem isComposite_of_eq {L L' : List O}
    {f g : nest (letterClass obj) L ⟶ nest (letterClass obj) L'} (h : f = g)
    (hg : IsComposite (letterClass obj) S e c g) : IsComposite (letterClass obj) S e c f :=
  h ▸ hg

/-- An identity is a composite. -/
theorem isComposite_of_eq_id {L : List O} {f : nest (letterClass obj) L ⟶ nest (letterClass obj) L}
    (h : f = 𝟙 _) : IsComposite (letterClass obj) S e c f :=
  isComposite_of_eq h (.exchange (.id L))

/-- Behind a word a composite stays a composite. -/
theorem isComposite_behind (u : Word O) : ∀ {L L' : List O}
    {p : nest (letterClass obj) L ⟶ nest (letterClass obj) L'},
    IsComposite (letterClass obj) S e c p →
    IsComposite (letterClass obj) S e c (L := u.flatten L) (L' := u.flatten L')
      ((chart obj u L).inv ≫ (⟨u.eval obj⟩ : ClassCategory B) ◁ p ≫ (chart obj u L').hom) := by
  induction u with
  | unit =>
    intro L L' p hp
    refine isComposite_of_eq ?_ hp
    change (λ_ _).inv ≫ 𝟙_ (ClassCategory B) ◁ p ≫ (λ_ _).hom = p
    simp
  | of x =>
    intro L L' p hp
    refine isComposite_of_eq ?_ (hp.cons x)
    change 𝟙 _ ≫ letterClass obj x ◁ p ≫ 𝟙 _ = _
    simp
  | tensor u v ihu ihv =>
    intro L L' p hp
    refine isComposite_of_eq ?_ (ihu (ihv hp))
    change ((α_ (⟨u.eval obj⟩ : ClassCategory B) ⟨v.eval obj⟩ _) ≪≫
        whiskerLeftIso _ (chart obj v L) ≪≫ chart obj u (v.flatten L)).inv ≫
        ((⟨u.eval obj⟩ : ClassCategory B) ⊗ ⟨v.eval obj⟩) ◁ p ≫
          ((α_ (⟨u.eval obj⟩ : ClassCategory B) ⟨v.eval obj⟩ _) ≪≫
            whiskerLeftIso _ (chart obj v L') ≪≫ chart obj u (v.flatten L')).hom = _
    simp

/-- Read morphisms compose. -/
theorem IsRead.comp {u v w : Word O} {f : (⟨u.eval obj⟩ : ClassCategory B) ⟶ ⟨v.eval obj⟩}
    {g : (⟨v.eval obj⟩ : ClassCategory B) ⟶ ⟨w.eval obj⟩} (hf : IsRead obj S e c f)
    (hg : IsRead obj S e c g) : IsRead obj S e c (f ≫ g) := fun L ↦
  isComposite_of_eq (by simp) ((hf L).comp (hg L))

/-- Read morphisms tensor. -/
theorem IsRead.tensor {u u' v v' : Word O}
    {f : (⟨u.eval obj⟩ : ClassCategory B) ⟶ ⟨u'.eval obj⟩}
    {g : (⟨v.eval obj⟩ : ClassCategory B) ⟶ ⟨v'.eval obj⟩} (hf : IsRead obj S e c f)
    (hg : IsRead obj S e c g) :
    IsRead obj S e c (v := .tensor u v) (w := .tensor u' v') (f ⊗ₘ g) := fun L ↦ by
  refine isComposite_of_eq (tensor_conj f g (chart obj v L) (chart obj v' L) (chart obj u _)
    (chart obj u' _)) ?_
  exact isComposite_of_eq (by simp) ((isComposite_behind u (hg L)).comp (hf (v'.flatten L)))

/-- The braiding of two words is read. -/
theorem isRead_braiding (u v : Word O) :
    IsRead obj S e c (v := .tensor u v) (w := .tensor v u)
      (β_ (⟨u.eval obj⟩ : ClassCategory B) ⟨v.eval obj⟩).hom := by
  induction u generalizing v with
  | unit =>
    exact fun L ↦ isComposite_of_eq_id (braiding_unit_conj (chart obj v L)).2
  | tensor u₁ u₂ ih₁ ih₂ =>
    intro L
    exact isComposite_of_eq (braiding_conj_left (chart obj u₂ L) (chart obj v L) (chart obj u₂ _)
      (chart obj v _) (chart obj u₁ _) (chart obj u₁ _) (chart obj u₁ _) (chart obj v _))
      ((isComposite_behind u₁ (ih₂ v L)).comp (ih₁ v (u₂.flatten L)))
  | of x =>
    induction v with
    | unit =>
      exact fun L ↦ isComposite_of_eq_id (braiding_unit_conj (chart obj (.of x) L)).1
    | tensor v₁ v₂ ih₁ ih₂ =>
      intro L
      exact isComposite_of_eq (braiding_conj_right (chart obj v₂ L) (chart obj v₁ _)
        (chart obj (.of x) _) (chart obj (.of x) _) (chart obj v₁ _) (chart obj (.of x) L)
        (chart obj v₂ _) (chart obj v₁ _))
        ((ih₁ (v₂.flatten L)).comp (isComposite_behind v₁ (ih₂ L)))
    | of y =>
      intro L
      refine isComposite_of_eq ?_ (.exchange (IsExchange.swap x y L))
      change ((α_ (letterClass obj x) (letterClass obj y) _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫
          Iso.refl _).inv ≫ (β_ (letterClass obj x) (letterClass obj y)).hom ▷ _ ≫
        ((α_ (letterClass obj y) (letterClass obj x) _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫
          Iso.refl _).hom = _
      simp [swap]

variable {G : SymmetricMonoidalComputad.{o}} {I : G.Interpretation B} {p q : G.Obj}
  {T : ∀ x, (letterClass I.obj x ⟶ letterClass I.obj x) → Prop}
  {ε : letterClass I.obj p ⊗ letterClass I.obj q ⟶ 𝟙_ (ClassCategory B)}
  {η : 𝟙_ (ClassCategory B) ⟶ letterClass I.obj p ⊗ letterClass I.obj q}

/-- Every sentence is read when the generators are. -/
theorem isRead_evalHom
    (hgen : ∀ {v w : Word G.Obj} (g : G.Hom v w),
      IsRead I.obj T ε η (v := v) (w := w) (cls (I.hom g))) :
    ∀ {v w : Word G.Obj} (s : Sentence G.Hom v w),
      IsRead I.obj T ε η (v := v) (w := w) (cls (I.evalHom s))
  | _, _, .of g => hgen g
  | _, _, .id v => fun L ↦ isComposite_of_eq (show (chart I.obj v L).inv ≫
      𝟙 _ ▷ nest (letterClass I.obj) L ≫ (chart I.obj v L).hom = 𝟙 _ by simp) (.exchange (.id _))
  | _, _, .idInv v => fun L ↦ isComposite_of_eq (show (chart I.obj v L).inv ≫
      𝟙 _ ▷ nest (letterClass I.obj) L ≫ (chart I.obj v L).hom = 𝟙 _ by simp) (.exchange (.id _))
  | _, _, .assoc u v w => fun L ↦ isComposite_of_eq_id
      (associator_conj (chart I.obj w L) (chart I.obj v _) (chart I.obj u _)).1
  | _, _, .assocInv u v w => fun L ↦ isComposite_of_eq_id
      (associator_conj (chart I.obj w L) (chart I.obj v _) (chart I.obj u _)).2
  | _, _, .leftUnitor u => fun L ↦ isComposite_of_eq_id (leftUnitor_conj (chart I.obj u L)).1
  | _, _, .leftUnitorInv u => fun L ↦ isComposite_of_eq_id (leftUnitor_conj (chart I.obj u L)).2
  | _, _, .rightUnitor u => fun L ↦ isComposite_of_eq_id (rightUnitor_conj (chart I.obj u L)).2
  | _, _, .rightUnitorInv u => fun L ↦ isComposite_of_eq_id (rightUnitor_conj (chart I.obj u L)).1
  | _, _, .braiding u v => isRead_braiding u v
  | _, _, .braidingInv u v => isRead_braiding v u
  | _, _, .comp f g => (isRead_evalHom hgen f).comp (isRead_evalHom hgen g)
  | _, _, .tensor f g => (isRead_evalHom hgen f).tensor (isRead_evalHom hgen g)

end TwistedComposites

namespace FreeFramed

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
open Canon.Bord2.Oriented (Point)

/-- The universal model as an interpretation of the generators. -/
abbrev universalValues : FreeFramed.presentation.toSymmetricMonoidalComputad.Interpretation
    presentation.Free :=
  (Free.universalModel (P := presentation)).toInterpretation

/-- The powers of the Serre automorphism on the positive letter, and on the negative letter what
moves to one of them along the coevaluation. -/
def serreTwist : ∀ x : Point,
    (letterClass universalValues.obj x ⟶ letterClass universalValues.obj x) → Prop
  | .plus => fun h ↦ ∃ n : ℤ, h = cls (universalData.serrePow n)
  | .minus => fun h ↦ ∃ n : ℤ,
      (cls universalData.coev : 𝟙_ (ClassCategory presentation.Free) ⟶
          letterClass universalValues.obj Point.plus ⊗ letterClass universalValues.obj Point.minus)
              ≫
            letterClass universalValues.obj Point.plus ◁ h =
        cls universalData.coev ≫ (cls (universalData.serrePow n) : letterClass universalValues.obj
          Point.plus ⟶ letterClass universalValues.obj Point.plus) ▷ letterClass universalValues.obj
              Point.minus

/-- A power of the Serre automorphism moves along the coevaluation to the negative letter. -/
theorem exists_serreTwist_minus (n : ℤ) :
    ∃ g, serreTwist Point.minus g ∧
      (cls universalData.coev : 𝟙_ (ClassCategory presentation.Free) ⟶
          letterClass universalValues.obj Point.plus ⊗ letterClass universalValues.obj Point.minus)
              ≫
            (cls (universalData.serrePow n) : letterClass universalValues.obj Point.plus ⟶ _) ▷
              letterClass universalValues.obj Point.minus =
        cls universalData.coev ≫ letterClass universalValues.obj Point.plus ◁ g := by
  let x := letterClass universalValues.obj Point.plus
  let y := letterClass universalValues.obj Point.minus
  let t : ℤ → (x ⟶ x) := fun m ↦ cls (universalData.serrePow m)
  let c : 𝟙_ (ClassCategory presentation.Free) ⟶ x ⊗ y := cls universalData.coev
  obtain ⟨g, -, -, -, -, hs⟩ := universalData.exists_slide_serrePow (-n)
  have h0 : (c ≫ (𝟙 x ⊗ₘ 𝟙 y)) ≫ (t (-n) ⊗ₘ cls g) = c ≫ (𝟙 x ⊗ₘ 𝟙 y) := (hs 0).elim cls_eq
  obtain ⟨i⟩ := universalData.nonempty_serrePow_add (-n) n
  have hinv : t (-n) ≫ t n = 𝟙 x :=
    (cls_eq i).trans (congrArg (fun m ↦ t m) (neg_add_cancel n))
  rw [id_tensorHom_id, Category.comp_id, MonoidalCategory.tensorHom_def] at h0
  have key : c ≫ x ◁ cls g = c ≫ t n ▷ y := TwistedComposites.move_twist hinv h0
  exact ⟨cls g, ⟨n, key⟩, key.symm⟩

/-- A closed 1-morphism of the free fully dual pair is, up to isomorphism, a product of circles
of states. -/
theorem exists_iso_circles (x : (unit : presentation.Free) ⟶ unit) :
    ∃ l : List ℤ, Nonempty
      (x ≅ l.foldr (fun n y ↦ (universalData.state n ≫ universalData.ev) ≫ y) (𝟙 unit)) := by
  let X := letterClass universalValues.obj Point.plus
  let Y := letterClass universalValues.obj Point.minus
  let ε : X ⊗ Y ⟶ 𝟙_ (ClassCategory presentation.Free) := cls universalData.ev
  let η : 𝟙_ (ClassCategory presentation.Free) ⟶ X ⊗ Y := cls universalData.coev
  let t : ℤ → (X ⟶ X) := fun n ↦ cls (universalData.serrePow n)
  have hadd : ∀ m n : ℤ, t m ≫ t n = t (m + n) := fun m n ↦
    (universalData.nonempty_serrePow_add m n).elim cls_eq
  -- the adjoints of the evaluation are twisted coevaluations
  have hstate : ∀ (n : ℤ) (L : List Point),
      TwistedComposites.IsComposite (letterClass universalValues.obj) serreTwist ε η
        (L := L) (L' := Point.plus :: Point.minus :: L)
        ((chart universalValues.obj .unit L).inv ≫
          (η ≫ (t n ⊗ₘ 𝟙 Y)) ▷ nest (letterClass universalValues.obj) L ≫
            (chart universalValues.obj (.tensor (.of Point.plus) (.of Point.minus)) L).hom) := by
    intro n L
    refine TwistedComposites.isComposite_of_eq ?_
      ((TwistedComposites.IsComposite.coev L).comp (.twist (.front
        (S := serreTwist) (x := Point.plus) (h := t n) ⟨n, rfl⟩ (Point.minus :: L))))
    change (λ_ _).inv ≫ (η ≫ (t n ⊗ₘ 𝟙 Y)) ▷ _ ≫
      ((α_ X Y _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫ Iso.refl _).hom = coevFirst η _ ≫ t n ▷ _
    simp [coevFirst]
  have hread : TwistedComposites.IsRead universalValues.obj serreTwist ε η (v := .unit) (w := .unit)
      (cls (universalValues.evalHom x)) := by
    refine TwistedComposites.isRead_evalHom (I := universalValues) (fun g L ↦ ?_) x
    match g with
    | .ev =>
      refine TwistedComposites.isComposite_of_eq ?_ (.ev L)
      change ((α_ X Y _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫ Iso.refl _).inv ≫ ε ▷ _ ≫
        (λ_ _).hom = evFirst ε _
      simp [evFirst]
    | .coev =>
      refine TwistedComposites.isComposite_of_eq ?_ (.coev L)
      change (λ_ _).inv ≫ η ▷ _ ≫
        ((α_ X Y _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫ Iso.refl _).hom = coevFirst η _
      simp [coevFirst]
    | .evRight =>
      refine TwistedComposites.isComposite_of_eq ?_ (hstate 1 L)
      exact congrArg (fun f ↦ (chart universalValues.obj .unit L).inv ≫ f ▷ _ ≫ _)
        (universalData.nonempty_evRight_iso_state.elim cls_eq)
    | .evLeft =>
      refine TwistedComposites.isComposite_of_eq ?_ (hstate (-1) L)
      exact congrArg (fun f ↦ (chart universalValues.obj .unit L).inv ≫ f ▷ _ ≫ _)
        (universalData.nonempty_evLeft_iso_state.elim cls_eq)
  have hz : IsZigzag ε η := isZigzag_cls ⟨universalData.cuspPlus⟩ ⟨universalData.cuspMinus⟩
  obtain ⟨l, hl, heq⟩ := TwistedComposites.IsComposite.exists_eq_loops
    (obj := letterClass universalValues.obj) (a := Point.plus) (b := Point.minus) (S := serreTwist)
    (e := ε) (c := η) hz nofun
    (fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by rw [hm, hn]; exact hadd m n⟩)
    (fun ⟨n, hn⟩ ↦ hn ▸ exists_serreTwist_minus n)
    (fun ⟨n, hn⟩ ↦ ⟨t n, ⟨n, rfl⟩, hn⟩) ⟨0, rfl⟩ (hread [])
  have hlist : ∀ l : List (X ⟶ X), (∀ f ∈ l, serreTwist Point.plus f) →
      ∃ m : List ℤ, l = m.map t := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons f l ih =>
      obtain ⟨n, hn⟩ := hl f List.mem_cons_self
      obtain ⟨m, hm⟩ := ih fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)
      exact ⟨n :: m, by rw [hm, hn]; rfl⟩
  obtain ⟨m, rfl⟩ := hlist l hl
  have hprod : ∀ m : List ℤ,
      cls (m.foldr (fun n y ↦ (universalData.state n ≫ universalData.ev) ≫ y)
          (𝟙 (unit : presentation.Free))) =
        TwistedComposites.loops (letterClass universalValues.obj) ε η (m.map t) := by
    intro m
    induction m with
    | nil => rfl
    | cons n m ih =>
      refine (congrArg (cls (universalData.state n ≫ universalData.ev) ≫ ·) ih).trans ?_
      change ((η ≫ (t n ⊗ₘ 𝟙 Y)) ≫ ε) ≫ _ = (η ≫ t n ▷ Y ≫ ε) ≫ _
      rw [tensorHom_id, Category.assoc η]
      rfl
  obtain ⟨j⟩ := Free.nonempty_iso_evalHom_universalModel (P := presentation) x
  obtain ⟨i⟩ := nonempty_iso <| ((unit_conj (cls (universalValues.evalHom x))).symm.trans heq).trans
    (hprod m).symm
  exact ⟨m, ⟨j.symm ≪≫ i⟩⟩

end FreeFramed

end CobordismLow
