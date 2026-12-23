/-
Componentwise data of mapping classes and the cells they name.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Lemmas.BordismPresentation.EmptyValues
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Components
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.LiftedValue
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Homotopy
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.SwapClass
import Canon.Lemmas.BordismPresentation.Presentation.Rules.ComponentwiseMap
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.UnitEndomorphisms
import Canon.Lemmas.Surface.TypeGenus
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding

/-!
# Cells named by componentwise mapping classes

Let the mapping class group of every standard component act on its value in a model `φ`, lifting
the mapping cylinders.  A componentwise datum of mapping classes then names a cell between standard
sentences which lifts an isomorphism of their values in the bordism bicategory.  Every isomorphism
of standard values is lifted in this way, and a datum which lifts an isomorphism homotopic to the
identity names the identity cell.

## Main definitions

* `BordismPresentation.StandardAction.componentMod`: the mapping classes of a component.
* `BordismPresentation.StandardAction.moveValue`: the cell named by a datum.

## Main results

* `StandardAction.exists_isLifted`: a datum lifts some isomorphism.
* `StandardAction.exists_move`: every isomorphism is lifted by a datum.
* `StandardAction.moveValue_eq_id`: the kernel.
-/

open CategoryTheory BordismB MonoidalCategory Set

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardAction

open Generation Componentwise
open TwoBordism (Class)

section Algebra

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- An exchange of the first two factors, read along isomorphisms of the rest. -/
theorem swapHead_conj (a b : C) {R R' S S' : C} (e : R ≅ S) (e' : R' ≅ S')
    (f : a ⊗ R ⟶ R') :
    a ◁ b ◁ e.inv ≫ (swapHead a b R ≫ b ◁ f) ≫ b ◁ e'.hom =
      ((((α_ a b S).inv ≫ ((β_ a b).hom ▷ S) ≫ ((b ⊗ a) ◁ 𝟙 S)) ≫ (α_ b a S).hom) ≫
        (𝟙 b ▷ (a ⊗ S)) ≫ (b ◁ ((a ◁ e.inv) ≫ f ≫ e'.hom))) := by
  rw [Category.assoc, swapHead_natural_assoc]
  simp [swapHead]

omit [SymmetricCategory C] in
/-- A product followed by a morphism, read along isomorphisms of the rest. -/
theorem tensor_conj {a R R' Q S S' Q' : C} (u : a ⟶ a) (v : R ⟶ R') (f : a ⊗ R' ⟶ Q)
    (e : R ≅ S) (e' : R' ≅ S') (e'' : Q ≅ Q') :
    a ◁ e.inv ≫ ((u ⊗ₘ v) ≫ f) ≫ e''.hom =
      ((u ▷ S) ≫ (a ◁ (e.inv ≫ v ≫ e'.hom))) ≫ (a ◁ e'.inv) ≫ f ≫ e''.hom := by
  simp [MonoidalCategory.tensorHom_def, whisker_exchange_assoc]

omit [SymmetricCategory C] in
/-- A product of identities, read along an isomorphism of the rest, is the identity. -/
theorem id_tensor_conj (a : C) {R S : C} (e : R ≅ S) {v : R ⟶ R}
    (hv : e.inv ≫ v ≫ e.hom = 𝟙 S) :
    a ◁ e.inv ≫ ((𝟙 a ⊗ₘ v) ≫ 𝟙 _) ≫ a ◁ e.hom = 𝟙 _ := by
  rw [Category.comp_id, id_tensorHom, ← whiskerLeft_comp, ← whiskerLeft_comp, hv,
    whiskerLeft_id]

end Algebra

open Bicategory

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
  {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

attribute [local instance] Canon.Bridge.symMon unitEndSymmetric

/-- The value of a closed sentence. -/
abbrev closedValue (k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit) :
    N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit :=
  φ.sentence k

/-- The value of a standard component. -/
abbrev componentValue (h : ℕ) : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit :=
  closedValue φ (closedComponentSentence h)

/-- The mapping classes of a standard component. -/
abbrev componentMod (h : ℕ) : Type :=
  Surface.Mod (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).orientation
    (∅ : Set (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier)

/-- The bordism of a standard sentence. -/
abbrev standardBordism (A : List ℕ) :=
  valueBordism φ₀.obj φ₀.hom (closedStandard A)

/-- The product of the components is the value of the standard sentence. -/
def prodIso : ∀ A : List ℕ, prod (componentValue φ) A ≅ φ.sentence (closedStandard A)
  | [] => Iso.refl _
  | h :: A => Bicategory.whiskerLeftIso (componentValue φ h) (prodIso A)

/-- A morphism between products of components, between the standard sentences. -/
abbrev between {A B : List ℕ} (x : prod (componentValue φ) A ⟶ prod (componentValue φ) B) :
    φ.sentence (closedStandard A) ⟶ φ.sentence (closedStandard B) :=
  (prodIso φ A).inv ≫ x ≫ (prodIso φ B).hom

variable (ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h)))

/-- The cell named by a componentwise datum. -/
def moveValue {A B : List ℕ} (m : Move (componentMod φ₀) A B) :
    φ.sentence (closedStandard A) ⟶ φ.sentence (closedStandard B) :=
  between φ (m.value (componentValue φ) fun h g => (ρ h g).hom)

/-- The piece at a position. -/
def point {h : ℕ} : ∀ {A B : List ℕ}, Ins h A B →
    (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier →
      (standardBordism φ₀ B).carrier
  | A, _, .head => glueL (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h))
      (standardBordism φ₀ A)
  | _, _, .skip (c := c) (B := B) i =>
    glueR (valueBordism φ₀.obj φ₀.hom (closedComponentSentence c)) (standardBordism φ₀ B) ∘ point i

/-- Every point lies in some piece. -/
theorem exists_point : ∀ (B : List ℕ) (z : (standardBordism φ₀ B).carrier),
    ∃ (h : ℕ) (A : List ℕ) (i : Ins h A B) (v : _), point φ₀ i v = z
  | [], z => isEmpty_closedStandard_nil.elim z
  | h :: B, z => by
    rcases glue_cases (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h))
      (standardBordism φ₀ B) z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨h, B, .head, w, rfl⟩
    · obtain ⟨k, A, i, v, rfl⟩ := exists_point B w
      exact ⟨k, h :: A, .skip i, v, rfl⟩

section Lifts

/-- A datum extended by a first component. -/
theorem isLifted_cons (hsurj : ∀ k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁
      .unit .unit, Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p)
    (hρ : ∀ h q, IsLift φ₀ φ (ρ h (QuotientGroup.mk (toMember q))) q)
    {h : ℕ} {A A' B : List ℕ} (i : Ins h A' B) (m : Move (componentMod φ₀) A A')
    (a : CollarDiffeo (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h))
      (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)))
    {b : CollarDiffeo (standardBordism φ₀ A) (standardBordism φ₀ A')}
    {qi : CollarDiffeo (standardBordism φ₀ (h :: A')) (standardBordism φ₀ B)}
    (hb : IsLifted φ₀ φ (closedStandard A) (closedStandard A') (moveValue φ₀ φ ρ m) b)
    (hi : IsLifted φ₀ φ (closedStandard (h :: A')) (closedStandard B)
        (between φ (A := h :: A') (i.value (componentValue φ))) qi) :
    IsLifted φ₀ φ (closedStandard (h :: A)) (closedStandard B)
      (moveValue φ₀ φ ρ (.cons (QuotientGroup.mk (toMember a)) i m))
      ((glueDiffeo a b).trans qi) := by
  exact Eq.mp (congrArg (IsLifted φ₀ φ _ _ · _)
    (tensor_conj (ρ h (QuotientGroup.mk (toMember a))).hom
      (m.value (componentValue φ) fun h g => (ρ h g).hom) (i.value (componentValue φ))
      (prodIso φ A) (prodIso φ A') (prodIso φ B)).symm)
    ((((hρ h a).isLifted (hsurj _)).glue hb).comp hi)

/-- The step of an insertion past one sentence. -/
theorem exists_isLifted_skip
    (f g R S : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit)
    {P P' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
    (e : P ≅ closedValue φ R) (e' : P' ≅ closedValue φ S)
    (x : MonoidalCategory.tensorObj (closedValue φ f) P ⟶ P')
    {qi : CollarDiffeo (valueBordism φ₀.obj φ₀.hom (R.comp f)) (valueBordism φ₀.obj φ₀.hom S)}
    (hx : IsLifted φ₀ φ (R.comp f) S
      (MonoidalCategory.whiskerLeft (closedValue φ f) e.inv ≫ x ≫ e'.hom) qi) :
    ∃ q : CollarDiffeo (valueBordism φ₀.obj φ₀.hom ((R.comp g).comp f))
        (valueBordism φ₀.obj φ₀.hom (S.comp g)),
      IsLifted φ₀ φ ((R.comp g).comp f) (S.comp g)
        (MonoidalCategory.whiskerLeft (closedValue φ f)
            (MonoidalCategory.whiskerLeft (closedValue φ g) e.inv) ≫
          (swapHead (closedValue φ f) (closedValue φ g) P ≫
            MonoidalCategory.whiskerLeft (closedValue φ g) x) ≫
          MonoidalCategory.whiskerLeft (closedValue φ g) e'.hom) q ∧
      ∀ v, q (glueL (valueBordism φ₀.obj φ₀.hom f) (valueBordism φ₀.obj φ₀.hom (R.comp g)) v) =
        glueR (valueBordism φ₀.obj φ₀.hom g) (valueBordism φ₀.obj φ₀.hom S)
          (qi (glueL (valueBordism φ₀.obj φ₀.hom f) (valueBordism φ₀.obj φ₀.hom R) v)) := by
  obtain ⟨p, hp, qβ, hp₀, hl, -⟩ :=
    exists_paragraph_endUnitBraiding (φ₀ := φ₀) (φ := φ) f g
  have hβ : IsLifted φ₀ φ (g.comp f) (f.comp g) _ qβ := ⟨p, hp, hp₀⟩
  obtain ⟨q₁, -, h₁, ha, -, -⟩ := IsLifted.assoc (φ₀ := φ₀) (φ := φ) f g R
  obtain ⟨q₂, h₂, -, -, hb, -⟩ := IsLifted.assoc (φ₀ := φ₀) (φ := φ) g f R
  have k₁ := hβ.glue (IsLifted.refl R)
  have k₂ := h₁.comp k₁
  have k₃ := k₂.comp h₂
  have k₄ := (IsLifted.refl (φ₀ := φ₀) (φ := φ) g).glue hx
  have k₅ := k₃.comp k₄
  refine ⟨_, Eq.mp (congrArg (IsLifted φ₀ φ _ _ · _)
    (swapHead_conj (closedValue φ f) (closedValue φ g) e e' x).symm) k₅, fun v => ?_⟩
  show (glueDiffeo (CollarDiffeo.refl _) qi) (q₂ ((glueDiffeo qβ (CollarDiffeo.refl _))
    (q₁.symm (glueL _ _ v)))) = _
  rw [← ha v]
  erw [CollarDiffeo.symm_apply_apply, glueDiffeo_glueL, hl, hb, glueDiffeo_glueR]

/-- An insertion lifts an isomorphism which puts the first component at its position. -/
theorem exists_isLifted_ins {h : ℕ} : ∀ {A B : List ℕ} (i : Ins h A B),
    ∃ q : CollarDiffeo (standardBordism φ₀ (h :: A)) (standardBordism φ₀ B),
      IsLifted φ₀ φ (closedStandard (h :: A)) (closedStandard B)
        (between φ (A := h :: A) (i.value (componentValue φ))) q ∧
      ∀ v, q (glueL _ _ v) = point φ₀ i v
  | A, _, .head => by
    exact ⟨CollarDiffeo.refl _, Eq.mp (congrArg (IsLifted φ₀ φ _ _ · _)
      ((congrArg _ (Category.id_comp _)).trans (Iso.inv_hom_id _)).symm)
      (IsLifted.refl (closedStandard (h :: A))), fun v => rfl⟩
  | _, _, .skip (c := c) (A := A) (B := B) i => by
    obtain ⟨qi, hi, hp⟩ := exists_isLifted_ins i
    obtain ⟨q, hq, hq'⟩ := exists_isLifted_skip φ₀ φ (closedComponentSentence h)
      (closedComponentSentence c) (closedStandard A) (closedStandard B) (prodIso φ A) (prodIso φ B)
      (i.value (componentValue φ)) hi
    exact ⟨q, hq, fun v => (hq' v).trans (congrArg _ (hp v))⟩

variable (hle : ∀ {f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit}
    (p q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g),
      φ.paragraph p = φ.paragraph q → φ₀.paragraph p = φ₀.paragraph q)
  (hsurj : ∀ k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁
      .unit .unit, Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p)
  (hρ : ∀ h q, IsLift φ₀ φ (ρ h (QuotientGroup.mk (toMember q))) q)

include hsurj hρ

/-- A datum lifts some isomorphism. -/
theorem exists_isLifted : ∀ {A B : List ℕ} (m : Move (componentMod φ₀) A B),
    ∃ q, IsLifted φ₀ φ (closedStandard A) (closedStandard B) (moveValue φ₀ φ ρ m) q
  | _, _, .nil => ⟨CollarDiffeo.refl _, by
      exact Eq.mp (congrArg (IsLifted φ₀ φ _ _ · _)
        ((congrArg _ (Category.id_comp _)).trans (Iso.inv_hom_id _)).symm)
        (IsLifted.refl (closedStandard []))⟩
  | _, _, .cons g i m => by
    obtain ⟨b, hb⟩ := exists_isLifted m
    obtain ⟨qi, hi, -⟩ := exists_isLifted_ins φ₀ φ i
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨_, toMember_ofMember a ▸
      isLifted_cons φ₀ φ ρ hsurj hρ i m (ofMember a) hb hi⟩

variable (hS : ∀ h, Surface.IsOfType
    (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier h 0 0)

include hS

/-- Every isomorphism of standard values is lifted by a datum. -/
theorem exists_move : ∀ {A B : List ℕ}
    (q : CollarDiffeo (standardBordism φ₀ A) (standardBordism φ₀ B)),
    ∃ m : Move (componentMod φ₀) A B,
      IsLifted φ₀ φ (closedStandard A) (closedStandard B) (moveValue φ₀ φ ρ m) q
  | [], [], q => by
    obtain ⟨q', hq'⟩ := exists_isLifted φ₀ φ ρ hsurj hρ (.nil : Move (componentMod φ₀) [] [])
    rw [show q = q' from CollarDiffeo.ext fun x => isEmpty_closedStandard_nil.elim x]
    exact ⟨_, hq'⟩
  | [], h' :: B, q => by
    have := (hS h').connectedSpace
    obtain ⟨v⟩ := (inferInstance :
      Nonempty (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h')).carrier)
    exact isEmpty_closedStandard_nil.elim (q.symm (glueL _ (standardBordism φ₀ B) v))
  | h :: A, B, q => by
    have := (hS h).connectedSpace
    obtain ⟨w₀⟩ := (inferInstance :
      Nonempty (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier)
    obtain ⟨h', A', i, v₀, hv⟩ := exists_point φ₀ B (q (glueL _ _ w₀))
    obtain ⟨qi, hi, hp⟩ := exists_isLifted_ins φ₀ φ i
    have := (hS h').connectedSpace
    have hfront : q.trans qi.symm (glueL _ _ w₀) = glueL _ _ v₀ := by
      show qi.symm (q (glueL _ _ w₀)) = _
      rw [← hv, ← hp v₀]
      exact CollarDiffeo.symm_apply_apply qi _
    obtain ⟨hl, hr⟩ := mem_range_of_preconnected (q.trans qi.symm) hfront
    obtain ⟨a, b, hab⟩ := exists_eq_glueDiffeo (q.trans qi.symm) hl hr
    let a' : CollarDiffeo (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h))
        (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h')) := a
    obtain rfl : h = h' :=
      ((hS h).of_homeomorph a'.toDiffeomorph.toHomeomorph).genus_unique (hS h')
    obtain ⟨m, hm⟩ := exists_move b
    refine ⟨.cons (QuotientGroup.mk (toMember a')) i m, ?_⟩
    rw [show q = (glueDiffeo a b).trans qi by
      rw [← hab]; exact CollarDiffeo.ext fun x => (qi.apply_symm_apply (q x)).symm]
    exact isLifted_cons φ₀ φ ρ hsurj hρ i m a hm hi

include hle

omit hsurj in
/-- **The kernel.**  A datum which lifts an isomorphism homotopic to the identity names the
identity cell. -/
theorem moveValue_eq_id (hsurj : ∀ k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁
      .unit .unit, Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p) :
    ∀ {A : List ℕ} (m : Move (componentMod φ₀) A A)
      {q : CollarDiffeo (standardBordism φ₀ A) (standardBordism φ₀ A)},
      IsLifted φ₀ φ (closedStandard A) (closedStandard A) (moveValue φ₀ φ ρ m) q →
      (q.toDiffeomorph.toHomeomorph :
        C((standardBordism φ₀ A).carrier, (standardBordism φ₀ A).carrier)).Homotopic
          (ContinuousMap.id _) →
      moveValue φ₀ φ ρ m = 𝟙 _
  | _, .nil, _, _, _ => (congrArg _ (Category.id_comp _)).trans (Iso.inv_hom_id _)
  | h :: A, .cons g i m, q, hq, hh => by
    cases i with
    | skip i =>
      obtain ⟨b, hb⟩ := exists_isLifted φ₀ φ ρ hsurj hρ m
      obtain ⟨qi, hi, hp⟩ := exists_isLifted_ins φ₀ φ (Ins.skip (c := h) i)
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
      have hl := isLifted_cons φ₀ φ ρ hsurj hρ (Ins.skip (c := h) i) m (ofMember a) hb hi
      rw [toMember_ofMember] at hl
      have := (hS h).connectedSpace
      obtain ⟨w⟩ := (inferInstance :
        Nonempty (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier)
      have hz := (homotopic_of_class_eq (hl.class_eq hle hq)).trans hh
      exfalso
      have key := mem_of_homotopic hz (isClopen_range_glueR _ (standardBordism φ₀ A))
        (z := glueL _ _ w) (by
          refine ⟨point φ₀ i (ofMember a w), ?_⟩
          show _ = qi (glueDiffeo (ofMember a) b (glueL _ _ w))
          rw [glueDiffeo_glueL, hp]
          rfl)
      obtain ⟨u, hu⟩ := key
      exact glueL_ne_glueR _ _ w u hu.symm
    | head =>
      obtain ⟨b, hb⟩ := exists_isLifted φ₀ φ ρ hsurj hρ m
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
      have hi : IsLifted φ₀ φ (closedStandard (h :: A)) (closedStandard (h :: A))
          (between φ ((Ins.head : Ins h A (h :: A)).value (componentValue φ)))
          (CollarDiffeo.refl _) := by
        exact Eq.mp (congrArg (IsLifted φ₀ φ _ _ · _)
          ((congrArg _ (Category.id_comp _)).trans (Iso.inv_hom_id _)).symm)
          (IsLifted.refl (closedStandard (h :: A)))
      have hl := isLifted_cons φ₀ φ ρ hsurj hρ Ins.head m (ofMember a) hb hi
      rw [toMember_ofMember] at hl
      have hz := (homotopic_of_class_eq (hl.class_eq hle hq)).trans hh
      have ha : ((ofMember a).toDiffeomorph.toHomeomorph :
          C((valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier,
            (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier)).Homotopic
          (ContinuousMap.id _) := by
        refine homotopic_of_comp_embedding
          (j := ⟨glueL (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h))
            (standardBordism φ₀ A), (isLocalDiffeomorph_glueL _ _).contMDiff.continuous⟩)
          (Topology.IsClosedEmbedding.isEmbedding
            ((isLocalDiffeomorph_glueL _ _).contMDiff.continuous.isClosedEmbedding
              (injective_glueInl _ _))) (isClopen_range_glueL _ _) ?_
        have := hz.comp (ContinuousMap.Homotopic.refl (⟨glueL _ _,
          (isLocalDiffeomorph_glueL _ _).contMDiff.continuous⟩ :
            C((valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier,
              (standardBordism φ₀ (h :: A)).carrier)))
        refine (congrArg₂ ContinuousMap.Homotopic ?_ ?_).mpr this
        · exact ContinuousMap.ext fun w => (glueDiffeo_glueL (ofMember a) b w).symm
        · exact ContinuousMap.ext fun w => rfl
      have hb' : (b.toDiffeomorph.toHomeomorph :
          C((standardBordism φ₀ A).carrier, (standardBordism φ₀ A).carrier)).Homotopic
          (ContinuousMap.id _) := by
        refine homotopic_of_comp_embedding
          (j := ⟨glueR (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h))
            (standardBordism φ₀ A), (isLocalDiffeomorph_glueR _ _).contMDiff.continuous⟩)
          (Topology.IsClosedEmbedding.isEmbedding
            ((isLocalDiffeomorph_glueR _ _).contMDiff.continuous.isClosedEmbedding
              (injective_glueInr _ _))) (isClopen_range_glueR _ _) ?_
        have := hz.comp (ContinuousMap.Homotopic.refl (⟨glueR _ _,
          (isLocalDiffeomorph_glueR _ _).contMDiff.continuous⟩ :
            C((standardBordism φ₀ A).carrier, (standardBordism φ₀ (h :: A)).carrier)))
        refine (congrArg₂ ContinuousMap.Homotopic ?_ ?_).mpr this
        · exact ContinuousMap.ext fun w => (glueDiffeo_glueR (ofMember a) b w).symm
        · exact ContinuousMap.ext fun w => rfl
      have h1 := mk_toMember_eq_one_of_homotopic (hS h) ha
      rw [toMember_ofMember] at h1
      have h2 := moveValue_eq_id hsurj m hb hb'
      rw [h1]
      dsimp only [moveValue, between, Move.value, Ins.value, prodIso, Componentwise.prod]
      rw [map_one]
      exact id_tensor_conj (componentValue φ h) (prodIso φ A) h2

end Lifts

end BordismPresentation.StandardAction
