import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Sound
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.PathCast


noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {S : AutonomousSignature.{w}}

inductive Move : {x y : B S} → Quiver.Path x y → Quiver.Path x y → Prop
  | interchange (g h : S.Generator (ZMod 2)) (m : Word S) : Move (ichL g h m) (ichR g h m)
  | zigzag (x : S.Obj) (n : ZMod 2) : Move (zig x n) .nil
  | zigzag' (x : S.Obj) (n : ZMod 2) : Move (zag x n) .nil
  | rotation (f : S.Hom) : Move (fullRot f) (box f)

inductive Step : {x y : B S} → Quiver.Path x y → Quiver.Path x y → Prop
  | mk {x y u z : B S} (p q : Word S) {M M' : Quiver.Path u z} (h : Move M M')
      (a : Quiver.Path x ((whisker p q).obj u)) (c : Quiver.Path ((whisker p q).obj z) y) :
      Step (a.comp (((whisker p q).mapPath M).comp c)) (a.comp (((whisker p q).mapPath M').comp c))

def Isotopic {x y : B S} (P Q : Quiver.Path x y) : Prop := Relation.EqvGen Step P Q

def IsotopyClass (x y : B S) : Type w := Quot (Isotopic (x := x) (y := y))


theorem step_cast {x y u z u₁ z₁ : B S} (p q : Word S) {M M' : Quiver.Path u z}
    (hm : Move M M') (hu : (whisker p q).obj u = u₁) (hz : (whisker p q).obj z = z₁)
    (a : Quiver.Path x u₁) (c : Quiver.Path z₁ y) :
    Step (a.comp ((((whisker p q).mapPath M).cast hu hz).comp c))
      (a.comp ((((whisker p q).mapPath M').cast hu hz).comp c)) := by
  subst hu hz
  rw [Quiver.Path.cast_rfl_rfl, Quiver.Path.cast_rfl_rfl]
  exact Step.mk p q hm a c

theorem Step.comp_left {w x y : B S} (d : Quiver.Path w x) {P Q : Quiver.Path x y}
    (h : Step P Q) : Step (d.comp P) (d.comp Q) := by
  obtain ⟨p, q, hm, a, c⟩ := h
  rw [← Quiver.Path.comp_assoc d a, ← Quiver.Path.comp_assoc d a]
  exact Step.mk p q hm (d.comp a) c

theorem Step.comp_right {x y y' : B S} (e : Quiver.Path y y') {P Q : Quiver.Path x y}
    (h : Step P Q) : Step (P.comp e) (Q.comp e) := by
  obtain ⟨p, q, hm, a, c⟩ := h
  simp only [Quiver.Path.comp_assoc]
  exact Step.mk p q hm a (c.comp e)

theorem Step.whisker {x y : B S} (p q : Word S) {P Q : Quiver.Path x y} (h : Step P Q) :
    Step ((whisker p q).mapPath P) ((whisker p q).mapPath Q) := by
  obtain ⟨p', q', hm, a, c⟩ := h
  simp only [Prefunctor.mapPath_comp, mapPath_whisker_whisker p q p' q']
  exact step_cast _ _ hm _ _ _ _

theorem Isotopic.map {x y x' y' : B S} (f : Quiver.Path x y → Quiver.Path x' y')
    (hf : ∀ P Q, Step P Q → Step (f P) (f Q)) {P Q : Quiver.Path x y} (h : Isotopic P Q) :
    Isotopic (f P) (f Q) := by
  induction h with
  | rel P Q hs => exact .rel _ _ (hf P Q hs)
  | refl P => exact .refl _
  | symm P Q _ ih => exact .symm _ _ ih
  | trans P Q R _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem Isotopic.of_move_whisker {u z : B S} (p q : Word S) {M M' : Quiver.Path u z}
    (hm : Move M M') :
    Isotopic ((whisker p q).mapPath M) ((whisker p q).mapPath M') := by
  have h := Step.mk p q hm .nil .nil
  rw [Quiver.Path.comp_nil, Quiver.Path.comp_nil, Quiver.Path.nil_comp,
    Quiver.Path.nil_comp] at h
  exact .rel _ _ h

theorem Isotopic.of_move {u z : B S} {M M' : Quiver.Path u z} (hm : Move M M') :
    Isotopic M M' := by
  have h := step_cast [] [] hm (whisker_nil_obj u).symm (whisker_nil_obj z).symm .nil .nil
  rw [Quiver.Path.comp_nil, Quiver.Path.comp_nil, Quiver.Path.nil_comp, Quiver.Path.nil_comp,
    mapPath_whisker_nil, mapPath_whisker_nil, Quiver.Path.cast_cast, Quiver.Path.cast_cast,
    Quiver.Path.cast_rfl_rfl, Quiver.Path.cast_rfl_rfl] at h
  exact .rel _ _ h

theorem Isotopic.comp {x y z : B S} {P P' : Quiver.Path x y} {Q Q' : Quiver.Path y z}
    (hP : Isotopic P P') (hQ : Isotopic Q Q') : Isotopic (P.comp Q) (P'.comp Q') :=
  .trans _ _ _ (hP.map (·.comp Q) fun _ _ h => h.comp_right Q)
    (hQ.map (P'.comp ·) fun _ _ h => h.comp_left P')

theorem Isotopic.whisker {x y : B S} (p q : Word S) {P Q : Quiver.Path x y}
    (h : Isotopic P Q) : Isotopic ((whisker p q).mapPath P) ((whisker p q).mapPath Q) :=
  h.map _ fun _ _ hs => hs.whisker p q


variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

theorem evalPath_move (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    {u z : B S} {M M' : Quiver.Path u z} (hm : Move M M') : evalPath c β M = evalPath c β M' := by
  cases hm
  all_goals first
    | exact interchange C S c β _ _ _
    | exact zigzag C S c β _ _
    | exact zigzag' C S c β _ _
    | exact rotation C S c β _

theorem evalPath_sound (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    {x y : B S} {P Q : Quiver.Path x y} (h : Isotopic P Q) : evalPath c β P = evalPath c β Q := by
  induction h with
  | rel P Q hs =>
    obtain ⟨p, q, hm, a, c'⟩ := hs
    rw [evalPath_comp', evalPath_comp', evalPath_comp', evalPath_comp', evalWhisker C,
      evalWhisker C, evalPath_move c β hm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (C) in
def SoundProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    {x y : B S} (P Q : Quiver.Path x y), Isotopic P Q → evalPath c β P = evalPath c β Q

variable (C) in
theorem sound : SoundProp.{w} C := fun _ c β _ _ _ _ h => evalPath_sound c β h

variable (S) in
def Complete : Prop :=
  ∀ {x y : B S} (P Q : Quiver.Path x y),
    (∀ (D : Type u) [Category.{v} D] [MonoidalCategory D] [LeftRigidCategory D]
      [PivotalCategory D] (c : S.Obj → D)
      (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels),
      evalPath c β P = evalPath c β Q) → Isotopic P Q

def evalClass (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    {x y : B S} : IsotopyClass x y → (wordObj c x.word ⟶ wordObj c y.word) :=
  Quot.lift (evalPath c β) (fun _ _ h => evalPath_sound c β h)

theorem evalClass_mk (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    {x y : B S} (P : Quiver.Path x y) :
    evalClass c β (Quot.mk _ P : IsotopyClass x y) = evalPath c β P := rfl

end CategoryTheory.PivotalIsotopy
