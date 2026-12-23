/-
The braided monoidal category of 4-dimensional relative 2-handlebodies, through Kirby tangles.
-/
import Canon.FurtherTheory.AdmissibleTangle
import Canon.Lemmas.Kirby.KirbyIdentityDiagram
import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# The category of 4-dimensional 2-handlebodies up to 2-deformation

An admissible Kirby tangle from `2 s` to `2 t` ends has one arc for each of the `s` pairs of
bottom ends and one for each of the `t` pairs of top ends.  Up to 2-deformation these are the
classes of Kirby tangles unchanged by stacking the identity diagrams of admissible tangles above
and below, and they present the relative 2-handlebodies between boundary connected sums of copies
of `S¹ × B²`.

## Main definitions

* `Kirby.idDiagram s`: the identity diagram on `s` pairs of ends.
* `Kirby.HandlebodyCat`, with `category`, `monoidalCategory` and `braidedCategory`: the genera,
  with admissible classes as morphisms; a monoidal category under boundary connected sum, braided
  by the crossings of bundles.
* `Kirby.HandlebodyCat.one`: the object of genus one.
-/

open CategoryTheory MonoidalCategory

namespace Kirby

open KirbyTangleCat

/-- The identity diagram of one pair of ends: a bottom arc and a top arc that pass together
through one dotted unknot. -/
def idDiagramOne : KirbyDiagram 2 2 :=
  ((KirbyDiagram.id 2).tensor KirbyDiagram.cup).comp
    ((((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 2)).comp
      (KirbyDiagram.cap.tensor (KirbyDiagram.id 1))).tensor (KirbyDiagram.id 1))

/-- The identity diagram on `s` pairs of ends: `s` copies of the one for a pair, side by side. -/
def idDiagram : (s : ℕ) → KirbyDiagram (2 * s) (2 * s)
  | 0 => KirbyDiagram.id 0
  | s + 1 => (idDiagram s).tensor idDiagramOne

/-- The class of the identity diagram on `s` pairs of ends. -/
def idClass (s : ℕ) : (KirbyTangleCat.mk (2 * s)) ⟶ ⟨2 * s⟩ :=
  homMk (idDiagram s)

theorem idClass_succ (s : ℕ) : idClass (s + 1) = (idClass s ⊗ₘ idClass 1) := by
  have h : idClass 1 = homMk idDiagramOne :=
    eq_of_heq (id_zero_beside (homMk idDiagramOne))
  rw [h]
  rfl

theorem idClass_comp_idClass : ∀ s : ℕ, idClass s ≫ idClass s = idClass s
  | 0 => Category.id_comp _
  | s + 1 => by
    have h : homMk idDiagramOne ≫ homMk idDiagramOne = homMk idDiagramOne :=
      identityHom_comp_identityHom
    change (idClass s ⊗ₘ homMk idDiagramOne) ≫ (idClass s ⊗ₘ homMk idDiagramOne) = _
    rw [tensorHom_comp_tensorHom, idClass_comp_idClass s, h]
    rfl

theorem tensorObj_pairs (s t : ℕ) :
    (KirbyTangleCat.mk (2 * (s + t))) = (KirbyTangleCat.mk (2 * s)) ⊗ ⟨2 * t⟩ :=
  congrArg KirbyTangleCat.mk (Nat.mul_add 2 s t)

/-- Juxtaposition read between pairs of ends. -/
def pairsTensor {s s' t t' : ℕ} (f : (KirbyTangleCat.mk (2 * s)) ⟶ ⟨2 * s'⟩)
    (g : (KirbyTangleCat.mk (2 * t)) ⟶ ⟨2 * t'⟩) :
    (KirbyTangleCat.mk (2 * (s + t))) ⟶ ⟨2 * (s' + t')⟩ :=
  eqToHom (tensorObj_pairs s t) ≫ (f ⊗ₘ g) ≫ eqToHom (tensorObj_pairs s' t').symm

theorem pairsTensor_comp {s₁ s₂ s₃ t₁ t₂ t₃ : ℕ} (f : (KirbyTangleCat.mk (2 * s₁)) ⟶ ⟨2 * s₂⟩)
    (g : (KirbyTangleCat.mk (2 * t₁)) ⟶ ⟨2 * t₂⟩) (f' : (KirbyTangleCat.mk (2 * s₂)) ⟶ ⟨2 * s₃⟩)
    (g' : (KirbyTangleCat.mk (2 * t₂)) ⟶ ⟨2 * t₃⟩) :
    pairsTensor f g ≫ pairsTensor f' g' = pairsTensor (f ≫ f') (g ≫ g') := by
  simp [pairsTensor]

theorem pairsTensor_idClass_zero {a a' : ℕ} (f : (KirbyTangleCat.mk (2 * a)) ⟶ ⟨2 * a'⟩) :
    pairsTensor f (idClass 0) = f := by
  change 𝟙 _ ≫ (f ⊗ₘ 𝟙 (𝟙_ KirbyTangleCat)) ≫ 𝟙 _ = _
  rw [tensorHom_id, MonoidalCategory.whiskerRight_id]
  simp [rightUnitor_eq]
  exact Category.id_comp f

theorem pairsTensor_idClass : ∀ s t : ℕ, pairsTensor (idClass s) (idClass t) = idClass (s + t)
  | s, 0 => pairsTensor_idClass_zero (idClass s)
  | s, t + 1 => by
    change _ = idClass ((s + t) + 1)
    rw [idClass_succ (s + t), idClass_succ t, ← pairsTensor_idClass s t]
    simp only [pairsTensor]
    have h := associator_naturality (idClass s) (idClass t) (idClass 1)
    simp only [associator_eq, eqToIso.hom, comp_eqToHom_iff, Category.assoc] at h
    rw [show idClass 1 = 𝟙 _ ≫ idClass 1 ≫ 𝟙 _ by simp, ← tensorHom_comp_tensorHom,
      ← tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.comp_id]
    rw [h, eqToHom_tensorHom_id, eqToHom_tensorHom_id]
    simp

theorem pairsTensor_assoc {a a' b b' c c' : ℕ} (f : (KirbyTangleCat.mk (2 * a)) ⟶ ⟨2 * a'⟩)
    (g : (KirbyTangleCat.mk (2 * b)) ⟶ ⟨2 * b'⟩) (h : (KirbyTangleCat.mk (2 * c)) ⟶ ⟨2 * c'⟩) :
    pairsTensor (pairsTensor f g) h ≫ eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n)))
        (Nat.add_assoc a' b' c')) =
      eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) (Nat.add_assoc a b c)) ≫
        pairsTensor f (pairsTensor g h) := by
  have e := associator_naturality f g h
  simp only [associator_eq, eqToIso.hom, comp_eqToHom_iff, Category.assoc] at e
  simp only [pairsTensor]
  rw [show h = 𝟙 _ ≫ h ≫ 𝟙 _ by simp, show f = 𝟙 _ ≫ f ≫ 𝟙 _ by simp,
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom]
  simp only [Category.id_comp, Category.comp_id]
  rw [e]
  simp

theorem idClass_zero_pairsTensor {a a' : ℕ} (f : (KirbyTangleCat.mk (2 * a)) ⟶ ⟨2 * a'⟩) :
    pairsTensor (idClass 0) f ≫ eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n)))
        (Nat.zero_add a')) =
      eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) (Nat.zero_add a)) ≫ f := by
  change (eqToHom _ ≫ (𝟙 (𝟙_ KirbyTangleCat) ⊗ₘ f) ≫ eqToHom _) ≫ eqToHom _ = _
  rw [id_tensorHom, MonoidalCategory.id_whiskerLeft]
  simp [leftUnitor_eq]

/-- The crossing of the first `2 s` ends over the last `2 t`, read between pairs of ends. -/
def braidClass (s t : ℕ) : (KirbyTangleCat.mk (2 * (s + t))) ⟶ ⟨2 * (t + s)⟩ :=
  eqToHom (tensorObj_pairs s t) ≫ (β_ (KirbyTangleCat.mk (2 * s)) ⟨2 * t⟩).hom ≫
    eqToHom (tensorObj_pairs t s).symm

/-- The inverse of `braidClass s t`. -/
def braidClassInv (s t : ℕ) : (KirbyTangleCat.mk (2 * (t + s))) ⟶ ⟨2 * (s + t)⟩ :=
  eqToHom (tensorObj_pairs t s) ≫ (β_ (KirbyTangleCat.mk (2 * s)) ⟨2 * t⟩).inv ≫
    eqToHom (tensorObj_pairs s t).symm

theorem pairsTensor_braidClass {s s' t t' : ℕ} (f : (KirbyTangleCat.mk (2 * s)) ⟶ ⟨2 * s'⟩)
    (g : (KirbyTangleCat.mk (2 * t)) ⟶ ⟨2 * t'⟩) :
    pairsTensor f g ≫ braidClass s' t' = braidClass s t ≫ pairsTensor g f := by
  simp [pairsTensor, braidClass]

theorem braidClass_comp_inv (s t : ℕ) : braidClass s t ≫ braidClassInv s t = 𝟙 _ := by
  simp [braidClass, braidClassInv]

theorem braidClassInv_comp (s t : ℕ) : braidClassInv s t ≫ braidClass s t = 𝟙 _ := by
  simp [braidClass, braidClassInv]

theorem idClass_comp_braidClass (s t : ℕ) :
    idClass (s + t) ≫ braidClass s t = braidClass s t ≫ idClass (t + s) := by
  rw [← pairsTensor_idClass, ← pairsTensor_idClass, pairsTensor_braidClass]

theorem idClass_comp_braidClassInv (s t : ℕ) :
    idClass (t + s) ≫ braidClassInv s t = braidClassInv s t ≫ idClass (s + t) := by
  have h : braidClassInv s t ≫ (idClass (s + t) ≫ braidClass s t) ≫ braidClassInv s t =
      braidClassInv s t ≫ (braidClass s t ≫ idClass (t + s)) ≫ braidClassInv s t := by
    rw [idClass_comp_braidClass]
  simpa only [Category.assoc, braidClass_comp_inv, Category.comp_id, ← Category.assoc
    (braidClassInv s t) (braidClass s t), braidClassInv_comp, Category.id_comp] using h.symm

theorem eqToHom_braiding {X X' Y Y' : KirbyTangleCat} (h : X = X') (k : Y = Y') :
    (β_ X Y).hom = eqToHom (by rw [h, k]) ≫ (β_ X' Y').hom ≫ eqToHom (by rw [h, k]) := by
  subst h k
  simp

theorem braidClass_add_right (x y z : ℕ) :
    eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) (Nat.add_assoc x y z)) ≫
        braidClass x (y + z) ≫
        eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) (Nat.add_assoc y z x)) =
      pairsTensor (braidClass x y) (𝟙 (KirbyTangleCat.mk (2 * z))) ≫
        eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) (Nat.add_assoc y x z)) ≫
        pairsTensor (𝟙 (KirbyTangleCat.mk (2 * y))) (braidClass x z) := by
  have h := BraidedCategory.hexagon_forward (KirbyTangleCat.mk (2 * x)) ⟨2 * y⟩ ⟨2 * z⟩
  simp only [associator_eq, eqToIso.hom] at h
  simp only [braidClass, pairsTensor]
  rw [eqToHom_braiding rfl (tensorObj_pairs y z)]
  simp only [tensorHom_id, id_tensorHom, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]
  rw [eqToHom_comp_iff] at h
  rw [comp_eqToHom_iff] at h
  simp only [Category.assoc] at h
  rw [h]
  simp

theorem braidClass_add_left (x y z : ℕ) :
    eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) (Nat.add_assoc x y z).symm) ≫
        braidClass (x + y) z ≫
        eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) (Nat.add_assoc z x y).symm) =
      pairsTensor (𝟙 (KirbyTangleCat.mk (2 * x))) (braidClass y z) ≫
        eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) (Nat.add_assoc x z y).symm) ≫
        pairsTensor (braidClass x z) (𝟙 (KirbyTangleCat.mk (2 * y))) := by
  have h := BraidedCategory.hexagon_reverse (KirbyTangleCat.mk (2 * x)) ⟨2 * y⟩ ⟨2 * z⟩
  simp only [associator_eq, eqToIso.inv] at h
  simp only [braidClass, pairsTensor]
  rw [eqToHom_braiding (tensorObj_pairs x y) rfl]
  simp only [tensorHom_id, id_tensorHom, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]
  rw [eqToHom_comp_iff] at h
  rw [comp_eqToHom_iff] at h
  simp only [Category.assoc] at h
  rw [h]
  simp

namespace HandlebodyCat

/-- A sum of solid tori, given by the number of summands. -/
abbrev Genera : Type 1 :=
  ULift.{1} ℕ

namespace Genera

/-- The number of summands. -/
abbrev genus (X : Genera) : ℕ :=
  X.down

/-- The formal image of the identity diagram of an object. -/
def toKaroubi (X : Genera) : Idempotents.Karoubi KirbyTangleCat :=
  ⟨⟨2 * X.genus⟩, idClass X.genus, idClass_comp_idClass X.genus⟩

/-- Classes fixed by the identity diagrams compose by stacking, with the identity diagrams as
identities. -/
@[reducible] def category : Category Genera where
  Hom X Y := X.toKaroubi ⟶ Y.toKaroubi
  id X := 𝟙 X.toKaroubi
  comp f g := f ≫ g

attribute [local instance] category

/-- The Kirby tangle class of a morphism. -/
def tangle {X Y : Genera} (f : X ⟶ Y) :
    (KirbyTangleCat.mk (2 * X.genus)) ⟶ ⟨2 * Y.genus⟩ :=
  Idempotents.Karoubi.Hom.f f

theorem hom_ext {X Y : Genera} {f g : X ⟶ Y} (h : tangle f = tangle g) : f = g :=
  Idempotents.Karoubi.Hom.ext h

theorem tangle_comp {X Y Z : Genera} (f : X ⟶ Y) (g : Y ⟶ Z) :
    tangle (f ≫ g) = tangle f ≫ tangle g :=
  rfl

theorem tangle_id (X : Genera) : tangle (𝟙 X) = idClass X.genus :=
  rfl

theorem idClass_comp_tangle {X Y : Genera} (f : X ⟶ Y) :
    idClass X.genus ≫ tangle f = tangle f :=
  Idempotents.Karoubi.p_comp f

theorem tangle_comp_idClass {X Y : Genera} (f : X ⟶ Y) :
    tangle f ≫ idClass Y.genus = tangle f :=
  Idempotents.Karoubi.comp_p f

/-- The morphism with a given Kirby tangle class that the identity diagrams fix. -/
def ofTangle {X Y : Genera} (f : (KirbyTangleCat.mk (2 * X.genus)) ⟶ ⟨2 * Y.genus⟩)
    (h : idClass X.genus ≫ f ≫ idClass Y.genus = f) : X ⟶ Y :=
  ⟨f, h⟩

/-- The morphism of a diagram, closed off by the identity diagrams. -/
def ofDiagram {g h : ℕ} (T : KirbyDiagram (2 * g) (2 * h)) :
    (⟨g⟩ : Genera) ⟶ ⟨h⟩ :=
  ofTangle (idClass g ≫ homMk T ≫ idClass h) (by
    simp only [← Category.assoc, idClass_comp_idClass]
    simp only [Category.assoc, idClass_comp_idClass])

theorem tangle_eqToHom {X Y : Genera} (h : X = Y) :
    tangle (eqToHom h) = idClass X.genus ≫ eqToHom (by rw [h]) := by
  subst h
  simp [tangle_id]

/-- Juxtaposition of morphisms. -/
def tensorMor {X₁ Y₁ X₂ Y₂ : Genera} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (⟨X₁.genus + X₂.genus⟩ : Genera) ⟶ ⟨Y₁.genus + Y₂.genus⟩ :=
  ofTangle (pairsTensor (tangle f) (tangle g)) (by
    rw [← pairsTensor_idClass, ← pairsTensor_idClass, pairsTensor_comp, pairsTensor_comp,
      tangle_comp_idClass, tangle_comp_idClass, idClass_comp_tangle, idClass_comp_tangle])

/-- Boundary connected sum, with identity diagrams for the associators and unitors. -/
@[reducible] def monoidalStruct : MonoidalCategoryStruct Genera where
  tensorObj X Y := ⟨X.genus + Y.genus⟩
  tensorHom f g := tensorMor f g
  whiskerLeft X _ _ f := tensorMor (𝟙 X) f
  whiskerRight f Y := tensorMor f (𝟙 Y)
  tensorUnit := ⟨0⟩
  associator _ _ _ := eqToIso (congrArg ULift.up (Nat.add_assoc _ _ _))
  leftUnitor X := eqToIso (congrArg ULift.up (Nat.zero_add X.genus))
  rightUnitor X := eqToIso (congrArg ULift.up (Nat.add_zero X.genus))

theorem tensorMor_id (X Y : Genera) :
    tensorMor (𝟙 X) (𝟙 Y) = 𝟙 (⟨X.genus + Y.genus⟩ : Genera) :=
  hom_ext (pairsTensor_idClass X.genus Y.genus)

attribute [local instance] monoidalStruct

theorem eqToHom_tensorHom_id {X Y : Genera} (h : X = Y) (Z : Genera) :
    (eqToHom h ⊗ₘ 𝟙 Z) = eqToHom (by rw [h]) := by
  subst h
  exact tensorMor_id _ _

theorem id_tensorHom_eqToHom {X Y : Genera} (h : X = Y) (Z : Genera) :
    (𝟙 Z ⊗ₘ eqToHom h) = eqToHom (by rw [h]) := by
  subst h
  exact tensorMor_id _ _

theorem associator_eq (X Y Z : Genera) :
    α_ X Y Z = eqToIso (congrArg ULift.up (Nat.add_assoc X.genus Y.genus Z.genus)) :=
  rfl

theorem leftUnitor_eq (X : Genera) :
    λ_ X = eqToIso (congrArg ULift.up (Nat.zero_add X.genus)) :=
  rfl

theorem rightUnitor_eq (X : Genera) :
    ρ_ X = eqToIso (congrArg ULift.up (Nat.add_zero X.genus)) :=
  rfl

theorem tangle_tensorHom {X₁ Y₁ X₂ Y₂ : Genera} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tangle (f ⊗ₘ g) = pairsTensor (tangle f) (tangle g) :=
  rfl

/-- Genera add and admissible tangles stand side by side. -/
@[reducible] def monoidalCategory : MonoidalCategory Genera :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorMor_id)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => hom_ext (pairsTensor_comp _ _ _ _))
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => hom_ext (by
      rw [associator_eq, associator_eq, tangle_comp, tangle_comp, eqToIso.hom, eqToIso.hom,
        tangle_eqToHom, tangle_eqToHom]
      change pairsTensor (pairsTensor (tangle f₁) (tangle f₂)) (tangle f₃) ≫
          idClass (Y₁.genus + Y₂.genus + Y₃.genus) ≫ eqToHom _ =
        (idClass (X₁.genus + X₂.genus + X₃.genus) ≫ eqToHom _) ≫
          pairsTensor (tangle f₁) (pairsTensor (tangle f₂) (tangle f₃))
      rw [← Category.assoc, ← pairsTensor_idClass, ← pairsTensor_idClass, pairsTensor_comp,
        pairsTensor_comp, tangle_comp_idClass, tangle_comp_idClass, tangle_comp_idClass,
        Category.assoc, ← pairsTensor_assoc, ← Category.assoc, ← pairsTensor_idClass,
        ← pairsTensor_idClass, pairsTensor_comp, pairsTensor_comp, idClass_comp_tangle,
        idClass_comp_tangle, idClass_comp_tangle]))
    (leftUnitor_naturality := fun {X Y} f => hom_ext (by
      rw [leftUnitor_eq, leftUnitor_eq, tangle_comp, tangle_comp, eqToIso.hom, eqToIso.hom,
        tangle_eqToHom, tangle_eqToHom]
      change pairsTensor (idClass 0) (tangle f) ≫ idClass (0 + Y.genus) ≫ eqToHom _ =
        (idClass (0 + X.genus) ≫ eqToHom _) ≫ tangle f
      rw [← Category.assoc, ← pairsTensor_idClass, pairsTensor_comp, tangle_comp_idClass,
        idClass_comp_idClass, idClass_zero_pairsTensor, Category.assoc,
        ← idClass_zero_pairsTensor, ← Category.assoc, ← pairsTensor_idClass, pairsTensor_comp,
        idClass_comp_tangle, idClass_comp_idClass, idClass_zero_pairsTensor]))
    (rightUnitor_naturality := fun {X Y} f => hom_ext (by
      change pairsTensor (tangle f) (idClass 0) ≫ idClass Y.genus = idClass X.genus ≫ tangle f
      rw [pairsTensor_idClass_zero, tangle_comp_idClass, idClass_comp_tangle]))
    (pentagon := fun W X Y Z => by
      simp only [associator_eq, eqToIso.hom]
      rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom]
      simp)
    (triangle := fun X Y => by
      simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, eqToIso.hom]
      rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom]
      simp)

attribute [local instance] monoidalCategory

theorem pairsTensor_comp_idClass {s s' t : ℕ}
    (f : (KirbyTangleCat.mk (2 * s)) ⟶ ⟨2 * s'⟩) :
    pairsTensor (idClass s ≫ f) (idClass t) = idClass (s + t) ≫ pairsTensor f (𝟙 _) := by
  rw [← pairsTensor_idClass, pairsTensor_comp, Category.comp_id]

theorem idClass_pairsTensor_comp {s t t' : ℕ}
    (g : (KirbyTangleCat.mk (2 * t)) ⟶ ⟨2 * t'⟩) :
    pairsTensor (idClass s) (idClass t ≫ g) = idClass (s + t) ≫ pairsTensor (𝟙 _) g := by
  rw [← pairsTensor_idClass, pairsTensor_comp, Category.comp_id]

theorem eqToHom_idClass {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) h) ≫ idClass b =
      idClass a ≫ eqToHom (congrArg (fun n => (KirbyTangleCat.mk (2 * n))) h) := by
  subst h
  simp

/-- The braiding of two objects: the first bundle of handles passes over the second. -/
def braidIso (X Y : Genera) : X ⊗ Y ≅ Y ⊗ X where
  hom := ofTangle (idClass (X.genus + Y.genus) ≫ braidClass X.genus Y.genus) (by
    change idClass _ ≫ (idClass _ ≫ braidClass _ _) ≫ idClass (Y.genus + X.genus) = _
    rw [← Category.assoc, ← Category.assoc, idClass_comp_idClass, Category.assoc,
      ← idClass_comp_braidClass, ← Category.assoc, idClass_comp_idClass])
  inv := ofTangle (idClass (Y.genus + X.genus) ≫ braidClassInv X.genus Y.genus) (by
    change idClass _ ≫ (idClass _ ≫ braidClassInv _ _) ≫ idClass (X.genus + Y.genus) = _
    rw [← Category.assoc, ← Category.assoc, idClass_comp_idClass, Category.assoc,
      ← idClass_comp_braidClassInv, ← Category.assoc, idClass_comp_idClass])
  hom_inv_id := hom_ext (by
    change (idClass _ ≫ braidClass _ _) ≫ idClass _ ≫ braidClassInv _ _ = idClass _
    rw [← Category.assoc, Category.assoc (idClass (X.genus + Y.genus)),
      ← idClass_comp_braidClass, ← Category.assoc, idClass_comp_idClass, Category.assoc,
      braidClass_comp_inv, Category.comp_id])
  inv_hom_id := hom_ext (by
    change (idClass _ ≫ braidClassInv _ _) ≫ idClass _ ≫ braidClass _ _ = idClass _
    rw [← Category.assoc, Category.assoc (idClass (Y.genus + X.genus)),
      ← idClass_comp_braidClassInv, ← Category.assoc, idClass_comp_idClass, Category.assoc,
      braidClassInv_comp, Category.comp_id])

/-- The first bundle of handles passes over the second. -/
@[reducible] def braidedCategory : BraidedCategory Genera :=
  BraidedCategory.mk braidIso
    (fun X {Y Z} f => hom_ext (by
      change pairsTensor (idClass _) (tangle f) ≫ idClass _ ≫ braidClass _ _ =
        (idClass _ ≫ braidClass _ _) ≫ pairsTensor (tangle f) (idClass _)
      rw [← Category.assoc, ← pairsTensor_idClass, pairsTensor_comp, idClass_comp_idClass,
        tangle_comp_idClass, Category.assoc, ← pairsTensor_braidClass, ← Category.assoc,
        ← pairsTensor_idClass, pairsTensor_comp, idClass_comp_idClass, idClass_comp_tangle]))
    (fun {X Y} f Z => hom_ext (by
      change pairsTensor (tangle f) (idClass _) ≫ idClass _ ≫ braidClass _ _ =
        (idClass _ ≫ braidClass _ _) ≫ pairsTensor (idClass _) (tangle f)
      rw [← Category.assoc, ← pairsTensor_idClass, pairsTensor_comp, idClass_comp_idClass,
        tangle_comp_idClass, Category.assoc, ← pairsTensor_braidClass, ← Category.assoc,
        ← pairsTensor_idClass, pairsTensor_comp, idClass_comp_idClass, idClass_comp_tangle]))
    (fun X Y Z => hom_ext (by
      simp only [associator_eq, eqToIso.hom, tangle_comp, tangle_eqToHom]
      change (idClass (X.genus + Y.genus + Z.genus) ≫ eqToHom _) ≫
          (idClass (X.genus + (Y.genus + Z.genus)) ≫ braidClass X.genus (Y.genus + Z.genus)) ≫
            (idClass (Y.genus + Z.genus + X.genus) ≫ eqToHom _) =
        pairsTensor (idClass _ ≫ braidClass X.genus Y.genus) (idClass Z.genus) ≫
          (idClass (Y.genus + X.genus + Z.genus) ≫ eqToHom _) ≫
            pairsTensor (idClass Y.genus) (idClass _ ≫ braidClass X.genus Z.genus)
      rw [pairsTensor_comp_idClass, idClass_pairsTensor_comp]
      have hP : pairsTensor (braidClass X.genus Y.genus) (𝟙 _) ≫
          idClass (Y.genus + X.genus + Z.genus) = idClass (X.genus + Y.genus + Z.genus) ≫
            pairsTensor (braidClass X.genus Y.genus) (𝟙 _) := by
        rw [← pairsTensor_idClass (Y.genus + X.genus) Z.genus, pairsTensor_comp,
          ← idClass_comp_braidClass, ← pairsTensor_idClass (X.genus + Y.genus) Z.genus,
          pairsTensor_comp, Category.comp_id, Category.id_comp]
      simp only [Category.assoc]
      rw [reassoc_of% hP,
        reassoc_of% (eqToHom_idClass (Nat.add_assoc Y.genus X.genus Z.genus)),
        reassoc_of% hP, reassoc_of% (idClass_comp_braidClass X.genus (Y.genus + Z.genus)).symm,
        reassoc_of% (idClass_comp_idClass (X.genus + (Y.genus + Z.genus))),
        reassoc_of% (eqToHom_idClass (Nat.add_assoc X.genus Y.genus Z.genus))]
      simp only [reassoc_of% (idClass_comp_idClass (X.genus + Y.genus + Z.genus))]
      rw [← braidClass_add_right]))
    (fun X Y Z => hom_ext (by
      simp only [associator_eq, eqToIso.inv, tangle_comp, tangle_eqToHom]
      change (idClass (X.genus + (Y.genus + Z.genus)) ≫ eqToHom _) ≫
          (idClass (X.genus + Y.genus + Z.genus) ≫ braidClass (X.genus + Y.genus) Z.genus) ≫
            (idClass (Z.genus + (X.genus + Y.genus)) ≫ eqToHom _) =
        pairsTensor (idClass X.genus) (idClass _ ≫ braidClass Y.genus Z.genus) ≫
          (idClass (X.genus + (Z.genus + Y.genus)) ≫ eqToHom _) ≫
            pairsTensor (idClass _ ≫ braidClass X.genus Z.genus) (idClass Y.genus)
      rw [pairsTensor_comp_idClass, idClass_pairsTensor_comp]
      have hP : pairsTensor (𝟙 _) (braidClass Y.genus Z.genus) ≫
          idClass (X.genus + (Z.genus + Y.genus)) = idClass (X.genus + (Y.genus + Z.genus)) ≫
            pairsTensor (𝟙 _) (braidClass Y.genus Z.genus) := by
        rw [← pairsTensor_idClass X.genus (Z.genus + Y.genus), pairsTensor_comp,
          ← idClass_comp_braidClass, ← pairsTensor_idClass X.genus (Y.genus + Z.genus),
          pairsTensor_comp, Category.comp_id, Category.id_comp]
      simp only [Category.assoc]
      rw [reassoc_of% hP,
        reassoc_of% (eqToHom_idClass (Nat.add_assoc X.genus Z.genus Y.genus).symm),
        reassoc_of% hP, reassoc_of% (idClass_comp_braidClass (X.genus + Y.genus) Z.genus).symm,
        reassoc_of% (idClass_comp_idClass (X.genus + Y.genus + Z.genus)),
        reassoc_of% (eqToHom_idClass (Nat.add_assoc X.genus Y.genus Z.genus).symm)]
      simp only [reassoc_of% (idClass_comp_idClass (X.genus + (Y.genus + Z.genus)))]
      rw [← braidClass_add_left]))

end Genera

/-- Genera with admissible classes, boundary connected sum and the crossings of bundles, in one
package. -/
@[instance_reducible] def bundle :
    Σ' (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C), BraidedCategory C :=
  ⟨Genera, Genera.category, Genera.monoidalCategory, Genera.braidedCategory⟩

/-- The admissible Kirby tangles of which a morphism is the class up to 2-deformation. -/
def Genera.representatives (X Y : Genera) (f : X.toKaroubi ⟶ Y.toKaroubi) :
    Set (KirbyDiagram (2 * X.genus) (2 * Y.genus)) :=
  {T | FurtherTheory.KirbyArcs.IsAdmissible T ∧ homMk T = f.f}

/-- The package `bundle`, each object with half its number of ends and each morphism with the
admissible Kirby tangles of which it is the class. -/
@[instance_reducible] def tangleBundle :
    Σ' (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (s : C → ℕ), ∀ X Y : C, (X ⟶ Y) → Set (KirbyDiagram (2 * s X) (2 * s Y)) :=
  ⟨bundle.1, bundle.2.1, bundle.2.2.1, bundle.2.2.2, Genera.genus, Genera.representatives⟩

end HandlebodyCat

/-- The category of admissible Kirby tangles up to 2-deformation, the source's diagrammatic category
4KT, as the package `Kirby.HandlebodyCat.tangleBundle`: its objects are given by `g ≥ 0`, standing
for `2 g` ends, its morphisms are the admissible classes of Kirby tangles composed by stacking, each
with the admissible Kirby tangles in it, its tensor product is juxtaposition and its braiding
crosses bundles of strands.  The type is that of the objects, the three instances after it being
further components of the package.  It takes the place of the category of relative 2-handlebodies
in the sense of the Convention below.  Relative 2-handlebodies with smooth attaching maps, up to
isotopies, cancelling pairs and handle slides, form an equivalent braided monoidal category: see
`Kirby.HandlebodyCategorySanity.exists_braided_equivalence`.

See more: bbrp-algebraic-presentation-4 p.39
See more: bbrp-algebraic-presentation-4 p.38
Convention: the category 4KT of p. 39 stands for 4HB of p. 38 by the source's equivalence: morphisms are 2-deformation classes of admissible Kirby tangles in place of the relative 2-handlebodies they represent, and a class is admissible exactly when the identity diagrams fix it (Remark KT/rmk). -/
abbrev HandlebodyCat : Type 1 :=
  HandlebodyCat.tangleBundle.1

namespace HandlebodyCat

/-- The object of a given genus. -/
abbrev mk (g : ℕ) : HandlebodyCat :=
  (⟨g⟩ : Genera)

/-- The genus of an object. -/
abbrev genus (X : HandlebodyCat) : ℕ :=
  Genera.genus X

/-- The object `1`, of genus one: a single solid torus `S¹ × B²`, the one whose tensor powers
are all objects.  It is not the monoidal unit, which has genus zero.

See more: bbrp-algebraic-presentation-4 p.44
See more: bbrp-algebraic-presentation-4 p.38 -/
abbrev one : HandlebodyCat :=
  mk 1

/-- The category of 4-dimensional relative 2-handlebodies up to 2-deformation, through admissible
Kirby tangles.  A morphism from `g` to `h` is a class of Kirby tangles from `2 g` to `2 h` ends
which is unchanged by stacking the identity diagrams below and above, that is, the class of an
admissible Kirby tangle; composition stacks, and the identity is the class of the identity
diagram, each bottom arc and top arc of a pair sharing one dotted unknot.

See more: bbrp-algebraic-presentation-4 p.38
See more: bbrp-algebraic-presentation-4 p.39
Convention: handlebodies are given through the equivalent category of admissible Kirby tangles, as in the source; a class is admissible exactly when the identity diagrams fix it, by the source's remark that composing with them brings admissible tangles to standard form. -/
instance category : Category HandlebodyCat :=
  bundle.2.1

/-- The monoidal structure of boundary connected sum: genera add, admissible tangles stand side
by side from left to right, and the unit has genus zero.

See more: bbrp-algebraic-presentation-4 p.38
See more: bbrp-algebraic-presentation-4 p.39 -/
instance monoidalCategory : MonoidalCategory HandlebodyCat :=
  bundle.2.2.1

/-- Handlebodies are braided by the crossings of bundles of their handles: the first bundle
passes over the second, closed off by identity diagrams.

See more: bbrp-algebraic-presentation-4 p.39 -/
instance braidedCategory : BraidedCategory HandlebodyCat :=
  bundle.2.2.2

/-- The admissible Kirby tangles of which a morphism is the class up to 2-deformation. -/
def representatives {X Y : HandlebodyCat} (f : X ⟶ Y) :
    Set (KirbyDiagram (2 * X.genus) (2 * Y.genus)) :=
  tangleBundle.2.2.2.2.2 X Y f

/-- The Kirby tangle class of a morphism. -/
def tangle {X Y : HandlebodyCat} (f : X ⟶ Y) :
    (KirbyTangleCat.mk (2 * X.genus)) ⟶ ⟨2 * Y.genus⟩ :=
  Genera.tangle f

@[ext]
theorem hom_ext {X Y : HandlebodyCat} {f g : X ⟶ Y} (h : tangle f = tangle g) : f = g :=
  Genera.hom_ext h

theorem tangle_comp {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    tangle (f ≫ g) = tangle f ≫ tangle g :=
  rfl

theorem tangle_id (X : HandlebodyCat) : tangle (𝟙 X) = idClass X.genus :=
  rfl

theorem idClass_comp_tangle {X Y : HandlebodyCat} (f : X ⟶ Y) :
    idClass X.genus ≫ tangle f = tangle f :=
  Genera.idClass_comp_tangle f

theorem tangle_comp_idClass {X Y : HandlebodyCat} (f : X ⟶ Y) :
    tangle f ≫ idClass Y.genus = tangle f :=
  Genera.tangle_comp_idClass f

/-- The morphism with a given Kirby tangle class that the identity diagrams fix. -/
def ofTangle {X Y : HandlebodyCat} (f : (KirbyTangleCat.mk (2 * X.genus)) ⟶ ⟨2 * Y.genus⟩)
    (h : idClass X.genus ≫ f ≫ idClass Y.genus = f) : X ⟶ Y :=
  Genera.ofTangle f h

/-- The morphism of a diagram, closed off by the identity diagrams. -/
def ofDiagram {g h : ℕ} (T : KirbyDiagram (2 * g) (2 * h)) :
    (HandlebodyCat.mk g) ⟶ ⟨h⟩ :=
  Genera.ofDiagram T

theorem tangle_eqToHom {X Y : HandlebodyCat} (h : X = Y) :
    tangle (eqToHom h) = idClass X.genus ≫ eqToHom (by rw [h]) :=
  Genera.tangle_eqToHom h

/-- Juxtaposition of morphisms. -/
def tensorMor {X₁ Y₁ X₂ Y₂ : HandlebodyCat} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (HandlebodyCat.mk (X₁.genus + X₂.genus)) ⟶ ⟨Y₁.genus + Y₂.genus⟩ :=
  Genera.tensorMor f g

theorem id_tensorHom_eqToHom {X Y : HandlebodyCat} (h : X = Y) (Z : HandlebodyCat) :
    (𝟙 Z ⊗ₘ eqToHom h) = eqToHom (by rw [h]) := by
  subst h
  exact Genera.tensorMor_id _ _

theorem associator_eq (X Y Z : HandlebodyCat) :
    α_ X Y Z = eqToIso (congrArg HandlebodyCat.mk (Nat.add_assoc X.genus Y.genus Z.genus)) :=
  rfl

theorem leftUnitor_eq (X : HandlebodyCat) :
    λ_ X = eqToIso (congrArg HandlebodyCat.mk (Nat.zero_add X.genus)) :=
  rfl

theorem rightUnitor_eq (X : HandlebodyCat) :
    ρ_ X = eqToIso (congrArg HandlebodyCat.mk (Nat.add_zero X.genus)) :=
  rfl

theorem tangle_tensorHom {X₁ Y₁ X₂ Y₂ : HandlebodyCat} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tangle (f ⊗ₘ g) = pairsTensor (tangle f) (tangle g) :=
  rfl

end HandlebodyCat

end Kirby
