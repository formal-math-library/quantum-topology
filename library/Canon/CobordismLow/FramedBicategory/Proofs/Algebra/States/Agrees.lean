import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Extract
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Congruence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural

/-!
# Cells that agree after the pair is pulled out

Two forms of paths agree along an invertible 2-cell when the pair is inserted equally often and,
for at most one insertion, the cell is a member of a given congruence of cells of paths of `G`.

## Main definitions

* `CobordismLow.Agrees`: two forms agree along a cell.
* `CobordismLow.Inserted`: a cell of paths of extended layers along which their forms agree.

## Main results

* `CobordismLow.Inserted.refl`, `symm`, `trans`, `prepend`.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {G : List O → List O → Type g}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {d : unit ⟶ tensorObj (obj a) (obj b)}
  (C : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop)
  {L L' L'' : List O}

variable (d) in
/-- Two forms agree along a cell. -/
inductive Agrees : ∀ E E' : Extracted a b G L L', (E.eval hom d ≅ E'.eval hom d) → Prop
  /-- Without insertions the cell is a member. -/
  | none {q q' : Layers G L L'} {m : q.eval obj hom ≅ q'.eval obj hom} (hm : C m) :
      Agrees (.none q) (.none q') m
  /-- Behind one insertion the cell is a member. -/
  | once {q q' : Layers G (a :: b :: L) L'} {m : q.eval obj hom ≅ q'.eval obj hom} (hm : C m) :
      Agrees (.once q) (.once q') (whiskerLeftIso _ m)
  /-- Several insertions are not compared. -/
  | many {p p' : Layers (InsertLayer a b G) L L'}
      (θ : p.eval obj (InsertLayer.eval hom d) ≅ p'.eval obj (InsertLayer.eval hom d)) :
      Agrees (.many p) (.many p') θ

variable (d) in
/-- A cell of extended paths along which their forms agree. -/
def Inserted {p q : Layers (InsertLayer a b G) L L'}
    (κ : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj (InsertLayer.eval hom d)) : Prop :=
  Agrees d C (extract p) (extract q) ((extractIso hom d p).symm ≪≫ κ ≪≫ extractIso hom d q)

/-- A cell behind a first square, conjugated through it. -/
theorem conj_square {B : Type u} [Bicategory.{w, v} B] {x y z x' y' : B} {f : x ⟶ y}
    {g : x ⟶ y} {h : y ⟶ z} {h' : y ⟶ z} {P : y ⟶ y'} {q q' : y' ⟶ z} {P' : x ⟶ x'}
    {g' : x' ⟶ y'} (j : f ≅ g) (s : g ≫ P ≅ P' ≫ g') (i : h ≅ P ≫ q) (i' : h' ≅ P ≫ q')
    (m : q ≅ q') :
    ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso s q ≪≫
          α_ _ _ _).symm ≪≫
        whiskerLeftIso f (i ≪≫ whiskerLeftIso P m ≪≫ i'.symm) ≪≫
        ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ i') ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso s q' ≪≫
          α_ _ _ _) = whiskerLeftIso P' (whiskerLeftIso g' m) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp [whisker_exchange_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (s.inv ≫ j.inv ▷ P) ▷ q ⊗≫ ((f ≫ P) ◁ m.hom ≫ (j.hom ▷ P) ▷ q') ⊗≫
          s.hom ▷ q' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (s.inv ≫ (j.inv ≫ j.hom) ▷ P) ▷ q ⊗≫ ((g ≫ P) ◁ m.hom ≫ s.hom ▷ q') ⊗≫
          𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (s.inv ≫ (j.inv ≫ j.hom) ▷ P ≫ s.hom) ▷ q ⊗≫ (P' ≫ g') ◁ m.hom ⊗≫
          𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by simp only [Iso.inv_hom_id, id_whiskerRight, Category.id_comp]; bicategory

/-- A cell behind a first layer with a pair, conjugated through it. -/
theorem conj_pair {B : Type u} [Bicategory.{w, v} B] {x x' y z : B} {f : x ⟶ y} {P : x ⟶ x'}
    {r : x' ⟶ y} {h h' q q' : y ⟶ z} {rq rq' : x' ⟶ z} (j : f ≅ P ≫ r) (A : rq ≅ r ≫ q)
    (A' : rq' ≅ r ≫ q') (i : h ≅ q) (i' : h' ≅ q') (m : q ≅ q') :
    ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P A.symm).symm ≪≫
        whiskerLeftIso f (i ≪≫ m ≪≫ i'.symm) ≪≫
        ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ i') ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P A'.symm) =
      whiskerLeftIso P (A ≪≫ whiskerLeftIso r m ≪≫ A'.symm) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp [whisker_exchange_assoc]

/-- A cell behind a first layer, conjugated through it. -/
theorem conj_layer {B : Type u} [Bicategory.{w, v} B] {x y z : B} {f g : x ⟶ y}
    {h h' q q' : y ⟶ z} (j : f ≅ g) (i : h ≅ q) (i' : h' ≅ q') (m : q ≅ q') :
    (whiskerRightIso j _ ≪≫ whiskerLeftIso _ i).symm ≪≫
        whiskerLeftIso f (i ≪≫ m ≪≫ i'.symm) ≪≫
        (whiskerRightIso j _ ≪≫ whiskerLeftIso _ i') = whiskerLeftIso g m := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp [whisker_exchange_assoc]
  rw [whisker_exchange, inv_hom_whiskerRight_assoc]

variable {C} (hC : IsLayerCongruence (obj := obj) (hom := hom) C)

/-- Agreement depends on the cell only. -/
theorem Agrees.of_eq {E E' : Extracted a b G L L'} {θ θ' : E.eval hom d ≅ E'.eval hom d}
    (h : Agrees d C E E' θ) (e : θ.hom = θ'.hom) : Agrees d C E E' θ' :=
  Iso.ext e ▸ h

include hC in
/-- Every form agrees with itself. -/
theorem Agrees.refl : ∀ E : Extracted a b G L L', Agrees d C E E (Iso.refl _)
  | .none q => .none (hC.refl q)
  | .once q => (Agrees.once (hC.refl q)).of_eq (by simp)
  | .many _ => .many _

include hC in
/-- Agreement is symmetric. -/
theorem Agrees.symm {E E' : Extracted a b G L L'} {θ : E.eval hom d ≅ E'.eval hom d}
    (h : Agrees d C E E' θ) : Agrees d C E' E θ.symm := by
  cases h with
  | none hm => exact .none (hC.symm hm)
  | once hm => exact (Agrees.once (hC.symm hm)).of_eq rfl
  | many => exact .many _

include hC in
/-- Agreement is transitive. -/
theorem Agrees.trans {E E' E'' : Extracted a b G L L'} {θ : E.eval hom d ≅ E'.eval hom d}
    {θ' : E'.eval hom d ≅ E''.eval hom d} (h : Agrees d C E E' θ) (h' : Agrees d C E' E'' θ') :
    Agrees d C E E'' (θ ≪≫ θ') := by
  cases h with
  | none hm =>
    cases h' with
    | none hm' => exact .none (hC.trans hm hm')
  | once hm =>
    cases h' with
    | once hm' => exact (Agrees.once (hC.trans hm hm')).of_eq (by simp)
  | many =>
    cases h' with
    | many => exact .many _

include hC in
/-- A first layer preserves agreement. -/
theorem Agrees.cons (f : Layer (InsertLayer a b G) L L') {p q : Layers (InsertLayer a b G) L' L''}
    (s : InsertSplit a b G L L') (j : f.eval obj (InsertLayer.eval hom d) ≅ s.eval hom d)
    {E E' : Extracted a b G L' L''} (i : p.eval obj (InsertLayer.eval hom d) ≅ E.eval hom d)
    (i' : q.eval obj (InsertLayer.eval hom d) ≅ E'.eval hom d)
    {κ : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj (InsertLayer.eval hom d)}
    (h : Agrees d C E E' (i.symm ≪≫ κ ≪≫ i')) :
    Agrees d C (Extracted.cons (.cons f p) s E) (Extracted.cons (.cons f q) s E')
      ((Extracted.consIso hom d f p s j E i).symm ≪≫ whiskerLeftIso _ κ ≪≫
        Extracted.consIso hom d f q s j E' i') := by
  obtain ⟨θ, rfl⟩ : ∃ θ, κ = i ≪≫ θ ≪≫ i'.symm :=
    ⟨i.symm ≪≫ κ ≪≫ i', by ext; simp⟩
  replace h : Agrees d C E E' θ := h.of_eq (by simp)
  cases s with
  | base g =>
    cases h with
    | none hm =>
      refine (Agrees.none (hC.prepend g hm)).of_eq ?_
      exact (congrArg Iso.hom (conj_layer j i i' _)).symm
    | @once q₁ q₂ m hm =>
      exact (Agrees.once (hC.prepend (.cons a (.cons b g)) hm)).of_eq
        (congrArg Iso.hom (conj_square j (coevHeadNat d (g.eval obj hom)) i i' m)).symm
    | many => exact .many _
  | ins post =>
    cases h with
    | @none q₁ q₂ m hm =>
      exact (Agrees.once (hC.prependPath post hm)).of_eq
        (congrArg Iso.hom (conj_pair j (post.evalAppend obj hom q₁)
          (post.evalAppend obj hom q₂) i i' m)).symm
    | once => exact .many _
    | many => exact .many _

namespace Inserted

include hC in
/-- The identity of a path. -/
theorem refl (p : Layers (InsertLayer a b G) L L') :
    Inserted d C (Iso.refl (p.eval obj (InsertLayer.eval hom d))) :=
  (Agrees.refl hC (extract p)).of_eq (by simp)

include hC in
/-- Inverses. -/
theorem symm {p q : Layers (InsertLayer a b G) L L'}
    {κ : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj (InsertLayer.eval hom d)}
    (h : Inserted d C κ) : Inserted d C κ.symm :=
  (Agrees.symm hC h).of_eq (by simp)

include hC in
/-- Composites. -/
theorem trans {p q r : Layers (InsertLayer a b G) L L'}
    {κ : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj (InsertLayer.eval hom d)}
    {κ' : q.eval obj (InsertLayer.eval hom d) ≅ r.eval obj (InsertLayer.eval hom d)}
    (h : Inserted d C κ) (h' : Inserted d C κ') : Inserted d C (κ ≪≫ κ') :=
  (Agrees.trans hC h h').of_eq (by simp)

include hC in
/-- A layer in front. -/
theorem prepend (f : Layer (InsertLayer a b G) L L') {p q : Layers (InsertLayer a b G) L' L''}
    {κ : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj (InsertLayer.eval hom d)}
    (h : Inserted d C κ) : Inserted d C (p := .cons f p) (q := .cons f q)
      (whiskerLeftIso (f.eval obj (InsertLayer.eval hom d)) κ) :=
  Agrees.cons hC f (insertSplit f) (insertSplitIso hom d f) _ _ h

end Inserted

end CobordismLow
