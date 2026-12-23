/-
A functor of pairs of 1-morphisms, read on the sources of transfers.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HorizontalArrows
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer

/-!
# Functors of pairs read on the sources of transfers

Let three transfers read categories of 1-morphisms and let functors of two of them to the third
commute with composition. Then they give functors of pairs of 1-morphisms of the sources to the
third source, and these commute with composition, naturally.

* `FusionFieldTheory.Handles.pairSlice`: the functors of pairs.
* `FusionFieldTheory.Handles.exists_pairSlice_comp`: **they commute with composition.**
-/

open CategoryTheory Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open Dualizable

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅ w₆ v₆ u₆

variable {T₁ : Type u₁} [Bicategory.{w₁, v₁} T₁] {T₂ : Type u₂} [Bicategory.{w₂, v₂} T₂]
  {T₃ : Type u₃} [Bicategory.{w₃, v₃} T₃] {B₁ : Type u₄} [Bicategory.{w₄, v₄} B₁]
  {B₂ : Type u₅} [Bicategory.{w₅, v₅} B₂] {B₃ : Type u₆} [Bicategory.{w₆, v₆} B₃]
  {κ : Type} {q₁ : κ → T₁} {q₂ : κ → T₂} {q₃ : κ → T₃} {p₁ : κ → B₁} {p₂ : κ → B₂} {p₃ : κ → B₃}
  (Φ₁ : HomTransfer q₁ p₁) (Φ₂ : HomTransfer q₂ p₂) (Φ₃ : HomTransfer q₃ p₃)
  (H : ∀ i j, (p₁ i ⟶ p₁ j) × (p₂ i ⟶ p₂ j) ⥤ (p₃ i ⟶ p₃ j))

/-- The functor of pairs of 1-morphisms of the sources. -/
def pairSlice (i j : κ) : (q₁ i ⟶ q₁ j) × (q₂ i ⟶ q₂ j) ⥤ (q₃ i ⟶ q₃ j) :=
  ((Φ₁.equiv i j).functor.prod (Φ₂.equiv i j).functor ⋙ H i j) ⋙ (Φ₃.equiv i j).inverse

/-- Read at the 1-morphisms of the third transfer it is the given functor. -/
def pairSliceIso (i j : κ) :
    pairSlice Φ₁ Φ₂ Φ₃ H i j ⋙ (Φ₃.equiv i j).functor ≅
      (Φ₁.equiv i j).functor.prod (Φ₂.equiv i j).functor ⋙ H i j :=
  Functor.isoWhiskerLeft ((Φ₁.equiv i j).functor.prod (Φ₂.equiv i j).functor ⋙ H i j)
      (Φ₃.equiv i j).counitIso ≪≫ Functor.rightUnitor _

/-- A functor of pairs at a value. -/
theorem nonempty_pairSlice_obj_iso {i j : κ} {f : q₁ i ⟶ q₁ j} {g : q₂ i ⟶ q₂ j}
    {h : q₃ i ⟶ q₃ j} (e : (H i j).obj
      ((Φ₁.equiv i j).functor.obj f, (Φ₂.equiv i j).functor.obj g) ≅
        (Φ₃.equiv i j).functor.obj h) :
    Nonempty ((pairSlice Φ₁ Φ₂ Φ₃ H i j).obj (f, g) ≅ h) :=
  ⟨(Φ₃.equiv i j).functor.preimageIso ((pairSliceIso Φ₁ Φ₂ Φ₃ H i j).app (f, g) ≪≫ e)⟩

/-- A transfer takes composition to composition, naturally in both. -/
def transferCompIso {T : Type*} [Bicategory T] {B : Type*} [Bicategory B] {q : κ → T} {p : κ → B}
    (Φ : HomTransfer q p) (i j l : κ) :
    (Φ.equiv i j).functor.prod (Φ.equiv j l).functor ⋙ compBifunctor (p i) (p j) (p l) ≅
      compBifunctor (q i) (q j) (q l) ⋙ (Φ.equiv i l).functor :=
  NatIso.ofComponents (fun x => Φ.compIso x.1 x.2) fun {x y} φ => by
    change ((Φ.equiv i j).functor.map φ.1 ▷ _ ≫ _ ◁ (Φ.equiv j l).functor.map φ.2) ≫ _ =
      _ ≫ (Φ.equiv i l).functor.map (φ.1 ▷ x.2 ≫ y.1 ◁ φ.2)
    rw [Category.assoc, Φ.compIso_natural_right, ← Category.assoc, Φ.compIso_natural_left,
      Category.assoc, ← Functor.map_comp]

/-- **The functors of pairs commute with composition.** -/
theorem exists_pairSlice_comp
    (hH : ∀ i j l, ∃ ι : ∀ a a', (H i j).obj a ≫ (H j l).obj a' ≅
        (H i l).obj (a.1 ≫ a'.1, a.2 ≫ a'.2),
      ∀ {a b a' b'} (φ : a ⟶ b) (φ' : a' ⟶ b'),
        ((H i j).map φ ▷ (H j l).obj a' ≫ (H i j).obj b ◁ (H j l).map φ') ≫ (ι b b').hom =
          (ι a a').hom ≫ (H i l).map
            (Prod.mkHom (φ.1 ▷ a'.1 ≫ b.1 ◁ φ'.1) (φ.2 ▷ a'.2 ≫ b.2 ◁ φ'.2)))
    (i j l : κ) :
    let N := pairSlice Φ₁ Φ₂ Φ₃ H
    ∃ ι : ∀ (d : (q₁ i ⟶ q₁ j) × (q₂ i ⟶ q₂ j)) (b : (q₁ j ⟶ q₁ l) × (q₂ j ⟶ q₂ l)),
        (N i j).obj d ≫ (N j l).obj b ≅ (N i l).obj (d.1 ≫ b.1, d.2 ≫ b.2),
      ∀ {d d'} (φ : d ⟶ d') {b b'} (ψ : b ⟶ b'),
        ((N i j).map φ ▷ (N j l).obj b ≫ (N i j).obj d' ◁ (N j l).map ψ) ≫ (ι d' b').hom =
          (ι d b).hom ≫ (N i l).map
            (Prod.mkHom (φ.1 ▷ b.1 ≫ d'.1 ◁ ψ.1) (φ.2 ▷ b.2 ≫ d'.2 ◁ ψ.2)) := by
  intro N
  obtain ⟨ι, hι⟩ := hH i j l
  let S : ∀ a b, (q₁ a ⟶ q₁ b) × (q₂ a ⟶ q₂ b) ⥤ (p₃ a ⟶ p₃ b) := fun a b =>
    (Φ₁.equiv a b).functor.prod (Φ₂.equiv a b).functor ⋙ H a b
  let C := ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙
      compBifunctor (q₁ i) (q₁ j) (q₁ l)).prod'
    ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙
      compBifunctor (q₂ i) (q₂ j) (q₂ l))
  let s : (S i j).prod (S j l) ⋙ compBifunctor (p₃ i) (p₃ j) (p₃ l) ≅ C ⋙ S i l :=
    NatIso.ofComponents
      (fun x => ι ((Φ₁.equiv i j).functor.obj x.1.1, (Φ₂.equiv i j).functor.obj x.1.2)
          ((Φ₁.equiv j l).functor.obj x.2.1, (Φ₂.equiv j l).functor.obj x.2.2) ≪≫
        (H i l).mapIso (Iso.prod ((transferCompIso Φ₁ i j l).app (x.1.1, x.2.1))
          ((transferCompIso Φ₂ i j l).app (x.1.2, x.2.2))))
      fun {x y} φ => by
        refine (congrArg (· ≫ _) (rfl : _ = (H i j).map (Prod.mkHom
          ((Φ₁.equiv i j).functor.map φ.1.1) ((Φ₂.equiv i j).functor.map φ.1.2)) ▷ _ ≫ _ ◁
            (H j l).map (Prod.mkHom ((Φ₁.equiv j l).functor.map φ.2.1)
              ((Φ₂.equiv j l).functor.map φ.2.2)))).trans ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hι _ _))).trans
          ((Category.assoc _ _ _).trans ((congrArg ((ι _ _).hom ≫ ·) ?_).trans
            (Category.assoc _ _ _).symm))
        exact ((H i l).map_comp _ _).symm.trans ((congrArg (H i l).map (Prod.ext
          ((transferCompIso Φ₁ i j l).hom.naturality (Prod.mkHom φ.1.1 φ.2.1))
          ((transferCompIso Φ₂ i j l).hom.naturality (Prod.mkHom φ.1.2 φ.2.2)))).trans
            ((H i l).map_comp _ _))
  let κN : (N i j).prod (N j l) ⋙ compBifunctor (q₃ i) (q₃ j) (q₃ l) ≅ C ⋙ N i l :=
    Functor.fullyFaithfulCancelRight (Φ₃.equiv i l).functor
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft ((N i j).prod (N j l)) (transferCompIso Φ₃ i j l).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (NatIso.ofComponents
            (fun x => Iso.prod ((pairSliceIso Φ₁ Φ₂ Φ₃ H i j).app x.1)
              ((pairSliceIso Φ₁ Φ₂ Φ₃ H j l).app x.2))
            fun φ => Prod.ext ((pairSliceIso Φ₁ Φ₂ Φ₃ H i j).hom.naturality φ.1)
              ((pairSliceIso Φ₁ Φ₂ Φ₃ H j l).hom.naturality φ.2) :
            (N i j).prod (N j l) ⋙ (Φ₃.equiv i j).functor.prod (Φ₃.equiv j l).functor ≅
              (S i j).prod (S j l)) _ ≪≫
        s ≪≫ Functor.isoWhiskerLeft _ (pairSliceIso Φ₁ Φ₂ Φ₃ H i l).symm ≪≫
        (Functor.associator _ _ _).symm)
  exact ⟨fun d b => κN.app (d, b), fun {_ _} φ {_ _} ψ => κN.hom.naturality (Prod.mkHom φ ψ)⟩

end FusionFieldTheory.Handles
