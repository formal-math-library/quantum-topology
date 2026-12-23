/-
Functors on endomorphisms that are monoidal in the homotopy bicategories.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.MarkedMap
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingPairs
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge

/-!
# Monoidal lifts

A functor between the endomorphisms of two objects of complete fold Segal spaces lifts monoidally
if, read in the homotopy bicategories, it is isomorphic to a monoidal functor. Maps of fold Segal
spaces do, and the property passes to composites, to inverses of equivalences and to the insertion
of a unit in a product.

* `HigherFusion.LiftsMonoidally`: the property.
* `HigherFusion.liftsMonoidally_pushArrow`: maps lift.
* `HigherFusion.LiftsMonoidally.comp`, `HigherFusion.LiftsMonoidally.inv`,
  `HigherFusion.LiftsMonoidally.insertUnit`: the closure properties.
-/

universe u v v' w w'

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

section Unit

variable (B : Type w) [Category.{v} B] [MonoidalCategory B] (B' : Type w') [Category.{v'} B']
  [MonoidalCategory B']

/-- The constant functor at the unit. -/
abbrev constUnit : B ⥤ B' :=
  (Functor.const B).obj (𝟙_ B')

end Unit

attribute [local instance] constUnitMonoidal

section Generic

variable {A : Type*} [Category A] {A₁ : Type*} [Category A₁] {A₂ : Type*} [Category A₂]
  {B : Type*} [Category B] [MonoidalCategory B] {B₁ : Type*} [Category B₁] [MonoidalCategory B₁]
  {B₂ : Type*} [Category B₂] [MonoidalCategory B₂] (r : A ⥤ B) (r₁ : A₁ ⥤ B₁) (r₂ : A₂ ⥤ B₂)
  [r.IsEquivalence] [r₁.IsEquivalence] [r₂.IsEquivalence]

/-- The inverse of an equivalence read as a monoidal functor is read as one. -/
theorem exists_monoidal_inv {F : A ⥤ A₁} [F.IsEquivalence] (W : B ⥤ B₁) [W.Monoidal]
    (e : r ⋙ W ≅ F ⋙ r₁) :
    ∃ W' : B₁ ⥤ B, ∃ _ : W'.Monoidal, Nonempty (r₁ ⋙ W' ≅ F.inv ⋙ r) := by
  have : (r ⋙ W).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have : W.IsEquivalence := Functor.isEquivalence_of_comp_left r W
  let : W.asEquivalence.functor.Monoidal := ‹W.Monoidal›
  exact ⟨W.asEquivalence.inverse, W.asEquivalence.inverseMonoidal,
    ⟨Functor.fullyFaithfulCancelRight W (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ W.asEquivalence.counitIso ≪≫ Functor.rightUnitor _ ≪≫
      (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ _ _).symm)⟩⟩

/-- Pairing with the unit and going back along a pair read monoidally is read monoidally. -/
theorem exists_monoidal_insertUnit {F₁ : A ⥤ A₁} {F₂ : A ⥤ A₂} [(F₁.prod' F₂).IsEquivalence]
    (W₁ : B ⥤ B₁) [W₁.Monoidal] (W₂ : B ⥤ B₂) [W₂.Monoidal] (e₁ : r ⋙ W₁ ≅ F₁ ⋙ r₁)
    (e₂ : r ⋙ W₂ ≅ F₂ ⋙ r₂) (b : A₂) (β : r₂.obj b ≅ 𝟙_ B₂) :
    ∃ W : B₁ ⥤ B, ∃ _ : W.Monoidal,
      Nonempty (r₁ ⋙ W ≅ ((𝟭 A₁).prod' ((Functor.const A₁).obj b) ⋙ (F₁.prod' F₂).inv) ⋙ r) := by
  let V := W₁.prod' W₂
  let R := r₁.prod r₂
  let eV : r ⋙ V ≅ F₁.prod' F₂ ⋙ R :=
    NatIso.ofComponents (fun x => Iso.prod (e₁.app x) (e₂.app x))
      fun f => Prod.ext (e₁.hom.naturality f) (e₂.hom.naturality f)
  have : R.IsEquivalence := (r₁.asEquivalence.prod r₂.asEquivalence).isEquivalence_functor
  have : (r ⋙ V).IsEquivalence := Functor.isEquivalence_of_iso eV.symm
  have : V.IsEquivalence := Functor.isEquivalence_of_comp_left r V
  let : V.asEquivalence.functor.Monoidal := (inferInstance : (W₁.prod' W₂).Monoidal)
  let := V.asEquivalence.inverseMonoidal
  let S : B₁ ⥤ B₁ × B₂ := (𝟭 B₁).prod' (constUnit B₁ B₂)
  let s := (𝟭 A₁).prod' ((Functor.const A₁).obj b)
  let eS : r₁ ⋙ S ≅ s ⋙ R :=
    NatIso.ofComponents (fun x => Iso.prod (Iso.refl _) β.symm) fun f =>
      Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (β.inv ≫ ·) (r₂.map_id b).symm)))
  refine ⟨S ⋙ V.asEquivalence.inverse, inferInstance, ⟨Functor.fullyFaithfulCancelRight V ?_⟩⟩
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft S V.asEquivalence.counitIso ≪≫ Functor.rightUnitor _) ≪≫
    eS ≪≫ Functor.isoWhiskerLeft s ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (F₁.prod' F₂).asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eV.symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm

end Generic

variable {n n₁ n₂ : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
  {X₁ : NUpleSimplicialSpace.{u} (n₁ + 2)} {X₂ : NUpleSimplicialSpace.{u} (n₂ + 2)}
  {hX : IsCompleteNFoldSegal X} {hX₁ : IsCompleteNFoldSegal X₁}
  {hX₂ : IsCompleteNFoldSegal X₂} {y : X.Obj} {y₁ : X₁.Obj} {y₂ : X₂.Obj}

/-- The endomorphisms of `y` as endomorphisms in the homotopy bicategory. -/
abbrev realizeAt (hX : IsCompleteNFoldSegal X) (y : X.Obj) :
    hoCat (X.homSpace y y) ⥤ (EndMonoidal (pt hX y))ᴹᵒᵖ :=
  markedRealize hX y (pt hX y) rfl

/-- In the homotopy bicategories the functor is isomorphic to a monoidal one. -/
def LiftsMonoidally (hX : IsCompleteNFoldSegal X) (hX₁ : IsCompleteNFoldSegal X₁)
    (F : hoCat (X.homSpace y y) ⥤ hoCat (X₁.homSpace y₁ y₁)) : Prop :=
  ∃ W : (EndMonoidal (pt hX y))ᴹᵒᵖ ⥤ (EndMonoidal (pt hX₁ y₁))ᴹᵒᵖ, ∃ _ : W.Monoidal,
    Nonempty (realizeAt hX y ⋙ W ≅ F ⋙ realizeAt hX₁ y₁)

/-- Maps of complete fold Segal spaces lift monoidally. -/
theorem liftsMonoidally_pushArrow {X' : NUpleSimplicialSpace.{u} (n + 2)} {y' : X'.Obj}
    (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X') (h : objMap g y = y') :
    LiftsMonoidally hX hX' (pushArrow g h) := by
  have key : ∀ m : MarkedBicat (isMarked_cells hX'), (markedMap g hX hX').obj (pt hX y) = m →
      ∀ hm : m.mark = objMark X' y',
        ∃ W : (EndMonoidal (pt hX y))ᴹᵒᵖ ⥤ (EndMonoidal m)ᴹᵒᵖ, ∃ _ : W.Monoidal,
          Nonempty (realizeAt hX y ⋙ W ≅ pushArrow g h ⋙ markedRealize hX' y' m hm) := by
    rintro m rfl hm
    exact ⟨markedMapFunctor g hX hX' (pt hX y), inferInstance,
      ⟨markedMapIso g h hX hX' (pt hX y) rfl⟩⟩
  refine key _ ?_ rfl
  have e : ∀ {m m' : MarkedBicat (isMarked_cells hX')}, m.mark = m'.mark → m = m' := by
    rintro ⟨a⟩ ⟨b⟩ rfl
    rfl
  exact e (markedMap_mark g h hX hX' rfl)

/-- Monoidal lifts compose. -/
theorem LiftsMonoidally.comp {F : hoCat (X.homSpace y y) ⥤ hoCat (X₁.homSpace y₁ y₁)}
    {G : hoCat (X₁.homSpace y₁ y₁) ⥤ hoCat (X₂.homSpace y₂ y₂)}
    (hF : LiftsMonoidally hX hX₁ F) (hG : LiftsMonoidally hX₁ hX₂ G) :
    LiftsMonoidally hX hX₂ (F ⋙ G) := by
  obtain ⟨W, _, ⟨e⟩⟩ := hF
  obtain ⟨V, _, ⟨d⟩⟩ := hG
  exact ⟨W ⋙ V, inferInstance, ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e V ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F d⟩⟩

/-- Isomorphic functors lift alike. -/
theorem LiftsMonoidally.of_iso {F G : hoCat (X.homSpace y y) ⥤ hoCat (X₁.homSpace y₁ y₁)}
    (hF : LiftsMonoidally hX hX₁ F) (i : F ≅ G) : LiftsMonoidally hX hX₁ G := by
  obtain ⟨W, hW, ⟨e⟩⟩ := hF
  exact ⟨W, hW, ⟨e ≪≫ Functor.isoWhiskerRight i _⟩⟩

/-- The inverse of an equivalence that lifts monoidally does. -/
theorem LiftsMonoidally.inv {F : hoCat (X.homSpace y y) ⥤ hoCat (X₁.homSpace y₁ y₁)}
    [F.IsEquivalence] (hF : LiftsMonoidally hX hX₁ F) : LiftsMonoidally hX₁ hX F.inv := by
  obtain ⟨W, _, ⟨e⟩⟩ := hF
  exact exists_monoidal_inv (realizeAt hX y) (realizeAt hX₁ y₁) W e

/-- A functor that lifts monoidally carries units to units. -/
theorem LiftsMonoidally.nonempty_iso_unit
    {F : hoCat (X.homSpace y y) ⥤ hoCat (X₁.homSpace y₁ y₁)} (hF : LiftsMonoidally hX hX₁ F)
    {p : hoCat (X.homSpace y y)} (h : Nonempty ((realizeAt hX y).obj p ≅ 𝟙_ _)) :
    Nonempty ((realizeAt hX₁ y₁).obj (F.obj p) ≅ 𝟙_ _) := by
  obtain ⟨W, _, ⟨e⟩⟩ := hF
  obtain ⟨i⟩ := h
  exact ⟨(e.app p).symm ≪≫ W.mapIso i ≪≫ (Functor.Monoidal.εIso W).symm⟩

/-- Where a pair of functors that lift monoidally is an equivalence, so does the functor that
pairs with the unit and goes back. -/
theorem LiftsMonoidally.insertUnit {F₁ : hoCat (X.homSpace y y) ⥤ hoCat (X₁.homSpace y₁ y₁)}
    {F₂ : hoCat (X.homSpace y y) ⥤ hoCat (X₂.homSpace y₂ y₂)} [(F₁.prod' F₂).IsEquivalence]
    (h₁ : LiftsMonoidally hX hX₁ F₁) (h₂ : LiftsMonoidally hX hX₂ F₂)
    (b : hoCat (X₂.homSpace y₂ y₂)) (β : (realizeAt hX₂ y₂).obj b ≅ 𝟙_ _) :
    LiftsMonoidally hX₁ hX
      ((𝟭 (hoCat (X₁.homSpace y₁ y₁))).prod' ((Functor.const _).obj b) ⋙
        (F₁.prod' F₂).inv) := by
  obtain ⟨W₁, _, ⟨e₁⟩⟩ := h₁
  obtain ⟨W₂, _, ⟨e₂⟩⟩ := h₂
  exact exists_monoidal_insertUnit (realizeAt hX y) (realizeAt hX₁ y₁) (realizeAt hX₂ y₂) W₁ W₂
    e₁ e₂ b β

end HigherFusion

end
