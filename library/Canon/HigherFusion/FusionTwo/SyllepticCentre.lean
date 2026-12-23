import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The sylleptic centre of a braided monoidal bicategory

The sylleptic centre, or Müger centre, `Z₂(B)` of a braided monoidal bicategory `B` has as
objects the objects `x` of `B` together with a trivialisation of the double braiding of `x` with
every object, natural and compatible with the tensor product. Its 1-morphisms are the 1-morphisms
of `B` that carry one trivialisation to the other, and its 2-morphisms are all 2-morphisms of `B`
between these.

## Main definitions

* `HigherFusion.SyllepticCentre Br`: the objects of the centre, with its bicategory instance;
  the hom categories inherit preadditive and linear structures.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- The braiding of the swapped pair, as a strong transformation back to the tensor product. -/
def braidingSwap (β : Braiding S) :
    (Bicategory.Prod.swap M M).toPseudofunctor.comp S.tensor ⟶ S.tensor where
  app p := β.hom.app (p.2, p.1)
  naturality f := β.hom.naturality (f.2 ×ₘ f.1)
  naturality_naturality {p q f g} η :=
    β.hom.naturality_naturality (show (f.2 ×ₘ f.1) ⟶ (g.2 ×ₘ g.1) from η.2 ×ₘ η.1)
  naturality_id p := by
    have h := β.hom.naturality_id (p.2, p.1)
    have e : ∀ q : M × M, (((Bicategory.Prod.swap M M).toPseudofunctor.comp S.tensor).mapId q).hom =
        (S.tensor.mapId (q.2, q.1)).hom := fun q => by
      show S.tensor.map₂ (𝟙 _) ≫ _ = _
      rw [S.tensor.map₂_id]
      exact Category.id_comp _
    rw [e] at h ⊢
    exact h
  naturality_comp {p q r} f g := by
    have h := β.hom.naturality_comp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1)
    have e : ∀ {p q r : M × M} (f : p ⟶ q) (g : q ⟶ r),
        (((Bicategory.Prod.swap M M).toPseudofunctor.comp S.tensor).mapComp f g).hom =
          (S.tensor.mapComp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1)).hom := fun f g => by
      show S.tensor.map₂ (𝟙 _) ≫ _ = _
      rw [S.tensor.map₂_id]
      exact Category.id_comp _
    rw [e] at h ⊢
    exact h

/-- The double braiding `β_{x,y} ≫ β_{y,x}`, as a strong transformation from the tensor product to
itself: the braiding followed by the braiding of the swapped pair. -/
def doubleBraiding (β : Braiding S) : S.tensor ⟶ S.tensor :=
  β.hom ≫ braidingSwap β

variable {φ : S.tensor ⟶ S.tensor}

/-- Isomorphisms `η`, `η'` of a transformation with the identity at the source and at the target
of a 1-morphism `q` commute with the square of the transformation at `q`. -/
def CommutesWith (φ : S.tensor ⟶ S.tensor) {p p' : M × M} (η : φ.app p ≅ 𝟙 _)
    (η' : φ.app p' ≅ 𝟙 _) (q : p ⟶ p') : Prop :=
  (φ.naturality q).hom ≫ η.hom ▷ S.tensor.map q ≫ (λ_ _).hom =
    S.tensor.map q ◁ η'.hom ≫ (ρ_ _).hom

/-- Commutation at a 1-morphism passes to every isomorphic one. -/
theorem CommutesWith.of_iso {p p' : M × M} {η : φ.app p ≅ 𝟙 _} {η' : φ.app p' ≅ 𝟙 _}
    {q q' : p ⟶ p'} (e : q ≅ q') (h : CommutesWith φ η η' q) : CommutesWith φ η η' q' := by
  unfold CommutesWith at h ⊢
  rw [← cancel_epi (S.tensor.map₂ e.hom ▷ φ.app p'),
    ← Category.assoc (S.tensor.map₂ e.hom ▷ φ.app p'), φ.naturality_naturality e.hom,
    Category.assoc, ← Category.assoc (φ.app p ◁ S.tensor.map₂ e.hom), whisker_exchange,
    Category.assoc, leftUnitor_naturality, reassoc_of% h, ← whisker_exchange_assoc,
    rightUnitor_naturality]

/-- Commutation holds at identities. -/
theorem commutesWith_id {p : M × M} (η : φ.app p ≅ 𝟙 _) : CommutesWith φ η η (𝟙 p) := by
  unfold CommutesWith
  have e : (φ.naturality (𝟙 p)).hom = (S.tensor.mapId p).hom ▷ φ.app p ≫ (λ_ _).hom ≫
      (ρ_ _).inv ≫ φ.app p ◁ (S.tensor.mapId p).inv := by
    rw [← cancel_mono (φ.app p ◁ (S.tensor.mapId p).hom), φ.naturality_id]
    simp
  rw [e]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← cancel_epi ((S.tensor.mapId p).inv ▷ φ.app p)]
  simp only [inv_hom_whiskerRight_assoc, id_whiskerLeft, Category.assoc, whiskerRight_id]
  rw [← whisker_exchange_assoc]
  simp

/-- Commutation passes to composites. -/
theorem CommutesWith.comp {p p' p'' : M × M} {η : φ.app p ≅ 𝟙 _} {η' : φ.app p' ≅ 𝟙 _}
    {η'' : φ.app p'' ≅ 𝟙 _} {q : p ⟶ p'} {q' : p' ⟶ p''} (h : CommutesWith φ η η' q)
    (h' : CommutesWith φ η' η'' q') : CommutesWith φ η η'' (q ≫ q') := by
  unfold CommutesWith at h h' ⊢
  have e : (φ.naturality (q ≫ q')).hom = (S.tensor.mapComp q q').hom ▷ φ.app p'' ≫
      (α_ _ _ _).hom ≫ S.tensor.map q ◁ (φ.naturality q').hom ≫ (α_ _ _ _).inv ≫
      (φ.naturality q).hom ▷ S.tensor.map q' ≫ (α_ _ _ _).hom ≫
      φ.app p ◁ (S.tensor.mapComp q q').inv := by
    rw [← cancel_mono (φ.app p ◁ (S.tensor.mapComp q q').hom), φ.naturality_comp]
    simp
  rw [e]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  rw [← cancel_epi ((S.tensor.mapComp q q').inv ▷ φ.app p''),
    ← cancel_mono (S.tensor.mapComp q q').hom]
  calc
    _ = (α_ _ _ _).hom ≫ S.tensor.map q ◁ (φ.naturality q').hom ≫ (α_ _ _ _).inv ≫
        ((φ.naturality q).hom ≫ η.hom ▷ S.tensor.map q ≫ (λ_ _).hom) ▷ S.tensor.map q' := by
      simp
    _ = (α_ _ _ _).hom ≫ S.tensor.map q ◁ ((φ.naturality q').hom ≫
        η'.hom ▷ S.tensor.map q' ≫ (λ_ _).hom) := by
      rw [h]
      simp
    _ = _ := by
      rw [h', ← whisker_exchange_assoc]
      simp

variable {β : Braiding S}

/-- The double braiding of `x` with `y ⊗ z`, between the associators, decomposed by the two
hexagonators into the double braidings of `x` with `z` and with `y`, and trivialised by these. -/
def trivialiseFactors (H : Hexagonators β) {x : M}
    (τ : ∀ y, β.bApp x y ≫ β.bApp y x ≅ 𝟙 (S.tensorObj x y)) (y z : M) :
    S.assocApp x y z ≫ (β.bApp x (S.tensorObj y z) ≫ β.bApp (S.tensorObj y z) x) ≫
        S.assocInvApp x y z ⟶ 𝟙 (S.tensorObj (S.tensorObj x y) z) :=
  𝟙 _ ⊗≫ (S.assocApp x y z ≫ β.bApp x (S.tensorObj y z)) ◁
      ((S.assocUnitIso y z x).hom ▷ (β.bApp (S.tensorObj y z) x ≫ S.assocInvApp x y z)) ⊗≫
    (H.hexR x y z).hom ▷
      (S.assocInvApp y z x ≫ β.bApp (S.tensorObj y z) x ≫ S.assocInvApp x y z) ⊗≫
    (S.tensorHom (β.bApp x y) (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) (β.bApp x z)) ◁
      (H.hexS y z x).hom ⊗≫
    (S.tensorHom (β.bApp x y) (𝟙 z) ≫ S.assocApp y x z) ◁
      (((leftComp y (β.bApp x z) (β.bApp z x)).inv ≫ leftMap₂ y (τ z).hom ≫
          (S.tensorIdIso y (S.tensorObj x z)).hom) ▷
        (S.assocInvApp y x z ≫ S.tensorHom (β.bApp y x) (𝟙 z))) ⊗≫
    S.tensorHom (β.bApp x y) (𝟙 z) ◁
      ((S.assocUnitIso y x z).inv ▷ S.tensorHom (β.bApp y x) (𝟙 z)) ⊗≫
    ((rightComp (β.bApp x y) (β.bApp y x) z).inv ≫ rightMap₂ (τ y).hom z ≫
      (S.tensorIdIso (S.tensorObj x y) z).hom) ⊗≫ 𝟙 _

/-- The double braiding of `x` with `y ⊗ z`, between the associators, trivialised at once. -/
def trivialiseTensor {x : M} (τ : ∀ y, β.bApp x y ≫ β.bApp y x ≅ 𝟙 (S.tensorObj x y)) (y z : M) :
    S.assocApp x y z ≫ (β.bApp x (S.tensorObj y z) ≫ β.bApp (S.tensorObj y z) x) ≫
        S.assocInvApp x y z ⟶ 𝟙 (S.tensorObj (S.tensorObj x y) z) :=
  𝟙 _ ⊗≫ S.assocApp x y z ◁ ((τ (S.tensorObj y z)).hom ▷ S.assocInvApp x y z) ⊗≫
    (S.assocUnitIso x y z).inv ⊗≫ 𝟙 _

variable {MB : MonoidalBicategory M}

/-- An object of the **sylleptic centre** of a braided monoidal bicategory `B`: an object `x` of
`B` with invertible 2-morphisms `τ_y : β_{x,y} ≫ β_{y,x} ≅ 𝟙`, natural in `y`, such that `τ` at
`y ⊗ z` agrees, through the two hexagonators, with `τ` at `y` and `τ` at `z`. The unit of `B` is
its `monoidalUnit`, which satisfies all four unit equations.

See more: standard textbooks
Convention: this is the Müger (sylleptic) centre `Z₂(B)`; compatibility with the unit object is no separate field, as for the syllepses of the library, since it follows from the others. -/
@[ext]
structure SyllepticCentre (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator
    MB.associahedron (monoidalUnit MB).toTensorUnit (monoidalUnit MB).twoUnitors) :
    Type max u w where
  /-- The object of `B`. -/
  obj : M
  /-- The trivialisation of the double braiding with every object. -/
  trivialisation (y : M) :
    Br.braiding.bApp obj y ≫ Br.braiding.bApp y obj ≅ 𝟙 (MB.tensorObj obj y)
  /-- The trivialisation is natural. -/
  natural {y y' : M} (g : y ⟶ y') : CommutesWith (doubleBraiding Br.braiding)
    (trivialisation y) (trivialisation y') (𝟙 obj ×ₘ g)
  /-- The trivialisation is compatible with the tensor product. -/
  tensor (y z : M) : trivialiseTensor trivialisation y z =
    trivialiseFactors Br.hexagonators trivialisation y z

namespace SyllepticCentre

variable {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator
  MB.associahedron (monoidalUnit MB).toTensorUnit (monoidalUnit MB).twoUnitors}

/-- A 1-morphism of `B` is compatible with the trivialisations of two objects of the centre when
they commute with the square of the double braiding at `f ⊗ 1_y` for every `y`.

See more: standard textbooks -/
def IsCompatible (a b : SyllepticCentre Br) : ObjectProperty (a.obj ⟶ b.obj) := fun f =>
  ∀ y : M, CommutesWith (doubleBraiding Br.braiding) (a.trivialisation y) (b.trivialisation y)
    (f ×ₘ 𝟙 y)

/-- The identity is compatible. -/
theorem isCompatible_id (a : SyllepticCentre Br) : IsCompatible a a (𝟙 a.obj) := fun y =>
  commutesWith_id (φ := doubleBraiding Br.braiding) (p := (a.obj, y)) (a.trivialisation y)

/-- Compatible 1-morphisms are closed under composition. -/
theorem IsCompatible.comp {a b c : SyllepticCentre Br} {f : a.obj ⟶ b.obj} {g : b.obj ⟶ c.obj}
    (hf : IsCompatible a b f) (hg : IsCompatible b c g) : IsCompatible a c (f ≫ g) := fun y =>
  CommutesWith.of_iso (Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 y))) ((hf y).comp (hg y))

/-- The **sylleptic centre** `Z₂(B)` as a bicategory: a 1-morphism is a 1-morphism of `B`
compatible with the trivialisations, and a 2-morphism is any 2-morphism of `B` between two such.
The tensor product, the braiding and the syllepsis of the centre are not built here.

See more: standard textbooks
Convention: every 2-morphism of `B` between compatible 1-morphisms commutes with the trivialisations, by naturality of the double braiding, so its compatibility is no condition. -/
instance bicategory : Bicategory.{w, v} (SyllepticCentre Br) where
  Hom a b := (IsCompatible a b).FullSubcategory
  homCategory _ _ := inferInstance
  id a := ⟨𝟙 a.obj, isCompatible_id a⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  whiskerLeft f _ _ η := ObjectProperty.homMk (f.1 ◁ η.hom)
  whiskerRight η g := ObjectProperty.homMk (η.hom ▷ g.1)
  associator f g h := ObjectProperty.isoMk _ (α_ f.1 g.1 h.1)
  leftUnitor f := ObjectProperty.isoMk _ (λ_ f.1)
  rightUnitor f := ObjectProperty.isoMk _ (ρ_ f.1)
  whisker_exchange η θ := by ext; exact whisker_exchange η.hom θ.hom
  pentagon f g h i := by ext; exact pentagon f.1 g.1 h.1 i.1
  triangle f g := by ext; exact triangle f.1 g.1

variable [∀ a b : M, Preadditive (a ⟶ b)]

instance (a b : SyllepticCentre Br) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (ObjectProperty.FullSubcategory _))

variable {k : Type*} [CommRing k] [∀ a b : M, Linear k (a ⟶ b)]

instance (a b : SyllepticCentre Br) : Linear k (a ⟶ b) :=
  inferInstanceAs (Linear k (ObjectProperty.FullSubcategory _))

end SyllepticCentre

end HigherFusion

end
