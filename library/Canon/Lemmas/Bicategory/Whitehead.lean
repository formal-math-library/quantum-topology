/-
The Whitehead theorem for homomorphisms of bicategories.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bicategory.PointwiseEquivalence

/-!
# The Whitehead theorem for bicategories

A homomorphism of bicategories which is essentially surjective on objects and an equivalence on
every category of 1-cells has a quasi-inverse: a homomorphism in the other direction whose two
composites are equivalent to the identities.

The quasi-inverse sends a 1-cell `f` to a chosen 1-cell `x` with `F x ≫ h ≅ h ≫ f`, where the `h`
are chosen equivalences onto the objects, and a 2-cell to the unique one that lies over it.

* `CategoryTheory.Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor`: the theorem.
* `CategoryTheory.Pseudofunctor.IsBiequivalence.isEquivalence`: the same from `IsBiequivalence`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  (F : A ⥤ᵖ B) [∀ a a', (F.mapFunctor a a').IsEquivalence]
  (g : B → A) (e : ∀ b, F.obj (g b) ≌ b)

namespace Whitehead

/-- Sending `x` to `F x` followed by an equivalence is fully faithful and essentially surjective. -/
def toBase (a : A) (b : B) : (a ⟶ g b) ⥤ (F.obj a ⟶ b) :=
  F.mapFunctor a (g b) ⋙ postcomp (F.obj a) (e b).hom

instance (a : A) (b : B) : (toBase F g e a b).IsEquivalence :=
  haveI : (postcomp (F.obj a) (e b).hom).IsEquivalence :=
    ((e b).postcompEquivalence (F.obj a)).isEquivalence_functor
  inferInstanceAs (F.mapFunctor a (g b) ⋙ postcomp (F.obj a) (e b).hom).IsEquivalence

/-- The chosen 1-cell over a 1-cell. -/
def over {b b' : B} (f : b ⟶ b') : g b ⟶ g b' :=
  (toBase F g e (g b) b').objPreimage ((e b).hom ≫ f)

/-- The chosen square over a 1-cell. -/
def square {b b' : B} (f : b ⟶ b') :
    F.map (over F g e f) ≫ (e b').hom ≅ (e b).hom ≫ f :=
  (toBase F g e (g b) b').objObjPreimageIso ((e b).hom ≫ f)

/-- The isomorphism of 1-cells over an isomorphism of their images. -/
def liftIso {a : A} {b : B} {x y : a ⟶ g b} (i : F.map x ≫ (e b).hom ≅ F.map y ≫ (e b).hom) :
    x ≅ y :=
  (Functor.FullyFaithful.ofFullyFaithful (toBase F g e a b)).preimageIso i

/-- The 2-cell over a map of images. -/
def lift {a : A} {b : B} {x y : a ⟶ g b} (w : F.map x ≫ (e b).hom ⟶ F.map y ≫ (e b).hom) :
    x ⟶ y :=
  (toBase F g e a b).preimage w

/-- A lifted 2-cell lies over the given map. -/
theorem map_lift {a : A} {b : B} {x y : a ⟶ g b}
    (w : F.map x ≫ (e b).hom ⟶ F.map y ≫ (e b).hom) :
    F.map₂ (lift F g e w) ▷ (e b).hom = w :=
  (toBase F g e a b).map_preimage w

/-- A lifted isomorphism lies over the given one. -/
theorem map_liftIso_hom {a : A} {b : B} {x y : a ⟶ g b}
    (i : F.map x ≫ (e b).hom ≅ F.map y ≫ (e b).hom) :
    F.map₂ (liftIso F g e i).hom ▷ (e b).hom = i.hom :=
  (toBase F g e a b).map_preimage i.hom

/-- A lifted isomorphism lies over the given one, for the inverse. -/
theorem map_liftIso_inv {a : A} {b : B} {x y : a ⟶ g b}
    (i : F.map x ≫ (e b).hom ≅ F.map y ≫ (e b).hom) :
    F.map₂ (liftIso F g e i).inv ▷ (e b).hom = i.inv :=
  (toBase F g e a b).map_preimage i.inv

include e in
/-- Two 2-cells with the same image over the base are equal. -/
theorem over_ext {a : A} {b : B} {x y : a ⟶ g b} {η θ : x ⟶ y}
    (h : F.map₂ η ▷ (e b).hom = F.map₂ θ ▷ (e b).hom) : η = θ :=
  (toBase F g e a b).map_injective h

/-- The chosen iso over an identity. -/
def overId (b : B) : over F g e (𝟙 b) ≅ 𝟙 (g b) :=
  liftIso F g e (square F g e (𝟙 b) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
    whiskerRightIso (F.mapId (g b)).symm _)

/-- The chosen iso over a composite. -/
def overComp {b b' b'' : B} (f : b ⟶ b') (f' : b' ⟶ b'') :
    over F g e (f ≫ f') ≅ over F g e f ≫ over F g e f' :=
  liftIso F g e (square F g e (f ≫ f') ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (square F g e f).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (square F g e f').symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (F.mapComp _ _).symm _)

/-- The image of the iso over an identity. -/
theorem map_overId_hom (b : B) :
    F.map₂ (overId F g e b).hom ▷ (e b).hom =
      (square F g e (𝟙 b)).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ (F.mapId (g b)).inv ▷ (e b).hom :=
  map_liftIso_hom F g e _

/-- The image of the iso over a composite. -/
theorem map_overComp_hom {b b' b'' : B} (f : b ⟶ b') (f' : b' ⟶ b'') :
    F.map₂ (overComp F g e f f').hom ▷ (e b'').hom =
      (square F g e (f ≫ f')).hom ≫ (α_ _ _ _).inv ≫ (square F g e f).inv ▷ f' ≫ (α_ _ _ _).hom ≫
        F.map (over F g e f) ◁ (square F g e f').inv ≫ (α_ _ _ _).inv ≫
        (F.mapComp _ _).inv ▷ (e b'').hom :=
  map_liftIso_hom F g e _

/-- The image of the inverse iso over a composite. -/
theorem map_overComp_inv {b b' b'' : B} (f : b ⟶ b') (f' : b' ⟶ b'') :
    F.map₂ (overComp F g e f f').inv ▷ (e b'').hom =
      (F.mapComp _ _).hom ▷ (e b'').hom ≫ (α_ _ _ _).hom ≫
        F.map (over F g e f) ◁ (square F g e f').hom ≫ (α_ _ _ _).inv ≫
        (square F g e f).hom ▷ f' ≫ (α_ _ _ _).hom ≫ (square F g e (f ≫ f')).inv :=
  (map_liftIso_inv F g e _).trans (by simp)

/-- A 2-cell whiskered twice, moved through a square. -/
theorem slide {x y z w y' : B} {p q : x ⟶ y} (X : p ⟶ q) {r : y ⟶ z} {h : z ⟶ w} {h' : y ⟶ y'}
    {s : y' ⟶ w} (i : r ≫ h ≅ h' ≫ s) :
    X ▷ r ▷ h = (α_ p r h).hom ≫ p ◁ i.hom ≫ (α_ p h' s).inv ≫ X ▷ h' ▷ s ≫ (α_ q h' s).hom ≫
      q ◁ i.inv ≫ (α_ q r h).inv := by
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc]
  simp

/-- A whiskered 2-cell, moved through an isomorphism. -/
theorem slide₁ {x y z : B} {p q : x ⟶ y} (X : p ⟶ q) {r r' : y ⟶ z} (i : r ≅ r') :
    X ▷ r = p ◁ i.hom ≫ X ▷ r' ≫ q ◁ i.inv := by
  rw [whisker_exchange_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

omit [∀ a a', (F.mapFunctor a a').IsEquivalence] in
/-- The image of an inverse associator. -/
theorem map₂_associator_inv' {w x y z : A} (f : w ⟶ x) (f' : x ⟶ y) (f'' : y ⟶ z) :
    F.map₂ (α_ f f' f'').inv = (F.mapComp f (f' ≫ f'')).hom ≫
      F.map f ◁ (F.mapComp f' f'').hom ≫ (α_ _ _ _).inv ≫
      (F.mapComp f f').inv ▷ F.map f'' ≫ (F.mapComp (f ≫ f') f'').inv := by
  rw [← cancel_epi (F.map₂ (α_ f f' f'').hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id]
  simp

omit [∀ a a', (F.mapFunctor a a').IsEquivalence] in
/-- The image of an inverse right unitor. -/
theorem map₂_rightUnitor_inv' {x y : A} (f : x ⟶ y) :
    F.map₂ (ρ_ f).inv = (ρ_ _).inv ≫ F.map f ◁ (F.mapId y).inv ≫ (F.mapComp f (𝟙 y)).inv := by
  rw [← cancel_epi (F.map₂ (ρ_ f).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id]
  simp

/-- The quasi-inverse homomorphism. -/
def inverse : B ⥤ᵖ A where
  obj := g
  map := over F g e
  map₂ {b b'} f f' η := lift F g e
    ((square F g e f).hom ≫ (e b).hom ◁ η ≫ (square F g e f').inv)
  map₂_id f := over_ext F g e (by rw [map_lift]; simp)
  map₂_comp η θ := over_ext F g e (by simp [map_lift])
  mapId := overId F g e
  mapComp := overComp F g e
  map₂_whisker_left {a b c} f {f₁ f₂} η := over_ext F g e <| by
    simp only [map_lift, PrelaxFunctor.map₂_comp, comp_whiskerRight, map₂_whisker_left,
      map_overComp_hom, map_overComp_inv, Category.assoc]
    simp [whisker_assoc, map_lift]
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    simp
  map₂_whisker_right {a b c f₁ f₂} η h := over_ext F g e <| by
    simp only [map_lift, PrelaxFunctor.map₂_comp, comp_whiskerRight, map₂_whisker_right,
      map_overComp_hom, map_overComp_inv, Category.assoc]
    rw [slide (F.map₂ (lift F g e _)) (square F g e h), map_lift]
    simp
  map₂_associator {a b c d} f f' f'' := over_ext F g e <| by
    simp only [map_lift, PrelaxFunctor.map₂_comp, comp_whiskerRight, map₂_whisker_right,
      map₂_whisker_left, map₂_associator, map_overComp_hom, map_overComp_inv, Category.assoc]
    rw [slide (F.map₂ (overComp F g e f f').hom) (square F g e f''), map_overComp_hom]
    simp [whisker_assoc, map_overComp_inv]
    rw [slide (F.mapComp (over F g e f) (over F g e f')).hom (square F g e f'')]
    simp
  map₂_left_unitor {a b} f := over_ext F g e <| by
    simp only [map_lift, PrelaxFunctor.map₂_comp, comp_whiskerRight, map₂_whisker_right,
      map₂_left_unitor, map_overComp_hom, Category.assoc]
    rw [slide (F.map₂ (overId F g e a).hom) (square F g e f), map_overId_hom]
    simp
    rw [slide (F.mapId (g a)).hom (square F g e f)]
    simp
  map₂_right_unitor {a b} f := over_ext F g e <| by
    simp only [map_lift, PrelaxFunctor.map₂_comp, comp_whiskerRight, map₂_whisker_left,
      map₂_right_unitor, map_overComp_hom, Category.assoc]
    simp [whisker_assoc, map_overId_hom]

/-- The squares form a transformation from the composite with the inverse to the identity. -/
def counitTrans : (inverse F g e).comp F ⟶ Pseudofunctor.id B where
  app b := (e b).hom
  naturality f := square F g e f
  naturality_naturality {a b f f'} η := by
    change F.map₂ (lift F g e _) ▷ (e b).hom ≫ (square F g e f').hom =
      (square F g e f).hom ≫ (e a).hom ◁ η
    simp [map_lift]
  naturality_id b := by
    have key : (square F g e (𝟙 b)).hom ≫ (e b).hom ◁ 𝟙 (𝟙 b) =
        (F.map₂ (overId F g e b).hom ≫ (F.mapId _).hom) ▷ (e b).hom ≫
          (λ_ (e b).hom).hom ≫ (ρ_ (e b).hom).inv := by
      simp only [comp_whiskerRight, map_overId_hom, Category.assoc]
      simp
    exact key
  naturality_comp {a b c} f f' := by
    change (square F g e (f ≫ f')).hom ≫ (e a).hom ◁ 𝟙 (f ≫ f') =
      (F.map₂ (overComp F g e f f').hom ≫ (F.mapComp _ _).hom) ▷ (e c).hom ≫
        (α_ (F.map (over F g e f)) (F.map (over F g e f')) (e c).hom).hom ≫
        F.map (over F g e f) ◁ (square F g e f').hom ≫
        (α_ (F.map (over F g e f)) (e b).hom f').inv ≫ (square F g e f).hom ▷ f' ≫
        (α_ (e a).hom f f').hom
    simp only [comp_whiskerRight, map_overComp_hom, Category.assoc]
    simp

variable (a : A)

/-- The chosen 1-cell over the equivalence at an image. -/
def unitApp : g (F.obj a) ⟶ a :=
  (F.mapFunctor (g (F.obj a)) a).objPreimage (e (F.obj a)).hom

/-- The image of the chosen 1-cell is the equivalence. -/
def unitAppIso : F.map (unitApp F g e a) ≅ (e (F.obj a)).hom :=
  (F.mapFunctor (g (F.obj a)) a).objObjPreimageIso _

/-- The naturality cell of the other transformation. -/
def unitNat {a a' : A} (u : a ⟶ a') :
    over F g e (F.map u) ≫ unitApp F g e a' ≅ unitApp F g e a ≫ u :=
  (Functor.FullyFaithful.ofFullyFaithful (F.mapFunctor (g (F.obj a)) a')).preimageIso
    (F.mapComp _ _ ≪≫ whiskerLeftIso _ (unitAppIso F g e a') ≪≫ square F g e (F.map u) ≪≫
      whiskerRightIso (unitAppIso F g e a).symm _ ≪≫ (F.mapComp _ _).symm)

/-- The image of the naturality cell. -/
theorem map_unitNat_hom {a a' : A} (u : a ⟶ a') :
    F.map₂ (unitNat F g e u).hom = (F.mapComp _ _).hom ≫
      F.map (over F g e (F.map u)) ◁ (unitAppIso F g e a').hom ≫ (square F g e (F.map u)).hom ≫
      (unitAppIso F g e a).inv ▷ F.map u ≫ (F.mapComp _ _).inv :=
  (F.mapFunctor (g (F.obj a)) a').map_preimage _

/-- Homomorphisms that are equivalences on 1-cells are injective on 2-cells. -/
theorem map₂_ext {x y : A} {p q : x ⟶ y} {η θ : p ⟶ q} (h : F.map₂ η = F.map₂ θ) : η = θ :=
  (F.mapFunctor x y).map_injective h

/-- The transformation from the other composite to the identity. -/
def unitTrans : F.comp (inverse F g e) ⟶ Pseudofunctor.id A where
  app := unitApp F g e
  naturality u := unitNat F g e u
  naturality_naturality {a a' u v} η := map₂_ext F <| by
    have h := map_lift F g e ((square F g e (F.map u)).hom ≫
      (e (F.obj a)).hom ◁ F.map₂ η ≫ (square F g e (F.map v)).inv)
    change F.map₂ (lift F g e _ ▷ unitApp F g e a' ≫ (unitNat F g e v).hom) =
      F.map₂ ((unitNat F g e u).hom ≫ unitApp F g e a ◁ η)
    simp only [PrelaxFunctor.map₂_comp, map₂_whisker_right, map₂_whisker_left,
      map_unitNat_hom, Category.assoc]
    rw [slide₁ (F.map₂ (lift F g e _)) (unitAppIso F g e a'), map_lift]
    simp
    rw [whisker_exchange_assoc]
  naturality_id a := map₂_ext F <| by
    change F.map₂ ((unitNat F g e (𝟙 a)).hom ≫ unitApp F g e a ◁ 𝟙 (𝟙 a)) =
      F.map₂ ((lift F g e ((square F g e (F.map (𝟙 a))).hom ≫
          (e (F.obj a)).hom ◁ (F.mapId a).hom ≫ (square F g e (𝟙 (F.obj a))).inv) ≫
        (overId F g e (F.obj a)).hom) ▷ unitApp F g e a ≫
        (λ_ (unitApp F g e a)).hom ≫ (ρ_ (unitApp F g e a)).inv)
    simp only [PrelaxFunctor.map₂_comp, map₂_whisker_right, map₂_whisker_left, map_unitNat_hom,
      map₂_left_unitor, Category.assoc]
    rw [slide₁ (_ ≫ F.map₂ (overId F g e (F.obj a)).hom) (unitAppIso F g e a), comp_whiskerRight,
      map_lift, map_overId_hom]
    simp
    rw [slide₁ (F.mapId (g (F.obj a))).hom (unitAppIso F g e a)]
    simp [map₂_rightUnitor_inv']
    rw [← whiskerRight_id_assoc, whisker_exchange_assoc]
    simp
  naturality_comp {a b c} u v := map₂_ext F <| by
    change F.map₂ ((unitNat F g e (u ≫ v)).hom ≫ unitApp F g e a ◁ 𝟙 (u ≫ v)) =
      F.map₂ ((lift F g e ((square F g e (F.map (u ≫ v))).hom ≫
          (e (F.obj a)).hom ◁ (F.mapComp u v).hom ≫
          (square F g e (F.map u ≫ F.map v)).inv) ≫
        (overComp F g e (F.map u) (F.map v)).hom) ▷ unitApp F g e c ≫
        (α_ (over F g e (F.map u)) (over F g e (F.map v)) (unitApp F g e c)).hom ≫
        over F g e (F.map u) ◁ (unitNat F g e v).hom ≫
        (α_ (over F g e (F.map u)) (unitApp F g e b) v).inv ≫ (unitNat F g e u).hom ▷ v ≫
        (α_ (unitApp F g e a) u v).hom)
    simp only [PrelaxFunctor.map₂_comp, map₂_whisker_right, map₂_whisker_left, map₂_associator,
      map_unitNat_hom, Category.assoc]
    rw [slide₁ (_ ≫ F.map₂ (overComp F g e (F.map u) (F.map v)).hom) (unitAppIso F g e c),
      comp_whiskerRight, map_lift, map_overComp_hom]
    simp
    rw [slide₁ (F.mapComp (over F g e (F.map u)) (over F g e (F.map v))).hom
      (unitAppIso F g e c)]
    simp [map₂_associator_inv']
    rw [← whiskerRight_comp_assoc, whisker_exchange_assoc]
    simp

/-- The components of the other transformation are equivalences. -/
theorem isEquivalence_unitApp (a : A) : Bicategory.IsEquivalence (unitApp F g e a) := by
  let q := (F.mapFunctor a (g (F.obj a))).objPreimage (e (F.obj a)).inv
  let qi : F.map q ≅ (e (F.obj a)).inv := (F.mapFunctor a (g (F.obj a))).objObjPreimageIso _
  exact ⟨q,
    ⟨(Functor.FullyFaithful.ofFullyFaithful (F.mapFunctor _ _)).preimageIso
      (F.mapId _ ≪≫ (e (F.obj a)).unit ≪≫ whiskerRightIso (unitAppIso F g e a).symm _ ≪≫
        whiskerLeftIso _ qi.symm ≪≫ (F.mapComp _ _).symm)⟩,
    ⟨(Functor.FullyFaithful.ofFullyFaithful (F.mapFunctor _ _)).preimageIso
      (F.mapComp _ _ ≪≫ whiskerRightIso qi _ ≪≫ whiskerLeftIso _ (unitAppIso F g e a) ≪≫
        (e (F.obj a)).counit ≪≫ (F.mapId _).symm)⟩⟩

end Whitehead

/-- Equivalence of objects can be read in the other direction. -/
theorem equivalent_symm' {C : Type u₃} [Bicategory.{w₃, v₃} C] {x y : C}
    (h : Bicategory.Equivalent C x y) : Bicategory.Equivalent C y x :=
  let ⟨f, f', ⟨u⟩, ⟨c⟩⟩ := h
  ⟨f', f, ⟨c.symm⟩, ⟨u.symm⟩⟩

omit [∀ a a', (F.mapFunctor a a').IsEquivalence] in
/-- A homomorphism that is essentially surjective on objects and an equivalence on categories of
1-cells is an equivalence of bicategories. -/
theorem isEquivalence_of_essSurj_of_mapFunctor
    (hs : ∀ b : B, ∃ a : A, Bicategory.Equivalent B (F.obj a) b)
    (he : ∀ a a', (F.mapFunctor a a').IsEquivalence) : F.IsEquivalence := by
  choose g f hf using hs
  choose k hu hc using hf
  let e : ∀ b, F.obj (g b) ≌ b := fun b =>
    Bicategory.Equivalence.mkOfAdjointifyCounit (hu b).some (hc b).some
  exact ⟨Whitehead.inverse F g e,
    equivalent_symm' (StrongTrans.equivalent_of_app (Whitehead.counitTrans F g e) fun b =>
      ⟨k b, hu b, ⟨(e b).counit⟩⟩),
    equivalent_symm' (StrongTrans.equivalent_of_app (Whitehead.unitTrans F g e)
      (Whitehead.isEquivalence_unitApp F g e))⟩

omit [∀ a a', (F.mapFunctor a a').IsEquivalence] in
/-- A biequivalence is an equivalence of bicategories. -/
theorem IsBiequivalence.isEquivalence (h : F.IsBiequivalence) : F.IsEquivalence :=
  isEquivalence_of_essSurj_of_mapFunctor F (fun b =>
    let ⟨a, ⟨e⟩⟩ := h.1 b
    ⟨a, e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩) h.2

end CategoryTheory.Pseudofunctor
