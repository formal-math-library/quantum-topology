/-
Lifting a pseudofunctor to induced bicategories.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Canon.CategoryTheory.Bicategory.Biequivalence

/-!
# Lifts to induced bicategories

A pseudofunctor that sends a family of objects into another family restricts to the induced
bicategories.

* `DefectTQFT.Walls.reindex`: induced bicategories along a map of index types.
* `DefectTQFT.Walls.liftInduced F f`: the restriction.
* `DefectTQFT.Walls.nonempty_equivalence_map_iff`: a pseudofunctor that is an equivalence on the
  categories of 1-morphisms reflects equivalences.
* `DefectTQFT.Walls.liftInduced_mapFunctor_isEquivalence`,
  `DefectTQFT.Walls.reindex_mapFunctor_isEquivalence`,
  `DefectTQFT.Walls.comp_mapFunctor_isEquivalence`: equivalences on 1-morphisms.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Bicategory

namespace DefectTQFT.Walls

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

section

variable {B' : Type u₃} {C' : Type u₄} {g : C' → C}

/-- The inclusion of the objects indexed through `h` among all those indexed by `g`. -/
def reindex (h : B' → C') :
    StrictPseudofunctor (InducedBicategory C (fun x => g (h x))) (InducedBicategory C g) :=
  StrictPseudofunctor.mk'
    { obj := fun x => h x
      map := fun p => InducedBicategory.mkHom p.hom
      map₂ := fun η => InducedBicategory.mkHom₂ η.hom }

end

/-- Pseudofunctors with the same prelax functor and the same constraints are equal. -/
theorem pseudofunctor_mk_eq {A : Type u₄} [Bicategory.{w₁, v₁} A] (P : PrelaxFunctor A C)
    (i i' : ∀ x, P.map (𝟙 x) ≅ 𝟙 (P.obj x))
    (j j' : ∀ {x y z : A} (p : x ⟶ y) (q : y ⟶ z), P.map (p ≫ q) ≅ P.map p ≫ P.map q)
    (hi : ∀ x, (i x).hom = (i' x).hom)
    (hj : ∀ {x y z : A} (p : x ⟶ y) (q : y ⟶ z), (j p q).hom = (j' p q).hom)
    (h₁ h₂ h₃ h₄ h₅ h₁' h₂' h₃' h₄' h₅') :
    (Pseudofunctor.mk P i j h₁ h₂ h₃ h₄ h₅ : A ⥤ᵖ C) =
      Pseudofunctor.mk P i' j' h₁' h₂' h₃' h₄' h₅' := by
  obtain rfl : i = i' := funext fun x => Iso.ext (hi x)
  obtain rfl : @j = @j' := by
    funext x y z p q
    exact Iso.ext (hj p q)
  rfl

variable (F : B ⥤ᵖ C) {B' : Type u₃} (f : B' → B)

/-- The restriction of a pseudofunctor to a family of objects and the family of their values. -/
def liftInduced :
    InducedBicategory B f ⥤ᵖ InducedBicategory C (fun x => F.obj (f x)) where
  obj x := x
  map p := InducedBicategory.mkHom (F.map p.hom)
  map₂ η := InducedBicategory.mkHom₂ (F.map₂ η.hom)
  map₂_id _ := InducedBicategory.hom₂_ext (F.map₂_id _)
  map₂_comp _ _ := InducedBicategory.hom₂_ext (F.map₂_comp _ _)
  mapId x := InducedBicategory.isoMk (F.mapId (f x))
  mapComp p q := InducedBicategory.isoMk (F.mapComp p.hom q.hom)
  map₂_whisker_left p _ _ η := InducedBicategory.hom₂_ext (F.map₂_whisker_left p.hom η.hom)
  map₂_whisker_right η p := InducedBicategory.hom₂_ext (F.map₂_whisker_right η.hom p.hom)
  map₂_associator p q r := InducedBicategory.hom₂_ext (F.map₂_associator p.hom q.hom r.hom)
  map₂_left_unitor p := InducedBicategory.hom₂_ext (F.map₂_left_unitor p.hom)
  map₂_right_unitor p := InducedBicategory.hom₂_ext (F.map₂_right_unitor p.hom)

/-- The restriction lies over the pseudofunctor. -/
theorem liftInduced_comp_forget :
    (liftInduced F f).comp InducedBicategory.forget.toPseudofunctor =
      InducedBicategory.forget.toPseudofunctor.comp F := by
  refine pseudofunctor_mk_eq _ _ _ _ _ (fun x => ?_) (fun p q => ?_) _ _ _ _ _ _ _ _ _ _
  · change (F.mapId (f x)).hom ≫ 𝟙 _ = F.map₂ (𝟙 _) ≫ (F.mapId (f x)).hom
    rw [F.map₂_id, Category.comp_id]
    exact (Category.id_comp _).symm
  · change (F.mapComp p.hom q.hom).hom ≫ 𝟙 _ = F.map₂ (𝟙 _) ≫ (F.mapComp p.hom q.hom).hom
    rw [F.map₂_id, Category.comp_id]
    exact (Category.id_comp _).symm

omit [Bicategory.{w₁, v₁} B] in
/-- Including along a map of index types does not change what lies underneath. -/
theorem comp_reindex_forget {A : Type u₄} [Bicategory.{w₁, v₁} A] {C' : Type*} {B'' : Type*}
    {g : C' → C} {h : B'' → C'} (L : A ⥤ᵖ InducedBicategory C (fun x => g (h x))) :
    (L.comp (reindex (g := g) h).toPseudofunctor).comp InducedBicategory.forget.toPseudofunctor =
      L.comp InducedBicategory.forget.toPseudofunctor := by
  refine pseudofunctor_mk_eq _ _ _ _ _ (fun x => ?_) (fun p q => ?_) _ _ _ _ _ _ _ _ _ _
  · change ((L.mapId x).hom.hom ≫ 𝟙 _) ≫ 𝟙 _ = (L.mapId x).hom.hom ≫ 𝟙 _
    simp
  · change ((L.mapComp p q).hom.hom ≫ 𝟙 _) ≫ 𝟙 _ = (L.mapComp p q).hom.hom ≫ 𝟙 _
    simp

omit [Bicategory.{w₁, v₁} B] in
/-- Equivalences of an induced bicategory are those of the underlying objects. -/
theorem nonempty_equivalence_induced_iff {g : B' → C} {x y : InducedBicategory C g} :
    Nonempty (Bicategory.Equivalence x y) ↔ Nonempty (Bicategory.Equivalence (g x) (g y)) :=
  ⟨fun ⟨e⟩ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := e.hom.hom) (g := e.inv.hom)
      { hom := e.unit.hom.hom
        inv := e.unit.inv.hom
        hom_inv_id := congrArg InducedBicategory.Hom₂.hom e.unit.hom_inv_id
        inv_hom_id := congrArg InducedBicategory.Hom₂.hom e.unit.inv_hom_id }
      { hom := e.counit.hom.hom
        inv := e.counit.inv.hom
        hom_inv_id := congrArg InducedBicategory.Hom₂.hom e.counit.hom_inv_id
        inv_hom_id := congrArg InducedBicategory.Hom₂.hom e.counit.inv_hom_id }⟩,
    fun ⟨e⟩ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := (InducedBicategory.mkHom e.hom : x ⟶ y)) (g := InducedBicategory.mkHom e.inv)
      (InducedBicategory.isoMk e.unit) (InducedBicategory.isoMk e.counit)⟩⟩

/-- A pseudofunctor preserves equivalences, and reflects those between objects on whose
categories of 1-morphisms it is an equivalence. -/
theorem nonempty_equivalence_map_iff {a b : B} (haa : (F.mapFunctor a a).IsEquivalence)
    (hab : (F.mapFunctor a b).IsEquivalence) (hba : (F.mapFunctor b a).IsEquivalence)
    (hbb : (F.mapFunctor b b).IsEquivalence) :
    Nonempty (Bicategory.Equivalence (F.obj a) (F.obj b)) ↔
      Nonempty (Bicategory.Equivalence a b) := by
  constructor
  · rintro ⟨e⟩
    let p := (F.mapFunctor a b).objPreimage e.hom
    let q := (F.mapFunctor b a).objPreimage e.inv
    let i : F.map p ≅ e.hom := (F.mapFunctor a b).objObjPreimageIso e.hom
    let j : F.map q ≅ e.inv := (F.mapFunctor b a).objObjPreimageIso e.inv
    let u : F.map (𝟙 a) ≅ F.map (p ≫ q) :=
      F.mapId a ≪≫ e.unit ≪≫ whiskerRightIso i.symm _ ≪≫ whiskerLeftIso _ j.symm ≪≫
        (F.mapComp p q).symm
    let v : F.map (q ≫ p) ≅ F.map (𝟙 b) :=
      F.mapComp q p ≪≫ whiskerRightIso j _ ≪≫ whiskerLeftIso _ i ≪≫ e.counit ≪≫ (F.mapId b).symm
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ((F.mapFunctor a a).preimageIso u) ((F.mapFunctor b b).preimageIso v)⟩
  · rintro ⟨e⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ((F.mapId a).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv)
      ((F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId b)⟩

/-- The restriction is an equivalence on 1-morphisms where the pseudofunctor is one. -/
theorem liftInduced_mapFunctor_isEquivalence {x y : InducedBicategory B f}
    (h : (F.mapFunctor (f x) (f y)).IsEquivalence) :
    ((liftInduced F f).mapFunctor x y).IsEquivalence where
  faithful := ⟨fun e => InducedBicategory.hom₂_ext
    ((F.mapFunctor (f x) (f y)).map_injective
      (congrArg (fun t => InducedBicategory.Hom₂.hom t) e :))⟩
  full := ⟨fun e => ⟨InducedBicategory.mkHom₂ ((F.mapFunctor (f x) (f y)).preimage e.hom),
    InducedBicategory.hom₂_ext ((F.mapFunctor (f x) (f y)).map_preimage e.hom)⟩⟩
  essSurj := ⟨fun p => ⟨InducedBicategory.mkHom ((F.mapFunctor (f x) (f y)).objPreimage p.hom),
    ⟨InducedBicategory.isoMk ((F.mapFunctor (f x) (f y)).objObjPreimageIso p.hom)⟩⟩⟩

/-- The inclusion along a map of index types is an equivalence on 1-morphisms. -/
theorem reindex_mapFunctor_isEquivalence {C' : Type u₄} {g : C' → C} (h : B' → C')
    (x y : InducedBicategory C (fun x => g (h x))) :
    ((reindex (g := g) h).toPseudofunctor.mapFunctor x y).IsEquivalence where
  faithful := ⟨fun e => InducedBicategory.hom₂_ext
    (congrArg (fun t => InducedBicategory.Hom₂.hom t) e :)⟩
  full := ⟨fun e => ⟨InducedBicategory.mkHom₂ e.hom, rfl⟩⟩
  essSurj := ⟨fun p => ⟨InducedBicategory.mkHom p.hom, ⟨Iso.refl _⟩⟩⟩

/-- A composite of pseudofunctors is an equivalence on 1-morphisms where both factors are. -/
theorem comp_mapFunctor_isEquivalence {D : Type u₄} [Bicategory.{w₂, v₂} D] (G : C ⥤ᵖ D) {a b : B}
    (hF : (F.mapFunctor a b).IsEquivalence)
    (hG : (G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence) :
    ((F.comp G).mapFunctor a b).IsEquivalence :=
  inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence

end DefectTQFT.Walls
