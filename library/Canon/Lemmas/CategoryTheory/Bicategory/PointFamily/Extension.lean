/-
A multiplicative functor on the endomorphisms of a generator extends to a pseudofunctor.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Realisation

/-!
# Extension of pseudofunctors from a generator

Let every object of `M` be a retract of `R`, and let `ψ` be a multiplicative functor from the
endomorphisms of `R` to those of `I` along which every retract has a realisation. Then the
realisations are the objects of a pseudofunctor, whose value at `f : X ⟶ Y` sends the point `x`
to the point `x ≫ f`.

## Main definitions and results

* `CategoryTheory.Bicategory.Realisation.pseudofunctor`: the pseudofunctor.
* `CategoryTheory.Bicategory.Realisation.mapPoint`: its values at the points, with
  `CategoryTheory.Bicategory.Realisation.whiskerLeft_map₂`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {R : M} {I : D} {ψ : EndoMap R I}

namespace Realisation

variable {r : ∀ X, PointRetraction R X} (P : ∀ X, Realisation ψ (r X))
  (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) {X Y Z : M}

include hD in
theorem exists_map (f : X ⟶ Y) : ∃ g : (P X).obj ⟶ (P Y).obj,
    Nonempty ((P X).points.postcomp g ≅ (P Y).points.precomp f) :=
  ((P X).restrict_essSurj (hD _ _)).mem_essImage ((P Y).points.precomp f)

/-- The value of the extension at a 1-morphism. -/
def map (f : X ⟶ Y) : (P X).obj ⟶ (P Y).obj :=
  (exists_map P hD f).choose

/-- The value of the extension, read at the points. -/
def mapFamilyIso (f : X ⟶ Y) :
    (P X).points.postcomp (map P hD f) ≅ (P Y).points.precomp f :=
  (exists_map P hD f).choose_spec.some

/-- The value of the extension sends the point `x` to the point `x ≫ f`. -/
def mapPoint (x : R ⟶ X) (f : X ⟶ Y) :
    (P X).points.functor.obj x ≫ map P hD f ≅ (P Y).points.functor.obj (x ≫ f) :=
  PointFamily.appIso (mapFamilyIso P hD f) x

@[reassoc]
theorem mapPoint_naturality {x y : R ⟶ X} (η : x ⟶ y) (f : X ⟶ Y) :
    (P X).points.functor.map η ▷ map P hD f ≫ (mapPoint P hD y f).hom =
      (mapPoint P hD x f).hom ≫ (P Y).points.functor.map (η ▷ f) :=
  (mapFamilyIso P hD f).hom.nat.naturality η

@[reassoc]
theorem mapPoint_inv_naturality {x y : R ⟶ X} (η : x ⟶ y) (f : X ⟶ Y) :
    (P Y).points.functor.map (η ▷ f) ≫ (mapPoint P hD y f).inv =
      (mapPoint P hD x f).inv ≫ (P X).points.functor.map η ▷ map P hD f := by
  rw [Iso.comp_inv_eq, Category.assoc, mapPoint_naturality, Iso.inv_hom_id_assoc]

/-- A 2-morphism after a value of the extension, read at a point. -/
theorem whiskerLeft_map_whiskerLeft (x : R ⟶ X) (f : X ⟶ Y) {T : D} {g h : (P Y).obj ⟶ T}
    (η : g ⟶ h) :
    (P X).points.functor.obj x ◁ map P hD f ◁ η =
      (α_ _ _ _).inv ≫ (mapPoint P hD x f).hom ▷ g ≫ (P Y).points.functor.obj (x ≫ f) ◁ η ≫
        (mapPoint P hD x f).inv ▷ h ≫ (α_ _ _ _).hom := by
  rw [whisker_exchange_assoc, hom_inv_whiskerRight_assoc]
  simp

variable {f g : X ⟶ Y}

/-- The value of the extension at a 2-morphism. -/
def map₂ (θ : f ⟶ g) : map P hD f ⟶ map P hD g :=
  haveI := (P X).restrict_full (T := (P Y).obj)
  ((P X).restrict (P Y).obj).preimage
    ((mapFamilyIso P hD f).hom ≫ (P Y).points.precompMap θ ≫ (mapFamilyIso P hD g).inv)

theorem whiskerLeft_map₂ (x : R ⟶ X) (θ : f ⟶ g) :
    (P X).points.functor.obj x ◁ map₂ P hD θ =
      (mapPoint P hD x f).hom ≫ (P Y).points.functor.map (x ◁ θ) ≫
        (mapPoint P hD x g).inv :=
  haveI := (P X).restrict_full (T := (P Y).obj)
  congrArg (fun Φ : (P X).points.postcomp (map P hD f) ⟶ (P X).points.postcomp (map P hD g) =>
    Φ.nat.app x) (((P X).restrict (P Y).obj).map_preimage _)

/-- Images of composable morphisms of points compose. -/
private theorem map_map_assoc {T : D} (W : PointFamily ψ X T) {x y z : R ⟶ X} (η : x ⟶ y)
    (θ : y ⟶ z) {g : I ⟶ T} (h : W.functor.obj z ⟶ g) :
    W.functor.map η ≫ W.functor.map θ ≫ h = W.functor.map (η ≫ θ) ≫ h := by
  rw [Functor.map_comp, Category.assoc]

variable (X) in
/-- The unit of the extension at the points. -/
def idFamilyIso : (P X).points.precomp (𝟙 X) ≅ (P X).points.postcomp (𝟙 (P X).obj) :=
  PointFamily.isoMk (NatIso.ofComponents
    (fun x => (P X).points.functor.mapIso (ρ_ x) ≪≫ (ρ_ _).symm) fun {x y} θ => by
      change (P X).points.functor.map (θ ▷ 𝟙 X) ≫ (P X).points.functor.map (ρ_ y).hom ≫
          (ρ_ _).inv = ((P X).points.functor.map (ρ_ x).hom ≫ (ρ_ _).inv) ≫
            (P X).points.functor.map θ ▷ 𝟙 _
      simp) fun c x => by
    simp
    rw [(P X).points.act_naturality_right_assoc, map_map_assoc]
    congr 2
    simp

variable (X) in
/-- The comparison of the value at an identity. -/
def mapId : map P hD (𝟙 X) ≅ 𝟙 (P X).obj :=
  haveI := (P X).restrict_full (T := (P X).obj)
  haveI := (P X).restrict_faithful (T := (P X).obj)
  ((P X).restrict (P X).obj).preimageIso (mapFamilyIso P hD (𝟙 X) ≪≫ idFamilyIso P X)

theorem whiskerLeft_mapId (x : R ⟶ X) :
    (P X).points.functor.obj x ◁ (mapId P hD X).hom =
      (mapPoint P hD x (𝟙 X)).hom ≫ (P X).points.functor.map (ρ_ x).hom ≫ (ρ_ _).inv :=
  haveI := (P X).restrict_full (T := (P X).obj)
  congrArg (fun Φ : (P X).points.postcomp (map P hD (𝟙 X)) ⟶
    (P X).points.postcomp (𝟙 (P X).obj) => Φ.nat.app x) (((P X).restrict (P X).obj).map_preimage _)

/-- The value at a composite, read at the points. -/
def compFamilyIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (P X).points.postcomp (map P hD f ≫ map P hD g) ≅ (P Z).points.precomp (f ≫ g) :=
  PointFamily.isoMk (NatIso.ofComponents (fun x => (α_ _ _ _).symm ≪≫
      whiskerRightIso (mapPoint P hD x f) _ ≪≫ mapPoint P hD (x ≫ f) g ≪≫
        (P Z).points.functor.mapIso (α_ x f g)) fun {x y} θ => by
      change (P X).points.functor.map θ ▷ (map P hD f ≫ map P hD g) ≫ (α_ _ _ _).inv ≫
          (mapPoint P hD y f).hom ▷ _ ≫ (mapPoint P hD (y ≫ f) g).hom ≫
            (P Z).points.functor.map (α_ y f g).hom =
        ((α_ _ _ _).inv ≫ (mapPoint P hD x f).hom ▷ _ ≫ (mapPoint P hD (x ≫ f) g).hom ≫
            (P Z).points.functor.map (α_ x f g).hom) ≫
          (P Z).points.functor.map (θ ▷ (f ≫ g))
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, mapPoint_naturality,
        comp_whiskerRight_assoc, mapPoint_naturality_assoc]
      simp [← Functor.map_comp]) fun c x => by
    have hf : ψ.functor.obj c ◁ (mapPoint P hD x f).hom ≫
          ((P Y).points.act c (x ≫ f)).hom ≫ (P Y).points.functor.map (α_ c x f).inv =
        ((α_ _ _ _).inv ≫ ((P X).points.act c x).hom ▷ map P hD f) ≫
          (mapPoint P hD (c ≫ x) f).hom :=
      (mapFamilyIso P hD f).hom.comm c x
    have hg : ψ.functor.obj c ◁ (mapPoint P hD (x ≫ f) g).hom ≫
          ((P Z).points.act c ((x ≫ f) ≫ g)).hom ≫
            (P Z).points.functor.map (α_ c (x ≫ f) g).inv =
        ((α_ _ _ _).inv ≫ ((P Y).points.act c (x ≫ f)).hom ▷ map P hD g) ≫
          (mapPoint P hD (c ≫ x ≫ f) g).hom :=
      (mapFamilyIso P hD g).hom.comm c (x ≫ f)
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Functor.mapIso_hom, Bicategory.whiskerLeft_comp, Category.assoc,
      (P Z).points.act_naturality_right_assoc, ← Functor.map_comp]
    have hα : c ◁ (α_ x f g).hom ≫ (α_ c x (f ≫ g)).inv =
        (α_ c (x ≫ f) g).inv ≫ (α_ c x f).inv ▷ g ≫ (α_ (c ≫ x) f g).hom := by bicategory
    rw [hα, Functor.map_comp, Functor.map_comp, reassoc_of% hg, ← mapPoint_naturality_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hf]
    simp

/-- The comparison of the value at a composite. -/
def mapComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map P hD (f ≫ g) ≅ map P hD f ≫ map P hD g :=
  haveI := (P X).restrict_full (T := (P Z).obj)
  haveI := (P X).restrict_faithful (T := (P Z).obj)
  ((P X).restrict (P Z).obj).preimageIso
    (mapFamilyIso P hD (f ≫ g) ≪≫ (compFamilyIso P hD f g).symm)

theorem whiskerLeft_mapComp_hom (x : R ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (P X).points.functor.obj x ◁ (mapComp P hD f g).hom =
      (mapPoint P hD x (f ≫ g)).hom ≫ (P Z).points.functor.map (α_ x f g).inv ≫
        (mapPoint P hD (x ≫ f) g).inv ≫ (mapPoint P hD x f).inv ▷ map P hD g ≫
          (α_ _ _ _).hom := by
  have := (P X).restrict_full (T := (P Z).obj)
  refine (congrArg (fun Φ : (P X).points.postcomp (map P hD (f ≫ g)) ⟶
    (P X).points.postcomp (map P hD f ≫ map P hD g) => Φ.nat.app x)
      (((P X).restrict (P Z).obj).map_preimage _)).trans ?_
  change (mapPoint P hD x (f ≫ g)).hom ≫ (((P Z).points.functor.map (α_ x f g).inv ≫
    (mapPoint P hD (x ≫ f) g).inv) ≫ (mapPoint P hD x f).inv ▷ map P hD g) ≫ (α_ _ _ _).hom = _
  simp

theorem whiskerLeft_mapComp_inv (x : R ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (P X).points.functor.obj x ◁ (mapComp P hD f g).inv =
      (α_ _ _ _).inv ≫ (mapPoint P hD x f).hom ▷ map P hD g ≫ (mapPoint P hD (x ≫ f) g).hom ≫
        (P Z).points.functor.map (α_ x f g).hom ≫ (mapPoint P hD x (f ≫ g)).inv := by
  rw [← cancel_epi ((P X).points.functor.obj x ◁ (mapComp P hD f g).hom), whiskerLeft_hom_inv,
    whiskerLeft_mapComp_hom]
  simp

/-- Two 2-morphisms out of a realisation agree when they agree at its point. -/
theorem hom_ext_point {T : D} {a b : (P X).obj ⟶ T} {η θ : a ⟶ b}
    (h : (P X).points.functor.obj (r X).point ◁ η = (P X).points.functor.obj (r X).point ◁ θ) :
    η = θ := by
  rw [← (P X).spread_whiskerLeft η, h, (P X).spread_whiskerLeft]

/-- **A multiplicative functor on the endomorphisms of a generator extends to a pseudofunctor.** -/
def pseudofunctor : M ⥤ᵖ D where
  obj X := (P X).obj
  map f := map P hD f
  map₂ θ := map₂ P hD θ
  map₂_id f := hom_ext_point P (by simp [whiskerLeft_map₂])
  map₂_comp η θ := hom_ext_point P (by simp [whiskerLeft_map₂])
  mapId X := mapId P hD X
  mapComp f g := mapComp P hD f g
  map₂_whisker_left f _ _ η := hom_ext_point P (by
    simp [whiskerLeft_map₂, whiskerLeft_mapComp_hom, whiskerLeft_mapComp_inv,
      whiskerLeft_map_whiskerLeft, map_map_assoc, -Functor.map_comp])
  map₂_whisker_right η h := hom_ext_point P (by
    simp only [whiskerLeft_map₂, whiskerLeft_mapComp_hom, whiskerLeft_mapComp_inv,
      Bicategory.whiskerLeft_comp, Category.assoc]
    have hη := congrArg (· ▷ map P hD h)
      (whiskerLeft_map₂ P hD (r _).point η)
    simp only [comp_whiskerRight, whisker_assoc] at hη
    simp [reassoc_of% hη]
    rw [mapPoint_naturality_assoc, Iso.inv_hom_id_assoc, map_map_assoc, map_map_assoc]
    congr 2
    simp)
  map₂_associator f g h := hom_ext_point P (by
    have hc := congrArg (· ▷ map P hD h) (whiskerLeft_mapComp_hom P hD (r _).point f g)
    simp only [comp_whiskerRight, whisker_assoc] at hc
    simp only [whiskerLeft_map₂, whiskerLeft_mapComp_hom, whiskerLeft_mapComp_inv,
      whiskerLeft_map_whiskerLeft, Bicategory.whiskerLeft_comp, Category.assoc]
    simp [reassoc_of% hc, mapPoint_naturality_assoc, map_map_assoc, -Functor.map_comp])
  map₂_left_unitor f := hom_ext_point P (by
    have hi := congrArg (· ▷ map P hD f) (whiskerLeft_mapId P hD (r _).point)
    simp only [comp_whiskerRight, whisker_assoc] at hi
    rw [← Iso.eq_inv_comp, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq] at hi
    simp only [whiskerLeft_map₂, whiskerLeft_mapComp_hom, Bicategory.whiskerLeft_comp,
      Category.assoc]
    rw [reassoc_of% hi]
    simp [← mapPoint_inv_naturality, map_map_assoc, -Functor.map_comp])
  map₂_right_unitor f := hom_ext_point P (by
    simp only [whiskerLeft_map₂, whiskerLeft_mapComp_hom, whiskerLeft_map_whiskerLeft,
      Bicategory.whiskerLeft_comp, Category.assoc]
    simp [whiskerLeft_mapId, map_map_assoc, -Functor.map_comp])

@[simp]
theorem pseudofunctor_map (f : X ⟶ Y) : (pseudofunctor P hD).map f = map P hD f := rfl

@[simp]
theorem pseudofunctor_map₂ (θ : f ⟶ g) : (pseudofunctor P hD).map₂ θ = map₂ P hD θ := rfl

end Realisation

end CategoryTheory.Bicategory

end
