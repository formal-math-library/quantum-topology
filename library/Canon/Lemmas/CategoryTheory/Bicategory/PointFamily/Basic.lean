/-
Families of 1-morphisms indexed by the points of an object.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Families indexed by points

Let `R` and `I` be objects of bicategories, with a multiplicative functor `ψ` from the
endomorphisms of `R` to those of `I`. The points of `X` are the 1-morphisms `R ⟶ X`. A family of
points of `X` in `T` assigns a 1-morphism `I ⟶ T` to each point, commuting with the endomorphisms
along `ψ`.

When `X` is a retract of `R`, a family is determined by its value at the point of the retraction
(`CategoryTheory.Bicategory.PointFamily.hom_ext`).

## Main definitions

* `CategoryTheory.Bicategory.EndoMap`: multiplicative functors between endomorphisms.
* `CategoryTheory.Bicategory.PointFamily`: families indexed by points, forming a category.
* `CategoryTheory.Bicategory.PointFamily.postcomp`,
  `CategoryTheory.Bicategory.PointFamily.precomp`: their composites with 1-morphisms.
* `CategoryTheory.Bicategory.PointRetraction`: an object as a retract of `R`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A functor between categories of endomorphisms that preserves composition coherently. -/
structure EndoMap (R : M) (I : D) where
  /-- The functor. -/
  functor : (R ⟶ R) ⥤ (I ⟶ I)
  /-- The comparison of composites. -/
  comp (c d : R ⟶ R) : functor.obj (c ≫ d) ≅ functor.obj c ≫ functor.obj d
  comp_naturality_left {c c' : R ⟶ R} (η : c ⟶ c') (d : R ⟶ R) :
    functor.map (η ▷ d) ≫ (comp c' d).hom = (comp c d).hom ≫ functor.map η ▷ functor.obj d
  comp_naturality_right (c : R ⟶ R) {d d' : R ⟶ R} (η : d ⟶ d') :
    functor.map (c ◁ η) ≫ (comp c d').hom = (comp c d).hom ≫ functor.obj c ◁ functor.map η
  comp_assoc (c d e : R ⟶ R) :
    functor.map (α_ c d e).hom ≫ (comp c (d ≫ e)).hom ≫ functor.obj c ◁ (comp d e).hom =
      (comp (c ≫ d) e).hom ≫ (comp c d).hom ▷ functor.obj e ≫
        (α_ (functor.obj c) (functor.obj d) (functor.obj e)).hom

variable {R : M} {I : D}

attribute [reassoc] EndoMap.comp_naturality_left EndoMap.comp_naturality_right EndoMap.comp_assoc

/-- A family of 1-morphisms out of `I`, indexed by the points of `X` and commuting with the
endomorphisms of `R`. -/
structure PointFamily (ψ : EndoMap R I) (X : M) (T : D) where
  /-- The underlying functor. -/
  functor : (R ⟶ X) ⥤ (I ⟶ T)
  /-- The action of endomorphisms. -/
  act (c : R ⟶ R) (x : R ⟶ X) : ψ.functor.obj c ≫ functor.obj x ≅ functor.obj (c ≫ x)
  act_naturality_left {c c' : R ⟶ R} (η : c ⟶ c') (x : R ⟶ X) :
    ψ.functor.map η ▷ functor.obj x ≫ (act c' x).hom = (act c x).hom ≫ functor.map (η ▷ x)
  act_naturality_right (c : R ⟶ R) {x y : R ⟶ X} (θ : x ⟶ y) :
    ψ.functor.obj c ◁ functor.map θ ≫ (act c y).hom = (act c x).hom ≫ functor.map (c ◁ θ)
  act_assoc (c d : R ⟶ R) (x : R ⟶ X) :
    (ψ.comp c d).hom ▷ functor.obj x ≫
        (α_ (ψ.functor.obj c) (ψ.functor.obj d) (functor.obj x)).hom ≫
          ψ.functor.obj c ◁ (act d x).hom ≫ (act c (d ≫ x)).hom =
      (act (c ≫ d) x).hom ≫ functor.map (α_ c d x).hom

attribute [reassoc] PointFamily.act_naturality_left PointFamily.act_naturality_right
  PointFamily.act_assoc

namespace PointFamily

variable {ψ : EndoMap R I} {X Y : M} {T T' : D}

/-- A morphism of families: natural and commuting with the action. -/
@[ext]
structure Hom (W W' : PointFamily ψ X T) where
  /-- The components. -/
  nat : W.functor ⟶ W'.functor
  comm (c : R ⟶ R) (x : R ⟶ X) :
    ψ.functor.obj c ◁ nat.app x ≫ (W'.act c x).hom = (W.act c x).hom ≫ nat.app (c ≫ x)

attribute [reassoc] Hom.comm

instance : Category (PointFamily ψ X T) where
  Hom := Hom
  id W := { nat := 𝟙 _, comm := fun c x => by simp }
  comp Φ Φ' :=
    { nat := Φ.nat ≫ Φ'.nat
      comm := fun c x => by simp [Φ'.comm, Φ.comm_assoc] }

@[simp]
theorem id_nat (W : PointFamily ψ X T) : Hom.nat (𝟙 W) = 𝟙 W.functor := rfl

@[simp]
theorem comp_nat {W W' W'' : PointFamily ψ X T} (Φ : W ⟶ W') (Φ' : W' ⟶ W'') :
    Hom.nat (Φ ≫ Φ') = Φ.nat ≫ Φ'.nat := rfl

theorem hom_ext' {W W' : PointFamily ψ X T} {Φ Φ' : W ⟶ W'}
    (h : ∀ x, Φ.nat.app x = Φ'.nat.app x) : Φ = Φ' :=
  Hom.ext (NatTrans.ext (funext h))

/-- An isomorphism of families from one of the underlying functors. -/
@[simps, reducible]
def isoMk {W W' : PointFamily ψ X T} (e : W.functor ≅ W'.functor) (comm : ∀ c x,
    ψ.functor.obj c ◁ e.hom.app x ≫ (W'.act c x).hom = (W.act c x).hom ≫ e.hom.app (c ≫ x)) :
    W ≅ W' where
  hom := ⟨e.hom, comm⟩
  inv :=
    { nat := e.inv
      comm := fun c x => by
        rw [← cancel_epi (ψ.functor.obj c ◁ e.hom.app x), ← cancel_mono (e.hom.app (c ≫ x))]
        simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
        rw [← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app]
        simp [comm] }
  hom_inv_id := hom_ext' fun x => e.hom_inv_id_app x
  inv_hom_id := hom_ext' fun x => e.inv_hom_id_app x

/-- The component at a point of an isomorphism of families. -/
@[simps, reducible]
def appIso {W W' : PointFamily ψ X T} (e : W ≅ W') (x : R ⟶ X) :
    W.functor.obj x ≅ W'.functor.obj x where
  hom := e.hom.nat.app x
  inv := e.inv.nat.app x
  hom_inv_id := congrArg (fun Φ : W ⟶ W => Φ.nat.app x) e.hom_inv_id
  inv_hom_id := congrArg (fun Φ : W' ⟶ W' => Φ.nat.app x) e.inv_hom_id

@[reassoc (attr := simp)]
theorem hom_inv_app {W W' : PointFamily ψ X T} (e : W ≅ W') (x : R ⟶ X) :
    e.hom.nat.app x ≫ e.inv.nat.app x = 𝟙 _ :=
  (appIso e x).hom_inv_id

@[reassoc (attr := simp)]
theorem inv_hom_app {W W' : PointFamily ψ X T} (e : W ≅ W') (x : R ⟶ X) :
    e.inv.nat.app x ≫ e.hom.nat.app x = 𝟙 _ :=
  (appIso e x).inv_hom_id

variable (ψ) in
/-- The endomorphisms of `R` as a family of points of `R`. -/
@[simps, reducible]
def regular : PointFamily ψ R I where
  functor := ψ.functor
  act c x := (ψ.comp c x).symm
  act_naturality_left η x := by
    simp [Iso.eq_inv_comp, ← ψ.comp_naturality_left_assoc]
  act_naturality_right c x y θ := by
    simp [Iso.eq_inv_comp, ← ψ.comp_naturality_right_assoc]
  act_assoc c d x := by
    simp only [Iso.symm_hom]
    rw [← cancel_epi (ψ.comp (c ≫ d) x).hom, ← ψ.comp_assoc_assoc]
    simp

/-- A family followed by a 1-morphism. -/
@[simps, reducible]
def postcomp (W : PointFamily ψ X T) (g : T ⟶ T') : PointFamily ψ X T' where
  functor :=
    { obj := fun x => W.functor.obj x ≫ g
      map := fun θ => W.functor.map θ ▷ g }
  act c x := (α_ _ _ _).symm ≪≫ whiskerRightIso (W.act c x) g
  act_naturality_left η x := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
      ← comp_whiskerRight, ← W.act_naturality_left]
    rw [comp_whiskerRight, associator_inv_naturality_left_assoc]
  act_naturality_right c x y θ := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
      ← comp_whiskerRight, ← W.act_naturality_right]
    rw [comp_whiskerRight, associator_inv_naturality_middle_assoc]
  act_assoc c d x := by
    have h := congrArg (· ▷ g) (W.act_assoc c d x)
    simp only [comp_whiskerRight, whisker_assoc, Category.assoc] at h
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
      Category.assoc, ← h]
    bicategory

/-- A family read along a 1-morphism `X ⟶ Y`. -/
@[simps, reducible]
def precomp (W : PointFamily ψ Y T) (f : X ⟶ Y) : PointFamily ψ X T where
  functor :=
    { obj := fun x => W.functor.obj (x ≫ f)
      map := fun θ => W.functor.map (θ ▷ f)
      map_id := fun x => by simp
      map_comp := fun η θ => by simp [← Functor.map_comp] }
  act c x := W.act c (x ≫ f) ≪≫ W.functor.mapIso (α_ c x f).symm
  act_naturality_left η x := by
    simp [W.act_naturality_left_assoc, ← Functor.map_comp]
  act_naturality_right c x y θ := by
    simp [W.act_naturality_right_assoc, ← Functor.map_comp]
  act_assoc c d x := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp,
      Category.assoc]
    rw [W.act_naturality_right_assoc, reassoc_of% (W.act_assoc c d (x ≫ f))]
    simp only [← Functor.map_comp]
    congr 2
    bicategory

/-- A 2-morphism as a morphism of composite families. -/
@[simps, reducible]
def postcompMap (W : PointFamily ψ X T) {g g' : T ⟶ T'} (γ : g ⟶ g') :
    W.postcomp g ⟶ W.postcomp g' where
  nat := { app := fun x => W.functor.obj x ◁ γ
           naturality := fun x y θ => (whisker_exchange (W.functor.map θ) γ).symm }
  comm c x := by
    change ψ.functor.obj c ◁ W.functor.obj x ◁ γ ≫ (α_ _ _ _).inv ≫ (W.act c x).hom ▷ g' =
      ((α_ _ _ _).inv ≫ (W.act c x).hom ▷ g) ≫ W.functor.obj (c ≫ x) ◁ γ
    rw [Category.assoc, ← whisker_exchange, comp_whiskerLeft]
    simp

/-- A 2-morphism as a morphism of the families read along its ends. -/
@[simps, reducible]
def precompMap (W : PointFamily ψ Y T) {f f' : X ⟶ Y} (θ : f ⟶ f') :
    W.precomp f ⟶ W.precomp f' where
  nat :=
    { app := fun x => W.functor.map (x ◁ θ)
      naturality := fun x y η => by
        change W.functor.map (η ▷ f) ≫ W.functor.map (y ◁ θ) =
          W.functor.map (x ◁ θ) ≫ W.functor.map (η ▷ f')
        rw [← Functor.map_comp, ← Functor.map_comp, whisker_exchange] }
  comm c x := by
    change ψ.functor.obj c ◁ W.functor.map (x ◁ θ) ≫
        (W.act c (x ≫ f')).hom ≫ W.functor.map (α_ c x f').inv =
      ((W.act c (x ≫ f)).hom ≫ W.functor.map (α_ c x f).inv) ≫ W.functor.map ((c ≫ x) ◁ θ)
    rw [W.act_naturality_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      associator_inv_naturality_right]

end PointFamily

/-- An object as a retract of `R`: a point, a 1-morphism back and 2-morphisms exhibiting the
identity as a direct summand of their composite. -/
structure PointRetraction (R X : M) where
  /-- The point. -/
  point : R ⟶ X
  /-- The 1-morphism back. -/
  back : X ⟶ R
  /-- The inclusion of the identity. -/
  sec : 𝟙 X ⟶ back ≫ point
  /-- The projection onto the identity. -/
  ret : back ≫ point ⟶ 𝟙 X
  sec_ret : sec ≫ ret = 𝟙 (𝟙 X)

namespace PointFamily

variable {ψ : EndoMap R I} {X : M} {T : D} (r : PointRetraction R X)

/-- The value at the point of a retraction maps onto every value. -/
def absorb (W : PointFamily ψ X T) (x : R ⟶ X) :
    ψ.functor.obj (x ≫ r.back) ≫ W.functor.obj r.point ⟶ W.functor.obj x :=
  (W.act (x ≫ r.back) r.point).hom ≫
    W.functor.map ((α_ _ _ _).hom ≫ x ◁ r.ret ≫ (ρ_ x).hom)

/-- Every value is a direct summand of one built from the value at the point of a retraction. -/
def emit (W : PointFamily ψ X T) (x : R ⟶ X) :
    W.functor.obj x ⟶ ψ.functor.obj (x ≫ r.back) ≫ W.functor.obj r.point :=
  W.functor.map ((ρ_ x).inv ≫ x ◁ r.sec ≫ (α_ _ _ _).inv) ≫
    (W.act (x ≫ r.back) r.point).inv

@[reassoc (attr := simp)]
theorem emit_absorb (W : PointFamily ψ X T) (x : R ⟶ X) :
    W.emit r x ≫ W.absorb r x = 𝟙 _ := by
  simp only [emit, absorb, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
    ← Bicategory.whiskerLeft_comp_assoc, r.sec_ret]
  simp

@[reassoc]
theorem absorb_naturality (W : PointFamily ψ X T) {x y : R ⟶ X} (θ : x ⟶ y) :
    ψ.functor.map (θ ▷ r.back) ▷ W.functor.obj r.point ≫ W.absorb r y =
      W.absorb r x ≫ W.functor.map θ := by
  simp only [absorb, W.act_naturality_left_assoc, Category.assoc, ← Functor.map_comp]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, whiskerRight_id]
  simp

/-- Absorption commutes with the action. -/
@[reassoc]
theorem absorb_act (W : PointFamily ψ X T) (c : R ⟶ R) (x : R ⟶ X) :
    ψ.functor.obj c ◁ W.absorb r x ≫ (W.act c x).hom =
      (α_ _ _ _).inv ≫ ((ψ.comp c (x ≫ r.back)).inv ≫
        ψ.functor.map (α_ c x r.back).inv) ▷ W.functor.obj r.point ≫
          W.absorb r (c ≫ x) := by
  simp only [absorb, Bicategory.whiskerLeft_comp, Category.assoc, W.act_naturality_right,
    comp_whiskerRight, W.act_naturality_left_assoc]
  rw [← cancel_epi (α_ _ _ _).hom, ← cancel_epi ((ψ.comp c (x ≫ r.back)).hom ▷ _),
    reassoc_of% (W.act_assoc c (x ≫ r.back) r.point)]
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, ← Functor.map_comp]
  congr 2
  bicategory

theorem Hom.emit_comm {W W' : PointFamily ψ X T} (Φ : W ⟶ W') (x : R ⟶ X) :
    Φ.nat.app x =
      W.emit r x ≫ ψ.functor.obj (x ≫ r.back) ◁ Φ.nat.app r.point ≫ W'.absorb r x := by
  simp only [absorb, Φ.comm_assoc, ← Φ.nat.naturality]
  rw [← Category.assoc (W.act _ _).hom, ← absorb, W.emit_absorb_assoc]

/-- Morphisms of families agree as soon as they agree at the point of a retraction. -/
theorem hom_ext {W W' : PointFamily ψ X T} {Φ Φ' : W ⟶ W'}
    (h : Φ.nat.app r.point = Φ'.nat.app r.point) : Φ = Φ' :=
  hom_ext' fun x => by rw [Hom.emit_comm r Φ x, Hom.emit_comm r Φ' x, h]

end PointFamily

end CategoryTheory.Bicategory

end
