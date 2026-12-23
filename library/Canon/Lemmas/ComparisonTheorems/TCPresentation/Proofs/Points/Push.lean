import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Level

/-!
# Images of points under morphisms of level diagrams

A morphism of level diagrams sends points to points, strictly compatibly with restriction, and icons
between morphisms give transformations.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.LevelPoint.push`: the images of points.
* `ComparisonTheorems.TCPresentation.Points.LevelPoint.pushFunctor`: the images of points as a functor of
  the morphism of level diagrams.
* `ComparisonTheorems.TCPresentation.Points.LevelPoint.pushCompIso`, `pushIdIso`: the images under
  composites and identities.
-/

universe w

noncomputable section

open CategoryTheory CategoryTheory.Limits Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

section Collage

variable {B B' : Collage k P}

/-- The image of a point under a morphism of collages. -/
@[simps]
def pushPoint (F : CollageHom B B') (e : CollagePoint B) : CollagePoint B' where
  cell i j h := (F.app i j h).obj (e.cell i j h)
  compIso {i j l} h h' := F.μ h h' _ _ ≪≫ (F.app i l (h.trans h')).mapIso (e.compIso h h')
  unitIso i := F.ε i ≪≫ (F.app i i le_rfl).mapIso (e.unitIso i)
  compIso_assoc {i j l p} h h' h'' := by
    rw [← B'.mulHom_id_right, ← B'.mulHom_id_left]
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [mulHom_comp_left_assoc, ← (F.app l p h'').map_id, F.μ_naturality_assoc, ← Functor.map_comp,
      point_assoc, Functor.map_comp, Functor.map_comp, (F.app l p h'').map_id, B'.mulHom_id_right,
      reassoc_of% (F.μ_assoc h h' h'' (e.cell _ _ h) (e.cell _ _ h') (e.cell _ _ h'')),
      mulHom_comp_right_assoc, ← (F.app i j h).map_id, F.μ_naturality_assoc,
      (F.app i j h).map_id, B'.mulHom_id_left]
  compIso_lu {i j} h := by
    rw [← B'.mulHom_id_right]
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [mulHom_comp_left_assoc, ← (F.app i j h).map_id, F.μ_naturality_assoc, ← Functor.map_comp,
      point_lu, (F.app i j h).map_id, B'.mulHom_id_right]
    exact F.μ_lu h _
  compIso_ru {i j} h := by
    rw [← B'.mulHom_id_left]
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [mulHom_comp_right_assoc, ← (F.app i j h).map_id, F.μ_naturality_assoc, ← Functor.map_comp,
      point_ru, (F.app i j h).map_id, B'.mulHom_id_left]
    exact F.μ_ru h _

/-- The image of a morphism of points under a morphism of collages. -/
def pushPointHom (F : CollageHom B B') {e e' : CollagePoint B} (u : e ⟶ e') :
    pushPoint F e ⟶ pushPoint F e' where
  app i j h := (F.app i j h).map (u.app i j h)
  comp_comm {i j l} h h' := by
    change ((F.μ h h' _ _).hom ≫ (F.app i l (h.trans h')).map _) ≫
        (F.app i l (h.trans h')).map _ =
      B'.mulHom h h' ((F.app i j h).map _) ((F.app j l h').map _) ≫
        (F.μ h h' _ _).hom ≫ (F.app i l (h.trans h')).map _
    rw [F.μ_naturality_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, u.comp_comm]
  unit_comm i := by
    change ((F.ε i).hom ≫ (F.app i i le_rfl).map _) ≫ (F.app i i le_rfl).map _ =
      (F.ε i).hom ≫ (F.app i i le_rfl).map _
    rw [Category.assoc, ← Functor.map_comp, u.unit_comm]

end Collage


namespace LevelPoint

variable {n : ℕ} {L L' : LevelData k n P}

/-- The image of a point under a morphism of level diagrams. -/
def pushObj (F : LevelHom L L') (x : LevelPoint L) : LevelPoint L' where
  point S := pushPoint (F.hom S) (x.point S)
  mulIso {_ _ W} s i j h := F.ν s h _ _ ≪≫ ((F.hom W).app i j h).mapIso (x.mulIso s h)
  oneIso {E} hE i j h := F.oneIso hE h ≪≫ ((F.hom E).app i j h).mapIso (x.oneIso hE h)
  mulIso_comp {T U W} s i j l h h' := by
    change (((L'.prod s).interchange h h' _ _ _ _).hom ≫ (L'.prod s).map (h.trans h')
        (((F.hom T).μ h h' _ _).hom ≫ ((F.hom T).app i l (h.trans h')).map _)
        (((F.hom U).μ h h' _ _).hom ≫ ((F.hom U).app i l (h.trans h')).map _)) ≫
          (F.ν s (h.trans h') _ _).hom ≫ ((F.hom W).app i l (h.trans h')).map _ =
      (L'.collage W).mulHom h h' ((F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map _)
          ((F.ν s h' _ _).hom ≫ ((F.hom W).app j l h').map _) ≫
        ((F.hom W).μ h h' _ _).hom ≫ ((F.hom W).app i l (h.trans h')).map _
    rw [← CollageProduct.map_comp, Category.assoc, Category.assoc,
      reassoc_of% (F.ν_naturality s (h.trans h') _ _), reassoc_of% (F.ν_comp s h h' _ _ _ _),
      ← (L'.collage W).mulHom_comp, Category.assoc, (F.hom W).μ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [← x.mulIso_comp s h h', Category.assoc]
  mulIso_unit {T U W} s i := by
    change (((L'.prod s).unitIso i).hom ≫ (L'.prod s).map le_rfl
        (((F.hom T).ε i).hom ≫ ((F.hom T).app i i le_rfl).map _)
        (((F.hom U).ε i).hom ≫ ((F.hom U).app i i le_rfl).map _)) ≫
          (F.ν s le_rfl _ _).hom ≫ ((F.hom W).app i i le_rfl).map _ =
      ((F.hom W).ε i).hom ≫ ((F.hom W).app i i le_rfl).map _
    rw [← CollageProduct.map_comp, Category.assoc, Category.assoc,
      reassoc_of% (F.ν_naturality s le_rfl _ _), reassoc_of% (F.ν_unit s i)]
    simp only [← Functor.map_comp]
    rw [← x.mulIso_unit s i, Category.assoc]
  oneIso_comp {E} hE i j l h h' := by
    change _ ≫ (F.oneIso hE (h.trans h')).hom ≫ ((F.hom E).app i l (h.trans h')).map _ =
      (L'.collage E).mulHom h h' ((F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _)
          ((F.oneIso hE h').hom ≫ ((F.hom E).app j l h').map _) ≫
        ((F.hom E).μ h h' _ _).hom ≫ ((F.hom E).app i l (h.trans h')).map _
    rw [reassoc_of% (F.oneIso_comp hE h h'), ← (L'.collage E).mulHom_comp, Category.assoc,
      (F.hom E).μ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [x.oneIso_comp hE h h']
  oneIso_unit {E} hE i := by
    change _ ≫ (F.oneIso hE le_rfl).hom ≫ ((F.hom E).app i i le_rfl).map _ =
      ((F.hom E).ε i).hom ≫ ((F.hom E).app i i le_rfl).map _
    rw [reassoc_of% (F.oneIso_unit hE i), ← Functor.map_comp, x.oneIso_unit hE i]
  mulIso_α {T U V TU UV W} a b c d i j h := by
    change (L'.prod b).map h ((F.ν a h _ _).hom ≫ ((F.hom TU).app i j h).map _) (𝟙 _) ≫
        (F.ν b h _ _).hom ≫ ((F.hom W).app i j h).map _ =
      (L'.α a b c d h _ _ _).hom ≫
        (L'.prod d).map h (𝟙 _) ((F.ν c h _ _).hom ≫ ((F.hom UV).app i j h).map _) ≫
          (F.ν d h _ _).hom ≫ ((F.hom W).app i j h).map _
    rw [prod_map_comp_left, prod_map_comp_right, Category.assoc, Category.assoc,
      ← ((F.hom V).app i j h).map_id, ← ((F.hom T).app i j h).map_id,
      reassoc_of% (F.ν_naturality b h _ _), reassoc_of% (F.ν_naturality d h _ _),
      ((F.hom V).app i j h).map_id, ((F.hom T).app i j h).map_id,
      ← reassoc_of% (F.ν_α a b c d h _ _ _)]
    simp only [← Functor.map_comp]
    rw [x.mulIso_α a b c d h]
  mulIso_σ {T U W} a b i j h := by
    change (L'.σ a b h _ _).hom ≫ (F.ν b h _ _).hom ≫ ((F.hom W).app i j h).map _ =
      (F.ν a h _ _).hom ≫ ((F.hom W).app i j h).map _
    rw [← reassoc_of% (F.ν_σ a b h _ _), ← Functor.map_comp, x.mulIso_σ a b h]
  mulIso_υ {E S} hE a i j h := by
    change (L'.prod a).map h ((F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _) (𝟙 _) ≫
        (F.ν a h _ _).hom ≫ ((F.hom S).app i j h).map _ = (L'.υ hE a h _).hom
    rw [prod_map_comp_left, Category.assoc, ← ((F.hom S).app i j h).map_id,
      reassoc_of% (F.ν_naturality a h _ _), ((F.hom S).app i j h).map_id, ← F.ν_υ hE a h _]
    simp only [← Functor.map_comp]
    rw [x.mulIso_υ hE a h]

/-- The images of points under a morphism of level diagrams. -/
@[simps]
def push (F : LevelHom L L') : LevelPoint L ⥤ LevelPoint L' where
  obj := pushObj F
  map u :=
    { app := fun S => pushPointHom (F.hom S) (u.app S)
      mulIso_comm := fun {T U W} s i j h => by
        change ((F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map _) ≫ ((F.hom W).app i j h).map _ =
          (L'.prod s).map h (((F.hom T).app i j h).map _) (((F.hom U).app i j h).map _) ≫
            (F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map _
        rw [reassoc_of% (F.ν_naturality s h _ _), Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, u.mulIso_comm]
      oneIso_comm := fun {E} hE i j h => by
        change ((F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _) ≫ ((F.hom E).app i j h).map _ =
          (F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _
        rw [Category.assoc, ← Functor.map_comp, u.oneIso_comm] }
  map_id x := hom_ext fun S => point_hom_ext fun i j h => ((F.hom S).app i j h).map_id _
  map_comp u v := hom_ext fun S => point_hom_ext fun i j h => ((F.hom S).app i j h).map_comp _ _

/-- Invertible morphisms of cells that form a morphism of points of a level diagram form an
invertible one. -/
def isoMk {x y : LevelPoint L} (u : ∀ S, x.point S ≅ y.point S)
    (mul : ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j),
      (x.mulIso s h).hom ≫ (u W).hom.app i j h =
        (L.prod s).map h ((u T).hom.app i j h) ((u U).hom.app i j h) ≫ (y.mulIso s h).hom)
    (one : ∀ {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j),
      (x.oneIso hE h).hom ≫ (u E).hom.app i j h = (y.oneIso hE h).hom) : x ≅ y where
  hom := ⟨fun S => (u S).hom, mul, one⟩
  inv :=
    { app := fun S => (u S).inv
      mulIso_comm := fun {T U W} s i j h => by
        have e : ∀ S, (u S).hom.app i j h ≫ (u S).inv.app i j h = 𝟙 _ := fun S =>
          congrArg (fun v => PointHom.app v i j h) (u S).hom_inv_id
        have e' : ∀ S, (u S).inv.app i j h ≫ (u S).hom.app i j h = 𝟙 _ := fun S =>
          congrArg (fun v => PointHom.app v i j h) (u S).inv_hom_id
        have a : (L.prod s).map h ((u T).inv.app i j h) ((u U).inv.app i j h) ≫
            (L.prod s).map h ((u T).hom.app i j h) ((u U).hom.app i j h) = 𝟙 _ := by
          rw [CollageProduct.map_comp, e', e', CollageProduct.map_id]
        rw [← Category.id_comp ((y.mulIso s h).hom ≫ _), ← a, Category.assoc,
          ← reassoc_of% (mul s h), e, Category.comp_id]
      oneIso_comm := fun {E} hE i j h => by
        have e : (u E).hom.app i j h ≫ (u E).inv.app i j h = 𝟙 _ :=
          congrArg (fun v => PointHom.app v i j h) (u E).hom_inv_id
        rw [← one hE h, Category.assoc, e, Category.comp_id] }
  hom_inv_id := hom_ext fun S => (u S).hom_inv_id
  inv_hom_id := hom_ext fun S => (u S).inv_hom_id

/-- The transformation of the images of points that an icon gives. -/
def pushIcon {F G : LevelHom L L'} (η : F ⟶ G) : push F ⟶ push G where
  app x :=
    { app := fun S =>
        { app := fun i j h => LevelHom.Icon.cellApp η S h ((x.point S).cell i j h)
          comp_comm := fun {i j l} h h' => by
            change (((F.hom S).μ h h' _ _).hom ≫ ((F.hom S).app i l (h.trans h')).map _) ≫
                ((η.app S).app i l (h.trans h')).app _ =
              (L'.collage S).mulHom h h'
                (((η.app S).app i j h).app _) (((η.app S).app j l h').app _) ≫
                  ((G.hom S).μ h h' _ _).hom ≫ ((G.hom S).app i l (h.trans h')).map _
            rw [Category.assoc, NatTrans.naturality, reassoc_of% ((η.app S).μ_comm h h' _ _)]
            simp only [Collage.mulHom, Category.assoc]
          unit_comm := fun i => by
            change (((F.hom S).ε i).hom ≫ ((F.hom S).app i i le_rfl).map _) ≫
                ((η.app S).app i i le_rfl).app _ =
              ((G.hom S).ε i).hom ≫ ((G.hom S).app i i le_rfl).map _
            rw [Category.assoc, NatTrans.naturality, reassoc_of% ((η.app S).ε_comm i)] }
      mulIso_comm := fun {T U W} s i j h => by
        change ((F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map _) ≫ ((η.app W).app i j h).app _ =
          (L'.prod s).map h (((η.app T).app i j h).app _) (((η.app U).app i j h).app _) ≫
            (G.ν s h _ _).hom ≫ ((G.hom W).app i j h).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.ν_comm s h _ _)]
      oneIso_comm := fun {E} hE i j h => by
        change ((F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _) ≫ ((η.app E).app i j h).app _ =
          (G.oneIso hE h).hom ≫ ((G.hom E).app i j h).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.oneIso_comm hE h)] }
  naturality x y u := hom_ext fun S => point_hom_ext fun i j h =>
    ((η.app S).app i j h).naturality ((u.app S).app i j h)

/-- The images of points, as a functor of the morphism of level diagrams. -/
@[simps]
def pushFunctor : LevelHom L L' ⥤ LevelPoint L ⥤ LevelPoint L' where
  obj := push
  map := pushIcon
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The image of a point under a composite is the image of its image. -/
def pushCompIso {L'' : LevelData k n P} (F : LevelHom L L') (G : LevelHom L' L'') :
    push F ⋙ push G ≅ push (F.comp G) :=
  NatIso.ofComponents (fun x => isoMk (fun S => pointIso (fun i j h => Iso.refl _)
    (fun {i j l} h h' => by
      change (((G.hom S).μ h h' _ _).hom ≫ ((G.hom S).app i l (h.trans h')).map
          (((F.hom S).μ h h' _ _).hom ≫ ((F.hom S).app i l (h.trans h')).map _)) ≫ 𝟙 _ =
        (L''.collage S).mulHom h h' (𝟙 _) (𝟙 _) ≫ (((G.hom S).μ h h' _ _).hom ≫
          ((G.hom S).app i l (h.trans h')).map ((F.hom S).μ h h' _ _).hom) ≫
            ((G.hom S).app i l (h.trans h')).map (((F.hom S).app i l (h.trans h')).map _)
      rw [Category.comp_id, Collage.mulHom_id, Category.id_comp, Functor.map_comp, Category.assoc])
    fun i => by
      change (((G.hom S).ε i).hom ≫ ((G.hom S).app i i le_rfl).map
          (((F.hom S).ε i).hom ≫ ((F.hom S).app i i le_rfl).map _)) ≫ 𝟙 _ =
        (((G.hom S).ε i).hom ≫ ((G.hom S).app i i le_rfl).map ((F.hom S).ε i).hom) ≫
          ((G.hom S).app i i le_rfl).map (((F.hom S).app i i le_rfl).map _)
      rw [Category.comp_id, Functor.map_comp, Category.assoc])
    (fun {T U W} s i j h => by
      change ((G.ν s h _ _).hom ≫ ((G.hom W).app i j h).map
          ((F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map _)) ≫ 𝟙 _ =
        (L''.prod s).map h (𝟙 _) (𝟙 _) ≫ ((G.ν s h _ _).hom ≫
          ((G.hom W).app i j h).map (F.ν s h _ _).hom) ≫
            ((G.hom W).app i j h).map (((F.hom W).app i j h).map _)
      rw [Category.comp_id, CollageProduct.map_id, Category.id_comp, Functor.map_comp,
        Category.assoc])
    fun {E} hE i j h => by
      change ((G.oneIso hE h).hom ≫ ((G.hom E).app i j h).map
          ((F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _)) ≫ 𝟙 _ =
        ((G.oneIso hE h).hom ≫ ((G.hom E).app i j h).map (F.oneIso hE h).hom) ≫
          ((G.hom E).app i j h).map (((F.hom E).app i j h).map _)
      rw [Category.comp_id, Functor.map_comp, Category.assoc])
    fun {x y} u => hom_ext fun S => point_hom_ext fun i j h =>
      (Category.comp_id _).trans (Category.id_comp _).symm

/-- The image of a point under the identity is the point. -/
def pushIdIso (L : LevelData k n P) : 𝟭 (LevelPoint L) ≅ push (LevelHom.id L) :=
  NatIso.ofComponents (fun x => isoMk (fun S => pointIso (fun i j h => Iso.refl _)
    (fun {i j l} h h' => by
      change ((x.point S).compIso h h').hom ≫ 𝟙 _ =
        (L.collage S).mulHom h h' (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫ ((x.point S).compIso h h').hom
      rw [Category.comp_id, Collage.mulHom_id, Category.id_comp, Category.id_comp])
    fun i => by
      change ((x.point S).unitIso i).hom ≫ 𝟙 _ = 𝟙 _ ≫ ((x.point S).unitIso i).hom
      rw [Category.comp_id, Category.id_comp])
    (fun {T U W} s i j h => by
      change (x.mulIso s h).hom ≫ 𝟙 _ = (L.prod s).map h (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫ (x.mulIso s h).hom
      rw [Category.comp_id, CollageProduct.map_id, Category.id_comp, Category.id_comp])
    fun {E} hE i j h => by
      change (x.oneIso hE h).hom ≫ 𝟙 _ = 𝟙 _ ≫ (x.oneIso hE h).hom
      rw [Category.comp_id, Category.id_comp])
    fun {x y} u => hom_ext fun S => point_hom_ext fun i j h =>
      (Category.comp_id _).trans (Category.id_comp _).symm

end LevelPoint

end ComparisonTheorems.TCPresentation.Points
