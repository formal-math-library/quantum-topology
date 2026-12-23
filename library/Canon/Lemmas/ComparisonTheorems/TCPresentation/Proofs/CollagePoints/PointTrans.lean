import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Basic

/-!
# Maps of points of collages

The points of the restrictions of a collage on `P` along the chains of elements of `P` are
restricted along maps of chains.  A map of points between two collages is a family of functors on
these points that commute with restriction up to coherent isomorphisms.  A morphism of collages is
one.

## Main definitions

* `ComparisonTheorems.TCPresentation.mapPoints`: a morphism of collages carries points to points.
* `ComparisonTheorems.TCPresentation.PointTrans`: the maps of points between two collages.
* `ComparisonTheorems.TCPresentation.PointTrans.ofHom`: the functor from the morphisms of collages.
-/

universe w

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

/-- The image of a point under a morphism of collages. -/
def mapPoint (G : CollageHom B B') (e : CollagePoint B) : CollagePoint B' where
  cell i j h := (G.app i j h).obj (e.cell i j h)
  compIso h h' := G.μ h h' _ _ ≪≫ (G.app _ _ _).mapIso (e.compIso h h')
  unitIso i := G.ε i ≪≫ (G.app i i le_rfl).mapIso (e.unitIso i)
  compIso_assoc {i j l p} h h' h'' := by
    have e₁ := G.μ_naturality_left (h.trans h') h'' (e.compIso h h').hom (e.cell l p h'')
    have e₂ := G.μ_naturality_right h (h'.trans h'') (e.cell i j h) (e.compIso h' h'').hom
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [Collage.mulRight_comp, Collage.mulLeft_comp, Category.assoc, Category.assoc,
      reassoc_of% e₁, ← Functor.map_comp, e.compIso_assoc h h' h'', Functor.map_comp,
      Functor.map_comp, reassoc_of% (G.μ_assoc h h' h''), reassoc_of% e₂]
  compIso_lu {i j} h := by
    have e₁ := G.μ_naturality_left le_rfl h (e.unitIso i).hom (e.cell i j h)
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [Collage.mulRight_comp, Category.assoc, reassoc_of% e₁, ← Functor.map_comp, e.compIso_lu h,
      G.μ_lu]
  compIso_ru {i j} h := by
    have e₁ := G.μ_naturality_right h le_rfl (e.cell i j h) (e.unitIso j).hom
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [Collage.mulLeft_comp, Category.assoc, reassoc_of% e₁, ← Functor.map_comp, e.compIso_ru h,
      G.μ_ru]

/-- A morphism of collages carries points to points. -/
def mapPoints (G : CollageHom B B') : CollagePoint B ⥤ CollagePoint B' where
  obj := mapPoint G
  map {e e'} u :=
    { app i j h := (G.app i j h).map (u.app i j h)
      comp_comm {i j l} h h' := by
        have e₁ := G.μ_naturality h h' (u.app i j h) (u.app j l h')
        change ((G.μ h h' _ _).hom ≫ (G.app i l _).map (e.compIso h h').hom) ≫
          (G.app i l _).map (u.app i l _) = B'.mulHom h h' ((G.app i j h).map (u.app i j h))
            ((G.app j l h').map (u.app j l h')) ≫ (G.μ h h' _ _).hom ≫
              (G.app i l _).map (e'.compIso h h').hom
        rw [reassoc_of% e₁, Category.assoc, ← Functor.map_comp, u.comp_comm h h', Functor.map_comp]
      unit_comm i := by
        change ((G.ε i).hom ≫ (G.app i i _).map (e.unitIso i).hom) ≫
          (G.app i i _).map (u.app i i _) = (G.ε i).hom ≫ (G.app i i _).map (e'.unitIso i).hom
        rw [Category.assoc, ← Functor.map_comp, u.unit_comm] }
  map_id _ := point_hom_ext fun i j h => (G.app i j h).map_id _
  map_comp _ _ := point_hom_ext fun i j h => (G.app i j h).map_comp _ _

/-- An icon between morphisms of collages gives a transformation of the functors on points. -/
def mapPointsHom {G G' : CollageHom B B'} (η : G ⟶ G') : mapPoints G ⟶ mapPoints G' where
  app e :=
    { app i j h := (η.app i j h).app (e.cell i j h)
      comp_comm {i j l} h h' := by
        have e₁ := η.μ_comm h h' (e.cell i j h) (e.cell j l h')
        change ((G.μ h h' _ _).hom ≫ (G.app i l _).map (e.compIso h h').hom) ≫
          (η.app i l _).app (e.cell i l _) = B'.mulHom h h' ((η.app i j h).app (e.cell i j h))
            ((η.app j l h').app (e.cell j l h')) ≫ (G'.μ h h' _ _).hom ≫
              (G'.app i l _).map (e.compIso h h').hom
        rw [Category.assoc, NatTrans.naturality, reassoc_of% e₁, Collage.mulHom, Category.assoc]
      unit_comm i := by
        change ((G.ε i).hom ≫ (G.app i i _).map (e.unitIso i).hom) ≫
          (η.app i i _).app (e.cell i i _) = (G'.ε i).hom ≫ (G'.app i i _).map (e.unitIso i).hom
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.ε_comm i)] }
  naturality _ _ u := point_hom_ext fun i j h => (η.app i j h).naturality (u.app i j h)

variable (B) in
/-- The restriction of the points over a chain along a map of chains. -/
def restrictChain {r q : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1)) :
    CollagePoint (B.restrict x) ⥤ CollagePoint (B.restrict (x.comp t)) :=
  restrictPoints (B.restrict x) t

/-- The images of points under a morphism of collages commute with restriction. -/
def mapPointsRestrict (G : CollageHom B B') {r q : ℕ} (x : Fin (r + 1) →o P)
    (t : Fin (q + 1) →o Fin (r + 1)) :
    mapPoints (G.restrict x) ⋙ restrictChain B' x t ≅
      restrictChain B x t ⋙ mapPoints (G.restrict (x.comp t)) :=
  Iso.refl _

variable (B B') in
/-- A *map of points* from a collage `B` on `P` to a collage `B'`: functors from the points of the
restrictions of `B` along chains of elements of `P` to those of `B'`, which commute with the
restriction along maps of chains up to isomorphisms that are compatible with composition. -/
structure PointTrans where
  /-- The functor on the points over a chain. -/
  functor {r : ℕ} (x : Fin (r + 1) →o P) :
    CollagePoint (B.restrict x) ⥤ CollagePoint (B'.restrict x)
  /-- It commutes with restriction along a map of chains. -/
  restrictIso {r q : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1)) :
    functor x ⋙ restrictChain B' x t ≅ restrictChain B x t ⋙ functor (x.comp t)
  /-- The comparison for a composite of restrictions. -/
  restrictIso_comp {r q s : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1))
    (v : Fin (s + 1) →o Fin (q + 1)) (e : CollagePoint (B.restrict x)) :
    (restrictIso x (t.comp v)).hom.app e =
      (restrictChain B' (x.comp t) v).map ((restrictIso x t).hom.app e) ≫
        (restrictIso (x.comp t) v).hom.app ((restrictChain B x t).obj e)

namespace PointTrans

/-- A morphism of maps of points: transformations that are compatible with restriction. -/
@[ext]
structure Hom (Φ Ψ : PointTrans B B') where
  /-- The transformation of functors on the points over a chain. -/
  app {r : ℕ} (x : Fin (r + 1) →o P) : Φ.functor x ⟶ Ψ.functor x
  /-- It is compatible with restriction along a map of chains. -/
  restrict_comm {r q : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1))
    (e : CollagePoint (B.restrict x)) :
    (restrictChain B' x t).map ((app x).app e) ≫ (Ψ.restrictIso x t).hom.app e =
      (Φ.restrictIso x t).hom.app e ≫ (app (x.comp t)).app ((restrictChain B x t).obj e)

/-- The maps of points between two collages form a category. -/
instance : Category (PointTrans B B') where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, fun _ _ _ => by simp⟩
  comp α β := ⟨fun x => α.app x ≫ β.app x, fun x t e => by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Category.assoc, β.restrict_comm,
      reassoc_of% (α.restrict_comm x t e)]⟩
  id_comp _ := Hom.ext (by funext r x; exact Category.id_comp _)
  comp_id _ := Hom.ext (by funext r x; exact Category.comp_id _)
  assoc _ _ _ := Hom.ext (by funext r x; exact Category.assoc _ _ _)

/-- Isomorphisms of functors that are compatible with restriction form an isomorphism of maps of
points. -/
def isoMk {Φ Ψ : PointTrans B B'}
    (α : ∀ {r : ℕ} (x : Fin (r + 1) →o P), Φ.functor x ≅ Ψ.functor x)
    (h : ∀ {r q : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1))
      (e : CollagePoint (B.restrict x)),
      (restrictChain B' x t).map ((α x).hom.app e) ≫ (Ψ.restrictIso x t).hom.app e =
        (Φ.restrictIso x t).hom.app e ≫
          (α (x.comp t)).hom.app ((restrictChain B x t).obj e)) : Φ ≅ Ψ where
  hom := ⟨fun x => (α x).hom, h⟩
  inv := ⟨fun x => (α x).inv, fun x t e =>
    (Iso.inv_comp_eq ((restrictChain B' x t).mapIso ((α x).app e))).2 (by
      rw [Functor.mapIso_hom, Iso.app_hom, reassoc_of% (h x t e)]
      simp)⟩
  hom_inv_id := Hom.ext (by funext r x; exact (α x).hom_inv_id)
  inv_hom_id := Hom.ext (by funext r x; exact (α x).inv_hom_id)

/-- The map of points of a morphism of collages. -/
def ofCollageHom (G : CollageHom B B') : PointTrans B B' where
  functor x := mapPoints (G.restrict x)
  restrictIso := mapPointsRestrict G
  restrictIso_comp _ _ _ _ := point_hom_ext fun _ _ _ => (Category.comp_id (𝟙 _)).symm

/-- The morphism of maps of points of an icon. -/
def ofIcon {G G' : CollageHom B B'} (η : G ⟶ G') : ofCollageHom G ⟶ ofCollageHom G' where
  app x := mapPointsHom ((CollageHom.restrictFunctor x).map η)
  restrict_comm _ _ _ := point_hom_ext fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

variable (B B') in
/-- The functor that carries a morphism of collages to its map of points. -/
def ofHom : CollageHom B B' ⥤ PointTrans B B' where
  obj := ofCollageHom
  map := ofIcon
  map_id _ := Hom.ext (by funext r x; ext e : 2; exact point_hom_ext fun _ _ _ => rfl)
  map_comp _ _ := Hom.ext (by funext r x; ext e : 2; exact point_hom_ext fun _ _ _ => rfl)

end PointTrans

end ComparisonTheorems.TCPresentation
