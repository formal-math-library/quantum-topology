import Canon.Lemmas.DefectTQFT.Gray.Builder.Pseudofunctor

/-!
# The Gray category of `GrayData`

The product pseudofunctors of `DefectTQFT.GrayData` are strictly associative and unital, so they
form a Gray category. For associativity the two bracketings of a threefold product interchange
six factors in two orders, which agree by the exchange law.

## Main definitions

* `DefectTQFT.GrayData.grayCategory`: the Gray category.
-/

universe w v u u₀

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace DefectTQFT

open Pasting

namespace GrayData

variable (G : GrayData.{w, v, u, u₀}) {a b c d : G.Obj} {f f' f'' : G.Hom a b}
  {g g' g'' : G.Hom b c} {h h' h'' : G.Hom c d}

/-- Multiplying by an identity 1-morphism on the left is the identity pseudofunctor. -/
theorem id_comp_eq (a b : G.Obj) :
    (Bicategory.Prod.sectR (G.id a) (G.Hom a b)).toPseudofunctor.comp (G.comp a a b) =
      Pseudofunctor.id (G.Hom a b) := by
  refine pseudofunctor_ext (fun x => G.id_obj x) (fun {x y} X => ?_) (fun {x y X X'} η => ?_)
    (fun x => ?_) (fun {x y z} X Y => ?_)
  · show HEq (G.rmap (𝟙 (G.id a)) x ≫ G.lmap (G.id a) X) X
    rw [G.rmap_id, Strict.id_comp]
    exact G.lmap_id_obj X
  · show HEq (G.rmap₂ (𝟙 (𝟙 (G.id a))) x ▷ G.lmap (G.id a) X ≫
      G.rmap (𝟙 (G.id a)) x ◁ G.lmap₂ (G.id a) η) η
    rw [rmap₂_id, id_whiskerRight, Category.id_comp, whiskerLeft_congr (G.rmap_id (G.id a) x)]
    simp only [id_whiskerLeft, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc]
    exact (conj_eqToHom_heq _ _ _).trans (G.lmap₂_id_obj η)
  · show HEq ((G.rmap₂ (𝟙 (𝟙 (G.id a))) x ▷ G.lmap (G.id a) (𝟙 x) ≫
      G.rmap (𝟙 (G.id a)) x ◁ G.lmap₂ (G.id a) (𝟙 (𝟙 x))) ≫
        eqToHom (by simp [G.rmap_id, G.lmap_id] : _ = 𝟙 _)) (eqToHom (rfl : 𝟙 x = 𝟙 x))
    simp only [rmap₂_id, lmap₂_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    refine eqToHom_heq (G.id_obj x) (G.id_obj x) _ _ ?_
    rw [G.rmap_id, G.lmap_id, Strict.id_comp]
    exact id_heq (G.id_obj x)
  · show HEq ((G.rmap₂ (ρ_ (𝟙 (G.id a))).inv x ▷ G.lmap (G.id a) (X ≫ Y) ≫
        G.rmap (𝟙 (G.id a) ≫ 𝟙 (G.id a)) x ◁ G.lmap₂ (G.id a) (𝟙 (X ≫ Y))) ≫
      (G.mapCompIso (𝟙 (G.id a)) (𝟙 (G.id a)) X Y).hom) (eqToHom (rfl : X ≫ Y = X ≫ Y))
    simp [mapCompIso, Strict.rightUnitor_eqToIso, rmap₂_eqToHom, lmap₂_id, tens_id_left]
    refine (eqToHom_heq (G.id_obj x) (G.id_obj z) _ (rfl : X ≫ Y = X ≫ Y) ?_).trans
      (heq_of_eq (eqToHom_refl _ _))
    rw [G.rmap_id, Strict.id_comp]
    exact G.lmap_id_obj _

/-- Multiplying by an identity 1-morphism on the right is the identity pseudofunctor. -/
theorem comp_id_eq (a b : G.Obj) :
    (Bicategory.Prod.sectL (G.Hom a b) (G.id b)).toPseudofunctor.comp (G.comp a b b) =
      Pseudofunctor.id (G.Hom a b) := by
  refine pseudofunctor_ext (fun x => G.obj_id x) (fun {x y} X => ?_) (fun {x y X X'} η => ?_)
    (fun x => ?_) (fun {x y z} X Y => ?_)
  · show HEq (G.rmap X (G.id b) ≫ G.lmap y (𝟙 (G.id b))) X
    rw [G.lmap_id, Strict.comp_id]
    exact G.rmap_obj_id X
  · show HEq (G.rmap₂ η (G.id b) ▷ G.lmap y (𝟙 (G.id b)) ≫
      G.rmap X' (G.id b) ◁ G.lmap₂ y (𝟙 (𝟙 (G.id b)))) η
    rw [lmap₂_id, whiskerLeft_id, Category.comp_id, whiskerRight_congr _ (G.lmap_id y (G.id b))]
    simp only [whiskerRight_id, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    exact (conj_eqToHom_heq _ _ _).trans (G.rmap₂_obj_id η)
  · show HEq ((G.rmap₂ (𝟙 (𝟙 x)) (G.id b) ▷ G.lmap x (𝟙 (G.id b)) ≫
      G.rmap (𝟙 x) (G.id b) ◁ G.lmap₂ x (𝟙 (𝟙 (G.id b)))) ≫
        eqToHom (by simp [G.rmap_id, G.lmap_id] : _ = 𝟙 _)) (eqToHom (rfl : 𝟙 x = 𝟙 x))
    simp only [rmap₂_id, lmap₂_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    refine eqToHom_heq (G.obj_id x) (G.obj_id x) _ _ ?_
    rw [G.rmap_id, G.lmap_id, Strict.id_comp]
    exact id_heq (G.obj_id x)
  · show HEq ((G.rmap₂ (𝟙 (X ≫ Y)) (G.id b) ▷ G.lmap z (𝟙 (G.id b)) ≫
        G.rmap (X ≫ Y) (G.id b) ◁ G.lmap₂ z (λ_ (𝟙 (G.id b))).inv) ≫
      (G.mapCompIso X Y (𝟙 (G.id b)) (𝟙 (G.id b))).hom) (eqToHom (rfl : X ≫ Y = X ≫ Y))
    simp [mapCompIso, Strict.leftUnitor_eqToIso, lmap₂_eqToHom, rmap₂_id, tens_id_right]
    refine (eqToHom_heq (G.obj_id x) (G.obj_id z) _ (rfl : X ≫ Y = X ≫ Y) ?_).trans
      (heq_of_eq (eqToHom_refl _ _))
    rw [G.lmap_id, Strict.comp_id]
    exact G.rmap_obj_id _

/-- Both bracketings of a threefold product act on 3-morphisms by their product in a row. -/
theorem map₂_assoc {X X' : f ⟶ f'} {Y Y' : g ⟶ g'} {Z Z' : h ⟶ h'} (η : X ⟶ X') (θ : Y ⟶ Y')
    (κ : Z ⟶ Z') :
    HEq (G.rmap₂ (G.rmap₂ η g ▷ G.lmap f' Y ≫ G.rmap X' g ◁ G.lmap₂ f' θ) h ▷
          G.lmap (G.obj f' g') Z ≫
        G.rmap (G.rmap X' g ≫ G.lmap f' Y') h ◁ G.lmap₂ (G.obj f' g') κ)
      (G.rmap₂ η (G.obj g h) ▷ G.lmap f' (G.rmap Y h ≫ G.lmap g' Z) ≫
        G.rmap X' (G.obj g h) ◁
          G.lmap₂ f' (G.rmap₂ θ h ▷ G.lmap g' Z ≫ G.rmap Y' h ◁ G.lmap₂ g' κ)) := by
  have hl : G.rmap₂ (G.rmap₂ η g ▷ G.lmap f' Y ≫ G.rmap X' g ◁ G.lmap₂ f' θ) h ▷
          G.lmap (G.obj f' g') Z ≫
        G.rmap (G.rmap X' g ≫ G.lmap f' Y') h ◁ G.lmap₂ (G.obj f' g') κ =
      eqToHom (by simp [G.rmap_comp]) ≫ triple (G.rmap₂ (G.rmap₂ η g) h)
        (G.rmap₂ (G.lmap₂ f' θ) h) (G.lmap₂ (G.obj f' g') κ) ≫ eqToHom (by simp [G.rmap_comp]) := by
    rw [whiskerLeft_congr (G.rmap_comp (G.rmap X' g) (G.lmap f' Y') h)]
    simp [triple, rmap₂_comp, rmap₂_whiskerLeft, rmap₂_whiskerRight, Strict.associator_eqToIso]
  have hr : G.rmap₂ η (G.obj g h) ▷ G.lmap f' (G.rmap Y h ≫ G.lmap g' Z) ≫
        G.rmap X' (G.obj g h) ◁
          G.lmap₂ f' (G.rmap₂ θ h ▷ G.lmap g' Z ≫ G.rmap Y' h ◁ G.lmap₂ g' κ) =
      eqToHom (by simp [G.lmap_comp]) ≫ triple (G.rmap₂ η (G.obj g h))
        (G.lmap₂ f' (G.rmap₂ θ h)) (G.lmap₂ f' (G.lmap₂ g' κ)) ≫
          eqToHom (by simp [G.lmap_comp]) := by
    rw [whiskerRight_congr _ (G.lmap_comp f' (G.rmap Y h) (G.lmap g' Z))]
    simp [triple, lmap₂_comp, lmap₂_whiskerLeft, lmap₂_whiskerRight, Strict.associator_eqToIso]
  rw [hl, hr]
  refine (conj_eqToHom_heq _ _ _).trans (HEq.trans ?_ (conj_eqToHom_heq _ _ _).symm)
  exact triple_heq (G.obj_assoc ..) (G.obj_assoc ..) (G.obj_assoc ..) (G.obj_assoc ..)
    (G.rmap_rmap ..) (G.rmap_rmap ..) (G.rmap_lmap ..) (G.rmap_lmap ..) (G.lmap_lmap ..)
    (G.lmap_lmap ..) (G.rmap₂_rmap₂ ..) (G.rmap₂_lmap₂ ..) (G.lmap₂_lmap₂ ..)

/-- The unit cells of the two bracketings of a threefold product are equal. -/
theorem mapId_assoc (f : G.Hom a b) (g : G.Hom b c) (h : G.Hom c d) :
    HEq ((G.rmap₂ ((G.comp a b c).mapId (f, g)).hom h ▷ G.lmap (G.obj f g) (𝟙 h) ≫
          G.rmap (𝟙 (G.obj f g)) h ◁ G.lmap₂ (G.obj f g) (𝟙 (𝟙 h))) ≫
        ((G.comp a c d).mapId (G.obj f g, h)).hom)
      ((((G.rmap₂ (𝟙 (𝟙 f)) (G.obj g h)) ▷ G.lmap f (G.rmap (𝟙 g) h ≫ G.lmap g (𝟙 h)) ≫
          G.rmap (𝟙 f) (G.obj g h) ◁
            G.lmap₂ f (G.rmap₂ (𝟙 (𝟙 g)) h ▷ G.lmap g (𝟙 h) ≫
              G.rmap (𝟙 g) h ◁ G.lmap₂ g (𝟙 (𝟙 h)))) ≫
        (G.rmap₂ (𝟙 (𝟙 f)) (G.obj g h) ▷ G.lmap f (G.rmap (𝟙 g) h ≫ G.lmap g (𝟙 h)) ≫
            G.rmap (𝟙 f) (G.obj g h) ◁ G.lmap₂ f ((G.comp b c d).mapId (g, h)).hom) ≫
          ((G.comp a b d).mapId (f, G.obj g h)).hom)) := by
  simp [comp, rmap₂_eqToHom, lmap₂_eqToHom, rmap₂_id, lmap₂_id]
  erw [Category.comp_id, eqToHom_trans]
  refine eqToHom_heq (G.obj_assoc ..) (G.obj_assoc ..) _ _ ?_
  simp only [rmap_id, lmap_id, rmap_comp, lmap_comp, Strict.id_comp]
  exact id_heq (G.obj_assoc ..)

/-- The composition cells of the two bracketings of a threefold product are equal: the two orders
of three interchanges agree. -/
theorem mapComp_assoc (X : f ⟶ f') (X' : f' ⟶ f'') (Y : g ⟶ g') (Y' : g' ⟶ g'') (Z : h ⟶ h')
    (Z' : h' ⟶ h'') :
    HEq ((G.rmap₂ (G.mapCompIso X X' Y Y').hom h ▷ G.lmap (G.obj f'' g'') (Z ≫ Z') ≫
          G.rmap ((G.rmap X g ≫ G.lmap f' Y) ≫ G.rmap X' g' ≫ G.lmap f'' Y') h ◁
            G.lmap₂ (G.obj f'' g'') (𝟙 (Z ≫ Z'))) ≫
        (G.mapCompIso (G.rmap X g ≫ G.lmap f' Y) (G.rmap X' g' ≫ G.lmap f'' Y') Z Z').hom)
      ((G.rmap₂ (𝟙 (X ≫ X')) (G.obj g h) ▷
            G.lmap f'' (G.rmap (Y ≫ Y') h ≫ G.lmap g'' (Z ≫ Z')) ≫
          G.rmap (X ≫ X') (G.obj g h) ◁
            G.lmap₂ f'' (G.rmap₂ (𝟙 (Y ≫ Y')) h ▷ G.lmap g'' (Z ≫ Z') ≫
              G.rmap (Y ≫ Y') h ◁ G.lmap₂ g'' (𝟙 (Z ≫ Z')))) ≫
        (G.rmap₂ (𝟙 (X ≫ X')) (G.obj g h) ▷
              G.lmap f'' (G.rmap (Y ≫ Y') h ≫ G.lmap g'' (Z ≫ Z')) ≫
            G.rmap (X ≫ X') (G.obj g h) ◁ G.lmap₂ f'' (G.mapCompIso Y Y' Z Z').hom) ≫
          (G.mapCompIso X X' (G.rmap Y h ≫ G.lmap g' Z) (G.rmap Y' h' ≫ G.lmap g'' Z')).hom) := by
  have hl : (G.rmap₂ (G.mapCompIso X X' Y Y').hom h ▷ G.lmap (G.obj f'' g'') (Z ≫ Z') ≫
          G.rmap ((G.rmap X g ≫ G.lmap f' Y) ≫ G.rmap X' g' ≫ G.lmap f'' Y') h ◁
            G.lmap₂ (G.obj f'' g'') (𝟙 (Z ≫ Z'))) ≫
        (G.mapCompIso (G.rmap X g ≫ G.lmap f' Y) (G.rmap X' g' ≫ G.lmap f'' Y') Z Z').hom =
      eqToHom (by simp [G.rmap_comp, G.lmap_comp]) ≫
        paste (G.rmap (G.rmap X g) h) (G.lmap (G.obj f'' g'') Z')
          (eqToHom (G.rmap_comp _ _ h).symm ≫ G.rmap₂ (G.tens X' Y).hom h ≫
            eqToHom (G.rmap_comp _ _ h))
          (G.tens (G.lmap f'' Y') Z).hom (G.tens (G.rmap X' g') Z).hom ≫
        eqToHom (by simp [G.rmap_comp]) := by
    simp [mapCompIso, paste, tens_comp_left, rmap₂_comp, rmap₂_eqToHom, rmap₂_whiskerLeft,
      rmap₂_whiskerRight, lmap₂_id, Strict.associator_eqToIso,
      whiskerLeft_congr (G.rmap_comp (G.rmap X g) (G.lmap f' Y) h),
      whiskerRight_congr _ (G.lmap_comp (G.obj f'' g'') Z Z')]
  have hr : (G.rmap₂ (𝟙 (X ≫ X')) (G.obj g h) ▷
            G.lmap f'' (G.rmap (Y ≫ Y') h ≫ G.lmap g'' (Z ≫ Z')) ≫
          G.rmap (X ≫ X') (G.obj g h) ◁
            G.lmap₂ f'' (G.rmap₂ (𝟙 (Y ≫ Y')) h ▷ G.lmap g'' (Z ≫ Z') ≫
              G.rmap (Y ≫ Y') h ◁ G.lmap₂ g'' (𝟙 (Z ≫ Z')))) ≫
        (G.rmap₂ (𝟙 (X ≫ X')) (G.obj g h) ▷
              G.lmap f'' (G.rmap (Y ≫ Y') h ≫ G.lmap g'' (Z ≫ Z')) ≫
            G.rmap (X ≫ X') (G.obj g h) ◁ G.lmap₂ f'' (G.mapCompIso Y Y' Z Z').hom) ≫
          (G.mapCompIso X X' (G.rmap Y h ≫ G.lmap g' Z) (G.rmap Y' h' ≫ G.lmap g'' Z')).hom =
      eqToHom (by simp [G.rmap_comp, G.lmap_comp]) ≫
        paste' (G.rmap X (G.obj g h)) (G.lmap f'' (G.lmap g'' Z'))
          (G.tens X' (G.rmap Y h)).hom
          (eqToHom (G.lmap_comp f'' _ _).symm ≫ G.lmap₂ f'' (G.tens Y' Z).hom ≫
            eqToHom (G.lmap_comp f'' _ _))
          (G.tens X' (G.lmap g' Z)).hom ≫
        eqToHom (by simp [G.lmap_comp]) := by
    simp [mapCompIso, paste', tens_comp_right, lmap₂_comp, lmap₂_eqToHom, lmap₂_whiskerLeft,
      lmap₂_whiskerRight, rmap₂_id, lmap₂_id, Strict.associator_eqToIso,
      whiskerLeft_congr (G.rmap_comp X X' (G.obj g h)),
      whiskerRight_congr _ (G.lmap_comp f'' (G.rmap Y' h') (G.lmap g'' Z'))]
  rw [hl, hr, ← paste_eq_paste']
  refine (conj_eqToHom_heq _ _ _).trans (HEq.trans ?_ (conj_eqToHom_heq _ _ _).symm)
  exact paste_heq (G.obj_assoc ..) (G.obj_assoc ..) (G.obj_assoc ..) (G.obj_assoc ..)
    (G.obj_assoc ..) (G.obj_assoc ..) (G.obj_assoc ..) (G.obj_assoc ..) (G.obj_assoc ..)
    (G.obj_assoc ..) (G.rmap_rmap ..) (G.rmap_rmap ..) (G.rmap_lmap ..) (G.rmap_lmap ..)
    (G.lmap_lmap ..) (G.lmap_lmap ..) (G.rmap_lmap ..) (G.rmap_rmap ..) (G.lmap_lmap ..)
    (G.rmap_lmap ..) (G.lmap_lmap ..) (G.rmap_rmap ..)
    ((conj_eqToHom_heq _ _ _).trans (G.tens_rmap_right ..))
    ((G.tens_lmap_left ..).trans (conj_eqToHom_heq _ _ _).symm) (G.tens_rmap_left ..)

/-- The two bracketings of a threefold product are equal pseudofunctors. -/
theorem assoc_eq (a b c d : G.Obj) :
    ((G.comp a b c).prod (Pseudofunctor.id (G.Hom c d))).comp (G.comp a c d) =
      (Bicategory.Prod.reassoc (G.Hom a b) (G.Hom b c) (G.Hom c d)).toPseudofunctor.comp
        (((Pseudofunctor.id (G.Hom a b)).prod (G.comp b c d)).comp (G.comp a b d)) := by
  refine pseudofunctor_ext (fun x => G.obj_assoc x.1.1 x.1.2 x.2) (fun {x y} P => ?_)
    (fun {x y P Q} η => ?_) (fun x => ?_) (fun {x y z} P Q => ?_)
  · show HEq (G.rmap (G.rmap P.1.1 x.1.2 ≫ G.lmap y.1.1 P.1.2) x.2 ≫
        G.lmap (G.obj y.1.1 y.1.2) P.2)
      (G.rmap P.1.1 (G.obj x.1.2 x.2) ≫ G.lmap y.1.1 (G.rmap P.1.2 x.2 ≫ G.lmap y.1.2 P.2))
    rw [G.rmap_comp, G.lmap_comp, Strict.assoc]
    exact comp_heq (G.obj_assoc ..) (G.obj_assoc ..) (G.obj_assoc ..) (G.rmap_rmap ..)
      (comp_heq (G.obj_assoc ..) (G.obj_assoc ..) (G.obj_assoc ..) (G.rmap_lmap ..)
        (G.lmap_lmap ..))
  · exact G.map₂_assoc η.1.1 η.1.2 η.2
  · exact G.mapId_assoc x.1.1 x.1.2 x.2
  · exact G.mapComp_assoc P.1.1 Q.1.1 P.1.2 Q.1.2 P.2 Q.2

/-- The Gray category of `GrayData`. -/
def grayCategory : GrayCategory.{w, v, u, u₀} where
  Obj := G.Obj
  Hom := G.Hom
  id := G.id
  comp := G.comp
  comp_isCubical := G.comp_isCubical
  id_comp := G.id_comp_eq
  comp_id := G.comp_id_eq
  assoc := G.assoc_eq

end GrayData

end DefectTQFT
