import Canon.CobordismLurie.FirstHoCat
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# The category of classes of arrows and the homotopy category

For a Segal space the category of objects and path components of arrows is the homotopy category
by generators and relations; for the nerve of a category it is that category, composed in the
same order.

## Main results

* `CobordismLurie.FirstHoCat.toHoCat`: the comparison functor, class to class.
* `CobordismLurie.FirstHoCat.isEquivalence_toHoCat`: for a Segal space it is an equivalence.
* `CobordismLurie.FirstHoCat.nerve_bijective`, `nerve_comp`: the case of the nerve of a category.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLurie.FirstHoCat

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 1)} {h : IsSegalSpace Y.zeroSlice}

/-- The class in the homotopy category of a path component of arrows. -/
noncomputable def classMap {a b : FirstHoCat Y h} (u : a.Hom b) :
    hoCat.mk a.obj ⟶ hoCat.mk b.obj :=
  SSet.π₀.lift (X := mapSpace Y.zeroSlice (Y.objZero a.obj) (Y.objZero b.obj))
    (fun c => hoCat.homMk (x := a.obj) (y := b.obj) c)
    (fun _ _ e => hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (SSet.π₀.sound e))) u

/-- The class of the component of an arrow is the class of the arrow. -/
theorem classMap_mk {a b : FirstHoCat Y h} (c : (Y.homSpace a.obj b.obj).Obj) :
    classMap (a := a) (b := b) (SSet.π₀.mk c) = hoCat.homMk c :=
  rfl

/-- The functor to the homotopy category by generators and relations. -/
noncomputable def toHoCat : FirstHoCat Y h ⥤ hoCat Y where
  obj a := hoCat.mk a.obj
  map {a b} u := classMap (a := a) (b := b) u
  map_id a := ((congrArg (classMap (a := a) (b := a)) (id_eq a)).trans
    (classMap_mk (a := a) (b := a) (Y.idHom a.obj))).trans (hoCat.homMk_idHom a.obj)
  map_comp {a b c} u v := by
    obtain ⟨t, h₁, h₂, h₃⟩ := isComposite_comp u v
    rw [← compFirst_app] at h₁
    rw [← compSecond_app] at h₂
    rw [← compComposite_app] at h₃
    let w : (Y.compSpace a.obj b.obj c.obj).Obj := t
    have h₁' : SSet.π₀.mk (X := mapSpace Y.zeroSlice (Y.objZero a.obj) (Y.objZero b.obj))
        (objMap (Y.compFirst a.obj b.obj c.obj) w) = u := h₁
    have h₂' : SSet.π₀.mk (X := mapSpace Y.zeroSlice (Y.objZero b.obj) (Y.objZero c.obj))
        (objMap (Y.compSecond a.obj b.obj c.obj) w) = v := h₂
    have h₃' : SSet.π₀.mk (X := mapSpace Y.zeroSlice (Y.objZero a.obj) (Y.objZero c.obj))
        (objMap (Y.compComposite a.obj b.obj c.obj) w) = u ≫ v := h₃
    rw [← h₃', ← h₁', ← h₂', classMap_mk, classMap_mk, classMap_mk]
    exact (hoCat.homMk_comp w).symm

/-- Every morphism of the homotopy category is the image of a class. -/
theorem full_toHoCat : (toHoCat (Y := Y) (h := h)).Full where
  map_surjective {a b} f := by
    obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq h (x := a.obj) (y := b.obj) f
    exact ⟨SSet.π₀.mk c, hc⟩

/-- For a Segal space the category of objects and path components of arrows is the homotopy
category. -/
theorem isEquivalence_toHoCat {Y : NUpleSimplicialSpace.{u} 1} {h : IsSegalSpace Y.zeroSlice} :
    (toHoCat (Y := Y) (h := h)).IsEquivalence where
  faithful := ⟨fun {a b} u v e => by
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective v
    exact hoCat.π₀_mk_eq_of_homMk_eq h (x := a.obj) (y := b.obj) e⟩
  full := full_toHoCat
  essSurj := ⟨fun p => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩

section Nerve

variable {C : Type u} [Category.{u} C]
  {h : IsSegalSpace (discreteSpace.obj (nerve C)).zeroSlice}

/-- The object of an object of a category. -/
noncomputable abbrev ofObj (h : IsSegalSpace (discreteSpace.obj (nerve C)).zeroSlice) (x : C) :
    FirstHoCat (discreteSpace.obj (nerve C)) h :=
  ⟨nerveEquiv.symm x⟩

/-- The class of a morphism of a category in its nerve. -/
noncomputable def ofHom (h : IsSegalSpace (discreteSpace.obj (nerve C)).zeroSlice) {x y : C}
    (f : x ⟶ y) : ofObj h x ⟶ ofObj h y :=
  SSet.π₀.mk ((discreteSpace.nerveHomEquiv x y).symm f)

/-- The image of the class of a morphism in the category is the morphism. -/
theorem ofNerve_map_ofHom {x y : C} (f : x ⟶ y) :
    (hoCat.ofNerve C).map (toHoCat.map (ofHom h f)) = f :=
  (hoCat.ofNerve_map_homMk _).trans (Equiv.apply_symm_apply _ _)

/-- The morphisms between two objects of the nerve are those of the category. -/
theorem nerve_bijective (x y : C) : Function.Bijective (ofHom h (x := x) (y := y)) := by
  refine ⟨fun f g e => ?_, fun u => ?_⟩
  · rw [← ofNerve_map_ofHom (h := h) f, e, ofNerve_map_ofHom]
  · obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective u
    exact ⟨discreteSpace.nerveHomEquiv x y c, congrArg SSet.π₀.mk (Equiv.symm_apply_apply _ _)⟩

/-- The classes of morphisms compose as the morphisms do, in the same order. -/
theorem nerve_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    ofHom h (f ≫ g) = ofHom h f ≫ ofHom h g := by
  obtain ⟨k, hk⟩ := (nerve_bijective (h := h) x z).2 (ofHom h f ≫ ofHom h g)
  have e := congrArg (fun m => (hoCat.ofNerve C).map (toHoCat.map m)) hk
  simp only [Functor.map_comp, ofNerve_map_ofHom] at e
  subst e
  exact hk

/-- The class of an identity is the identity. -/
theorem nerve_id (x : C) : ofHom h (𝟙 x) = 𝟙 (ofObj h x) := by
  obtain ⟨k, hk⟩ := (nerve_bijective (h := h) x x).2 (𝟙 (ofObj h x))
  have e := congrArg (fun m => (hoCat.ofNerve C).map (toHoCat.map m)) hk
  simp only [ofNerve_map_ofHom] at e
  have e' : k = 𝟙 x :=
    e.trans ((congrArg _ (toHoCat.map_id (ofObj h x))).trans ((hoCat.ofNerve C).map_id _))
  subst e'
  exact hk

end Nerve

end CobordismLurie.FirstHoCat
