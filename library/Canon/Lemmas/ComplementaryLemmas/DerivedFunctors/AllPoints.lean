import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.ProperMaps
import Mathlib.CategoryTheory.Grothendieck

/-!
# The category of points over all objects of a site

A presheaf of categories on a small site has a category of points over all objects of the site: the
Grothendieck construction of its groupoids of points. Subsheaves give full subcategories closed
under targets, and a map from a sheaf all of whose base changes are invertible gives an equivalence.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid.PerfdData

universe u v

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

section Fibre

variable {C : Type u} [Category.{v} C] {c : C} {V : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}}
  (g : V ⋙ typeToCat ⟶ Y)

/-- If a base change is invertible, the fibre has a point. -/
lemma exists_fibre_point (y : Y.obj (op c))
    (h : IsIso (Y.fiberProj (Functor.whiskerRight g Cat.objects) y)) :
    ∃ v : (V ⋙ typeToCat).obj (op c), Nonempty ((g.app (op c)).toFunctor.obj v ≅ y) := by
  let f := Functor.whiskerRight g Cat.objects
  let t := yonedaEquiv (F := Y ⋙ Cat.objects).symm y
  let s := inv (Y.fiberProj f y)
  have h₁ : pullback.fst Y.isosEnds (prod.map f t) ≫ Y.isosEnds ≫ prod.fst =
      pullback.snd _ _ ≫ prod.fst ≫ f := by
    rw [pullback.condition_assoc, prod.map_fst]
  have h₂ : pullback.fst Y.isosEnds (prod.map f t) ≫ Y.isosEnds ≫ prod.snd =
      pullback.snd _ _ ≫ prod.snd ≫ t := by
    rw [pullback.condition_assoc, prod.map_snd]
  have h₃ : s ≫ pullback.snd Y.isosEnds (prod.map f t) ≫ prod.snd = 𝟙 _ := IsIso.inv_hom_id _
  let e : Y.isos.obj (op c) := (s ≫ pullback.fst Y.isosEnds (prod.map f t)).app (op c) (𝟙 c)
  let v : (V ⋙ typeToCat).obj (op c) :=
    (s ≫ pullback.snd Y.isosEnds (prod.map f t) ≫ prod.fst).app (op c) (𝟙 c)
  have h₄ : e.1 = (g.app (op c)).toFunctor.obj v :=
    (congrArg (fun φ : Y.isos ⟶ Y ⋙ Cat.objects => φ.app (op c) e) (prod.lift_fst _ _)).symm.trans
      (congrArg (fun φ => (s ≫ φ).app (op c) (𝟙 c)) h₁)
  have h₅ : e.2.1 = y :=
    ((congrArg (fun φ : Y.isos ⟶ Y ⋙ Cat.objects => φ.app (op c) e)
      (prod.lift_snd _ _)).symm.trans (congrArg (fun φ => (s ≫ φ).app (op c) (𝟙 c)) h₂)).trans <|
        (congrArg (fun φ => (φ ≫ t).app (op c) (𝟙 c)) h₃).trans
          ((yonedaEquiv (F := Y ⋙ Cat.objects)).apply_symm_apply y)
  exact ⟨v, ⟨eqToIso h₄.symm ≪≫ e.2.2 ≪≫ eqToIso h₅⟩⟩

/-- If a base change is invertible, the fibre has at most one point. -/
lemma subsingleton_fibre (y : (points c).obj Y)
    (h : IsIso (Y.fiberProj (Functor.whiskerRight g Cat.objects) y.of)) :
    Subsingleton (Σ w, y ⟶ ((points c).map g).toFunctor.obj w) := by
  have h₁ (z) : fibreSection g y z ≫ Y.fiberProj (Functor.whiskerRight g Cat.objects) y.of = 𝟙 _ :=
    (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_snd _ _)
  exact ⟨fun z z' => fibreSection_injective g y
    ((cancel_mono (Y.fiberProj (Functor.whiskerRight g Cat.objects) y.of)).1
      ((h₁ z).trans (h₁ z').symm))⟩

end Fibre

/-- The groupoid of objects and isomorphisms of a category. -/
def cores : Cat.{v, v} ⥤ Cat.{v, v} where
  obj X := Cat.of (Core X)
  map f := f.toFunctor.core.toCatHom

/-- The category of points of a presheaf of categories over all objects of the site. -/
def allPoints (C : Type v) [SmallCategory C] : (Cᵒᵖ ⥤ Cat.{v, v}) ⥤ Cat.{v, v} :=
  (Functor.whiskeringRight _ _ _).obj cores ⋙ Grothendieck.functor (E := Cat.of Cᵒᵖ) ⋙ Over.forget _

variable {C : Type v} [SmallCategory C] {F : Cᵒᵖ ⥤ Type v}

/-- A point of a sheaf. -/
abbrev pointOf {T : Cᵒᵖ} (x : F.obj T) : (allPoints C).obj (F ⋙ typeToCat) :=
  (⟨T, ⟨⟨x⟩⟩⟩ : Grothendieck ((F ⋙ typeToCat) ⋙ cores))

/-- The arrow between points of a sheaf given by a map of the site. -/
def pointMap {T T' : Cᵒᵖ} {x : F.obj T} {x' : F.obj T'} (f : T ⟶ T') (h : F.map f x = x') :
    pointOf x ⟶ pointOf x' :=
  ⟨f, ⟨Discrete.eqToIso h⟩⟩

/-- The map of the site under an arrow of points. -/
abbrev pointBase {T T' : Cᵒᵖ} {x : F.obj T} {x' : F.obj T'} (f : pointOf x ⟶ pointOf x') : T ⟶ T' :=
  Grothendieck.Hom.base f

/-- The map of the site under an arrow of points takes one point to the other. -/
lemma map_pointBase {T T' : Cᵒᵖ} {x : F.obj T} {x' : F.obj T'} (f : pointOf x ⟶ pointOf x') :
    F.map (pointBase f) x = x' :=
  Discrete.eq_of_hom (Grothendieck.Hom.fiber f).iso.hom

/-- Arrows between points of a sheaf are determined by their map of the site. -/
lemma pointHom_ext {T T' : Cᵒᵖ} {x : F.obj T} {x' : F.obj T'} {f g : pointOf x ⟶ pointOf x'}
    (h : pointBase f = pointBase g) : f = g :=
  Grothendieck.ext _ _ h (((isDiscrete_points T'.unop F).subsingleton _ _).elim _ _)

/-- Maps from a sheaf are faithful on points. -/
lemma faithful_allPoints_map {Y : Cᵒᵖ ⥤ Cat.{v, v}} (g : F ⋙ typeToCat ⟶ Y) :
    ((allPoints C).map g).toFunctor.Faithful where
  map_injective {x y f f'} h := by
    obtain ⟨T, ⟨⟨x⟩⟩⟩ := x
    obtain ⟨T', ⟨⟨y⟩⟩⟩ := y
    exact pointHom_ext (show Grothendieck.Hom.base (((allPoints C).map g).toFunctor.map f) =
      Grothendieck.Hom.base (((allPoints C).map g).toFunctor.map f') from congrArg _ h)

section Subsheaf

variable (U : Subfunctor F)

/-- The points of a subsheaf form a full subcategory. -/
lemma full_allPoints_ι :
    ((allPoints C).map (Functor.whiskerRight U.ι typeToCat)).toFunctor.Full where
  map_surjective {x y} f := by
    obtain ⟨T, ⟨⟨x⟩⟩⟩ := x
    obtain ⟨T', ⟨⟨y⟩⟩⟩ := y
    exact ⟨pointMap (Grothendieck.Hom.base f) (Subtype.ext (map_pointBase f)), pointHom_ext rfl⟩

/-- The points of a subsheaf are those which lie in it. -/
lemma essImage_allPoints_ι {T : Cᵒᵖ} {y : F.obj T} (hy : y ∈ U.obj T) :
    ((allPoints C).map (Functor.whiskerRight U.ι typeToCat)).toFunctor.essImage (pointOf y) :=
  ⟨pointOf (⟨y, hy⟩ : U.obj T), ⟨Iso.refl _⟩⟩

/-- The points of a subsheaf are closed under targets of arrows. -/
lemma essImage_allPoints_ι_of_hom {x : (allPoints C).obj (U.toFunctor ⋙ typeToCat)}
    {y : (allPoints C).obj (F ⋙ typeToCat)}
    (f : ((allPoints C).map (Functor.whiskerRight U.ι typeToCat)).toFunctor.obj x ⟶ y) :
    ((allPoints C).map (Functor.whiskerRight U.ι typeToCat)).toFunctor.essImage y := by
  obtain ⟨T, ⟨⟨x⟩⟩⟩ := x
  obtain ⟨T', ⟨⟨y⟩⟩⟩ := y
  exact essImage_allPoints_ι U (map_pointBase f ▸ U.map (Grothendieck.Hom.base f) x.2)

end Subsheaf

/-- A map from a sheaf all of whose base changes are invertible is an equivalence on points. -/
lemma isEquivalence_allPoints_map {Y : Cᵒᵖ ⥤ Cat.{v, v}} (g : F ⋙ typeToCat ⟶ Y)
    (hg : ∀ (T : C) (t : Y.obj (op T)),
      IsIso (Y.fiberProj (Functor.whiskerRight g Cat.objects) t)) :
    ((allPoints C).map g).toFunctor.IsEquivalence where
  faithful := faithful_allPoints_map g
  full := ⟨fun {x x'} h => by
    obtain ⟨⟨T⟩, ⟨⟨v⟩⟩⟩ := x
    obtain ⟨⟨T'⟩, ⟨⟨v'⟩⟩⟩ := x'
    let b : op T ⟶ op T' := Grothendieck.Hom.base h
    let a : (Y.map b).toFunctor.obj ((g.app (op T)).toFunctor.obj ⟨v⟩) ≅
      (g.app (op T')).toFunctor.obj ⟨v'⟩ := (Grothendieck.Hom.fiber h).iso
    have hs := subsingleton_fibre g (c := T') ⟨(g.app (op T')).toFunctor.obj ⟨v'⟩⟩ (hg _ _)
    have hv : F.map b v = v' := congrArg (fun z => z.1.of.as) (hs.elim
      ⟨⟨⟨F.map b v⟩⟩, ⟨a.symm ≪≫ eqToIso
        (Functor.congr_obj (congrArg Cat.Hom.toFunctor (g.naturality b)) ⟨v⟩).symm⟩⟩
      ⟨⟨⟨v'⟩⟩, 𝟙 _⟩)
    refine ⟨pointMap b hv, Grothendieck.ext _ _ rfl ?_⟩
    exact eq_of_heq (Sigma.mk.inj ((subsingleton_fibre g (c := T') _ (hg _ _)).elim
      ⟨⟨⟨v'⟩⟩, _⟩ ⟨⟨⟨v'⟩⟩, _⟩)).2⟩
  essSurj := ⟨fun y => by
    obtain ⟨⟨T⟩, ⟨y⟩⟩ := y
    obtain ⟨v, ⟨e⟩⟩ := exists_fibre_point g y (hg T y)
    exact ⟨⟨op T, ⟨v⟩⟩, ⟨(Grothendieck.ι (Y ⋙ cores) (op T)).mapIso
      ((Groupoid.isoEquivHom (C := Core (Y.obj (op T))) _ _).symm ⟨e⟩)⟩⟩⟩

end ComplementaryLemmas.DerivedFunctors
