/-
The category glued from the values of a diagram of presentable linear categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Total
import Canon.Bridge.Proofs.FactorizationHomology.Products.Tests

/-!
# Gluing the values of a diagram

The Grothendieck construction of a diagram of presentable linear categories, with the arrows
whose vertical part is invertible inverted, is a category on which tested functors are cocones.

* `FactorizationHomology.Bridge.Glued F`, `glue F j`: the category and the values in it.
* `FactorizationHomology.Bridge.glueTests F`: the values as tests.
-/

open CategoryTheory Limits Bicategory

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]

/-- A presentable linear category as an object of `Pr k`. -/
abbrev toPr (C : PresentableLinearCategory.{w, w, w + 1} k) : Pr.{w, w, w + 1} k :=
  letI := C.isLocallyPresentable
  { carrier := C.carrier }

/-- An object of `Pr k` as a presentable linear category. -/
abbrev ofPr (C : Pr.{w, w, w + 1} k) : PresentableLinearCategory.{w, w, w + 1} k :=
  { carrier := C.carrier }

variable (F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k)

/-- The arrows of the Grothendieck construction with invertible vertical part. -/
def invertedArrows : MorphismProperty (Fibres F) := fun _ _ a => IsIso a.fiber

/-- The category glued from the values of a diagram. -/
abbrev Glued : Type (w + 1) :=
  (invertedArrows F).Localization

/-- The value at an index inside the Grothendieck construction. -/
def fibreIncl (j : J) : (F.obj ⟨j⟩).carrier ⥤ Fibres F where
  obj x := point j x
  map u := vert u
  map_id x := vert_id x
  map_comp u v := vert_comp u v

/-- The value at an index inside the glued category. -/
def glue (j : J) : (F.obj ⟨j⟩).carrier ⥤ Glued F :=
  fibreIncl F j ⋙ (invertedArrows F).Q

/-- The values, as tests on the glued category. -/
def glueTests : Tests k (Glued F) :=
  Set.range fun j => ⟨toPr (F.obj ⟨j⟩), glue F j⟩

variable {F}

/-- An arrow is the arrow of its base followed by its vertical part. -/
theorem arrow_eq_comp_vert {i j : J} (f : i ⟶ j) {x : (F.obj ⟨i⟩).carrier}
    {y : (F.obj ⟨j⟩).carrier} (u : (push F f).obj x ⟶ y) :
    arrow f u = arrow f (𝟙 _) ≫ vert u := by
  rw [arrow_comp_vert, Category.id_comp]

/-- Tested functors on the glued category are cocontinuous linear on each value. -/
theorem isCocontinuousLinear_glue {D : Pr.{w, w, w + 1} k} {H : Glued F ⥤ D.carrier}
    (hH : IsTested (glueTests F) H) (j : J) : Canon.IsCocontinuousLinear k (glue F j ⋙ H) :=
  hH _ ⟨j, rfl⟩

/-- The image of an arrow of the diagram in the glued category. -/
def glueArrow {i j : J} (f : i ⟶ j) (x : (F.obj ⟨i⟩).carrier) :
    (glue F i).obj x ≅ (glue F j).obj ((push F f).obj x) :=
  @asIso _ _ _ _ ((invertedArrows F).Q.map (arrow f (𝟙 ((push F f).obj x))))
    ((invertedArrows F).Q_inverts _ (inferInstanceAs (IsIso (𝟙 ((push F f).obj x)))))

theorem glueArrow_hom {i j : J} (f : i ⟶ j) (x : (F.obj ⟨i⟩).carrier) :
    (glueArrow f x).hom = (invertedArrows F).Q.map (arrow f (𝟙 ((push F f).obj x))) :=
  rfl

theorem glueArrow_natural {i j : J} (f : i ⟶ j) {x x' : (F.obj ⟨i⟩).carrier} (u : x ⟶ x') :
    (glue F i).map u ≫ (glueArrow f x').hom =
      (glueArrow f x).hom ≫ (glue F j).map ((push F f).map u) := by
  rw [glueArrow_hom, glueArrow_hom]
  refine ((invertedArrows F).Q.map_comp _ _).symm.trans
    (Eq.trans (congrArg _ ?_) ((invertedArrows F).Q.map_comp _ _))
  refine (vert_comp_arrow f u _).trans ?_
  rw [Category.comp_id]
  exact arrow_eq_comp_vert f _

theorem glueArrow_id (i : J) (x : (F.obj ⟨i⟩).carrier) :
    (glueArrow (𝟙 i) x).hom ≫ (glue F i).map ((pushId F i).hom.app x) = 𝟙 _ := by
  rw [glueArrow_hom]
  refine ((invertedArrows F).Q.map_comp _ _).symm.trans
    ((congrArg _ ?_).trans ((invertedArrows F).Q.map_id _))
  exact (arrow_eq_comp_vert (𝟙 i) _).symm.trans (arrow_pushId i x)

theorem glueArrow_comp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) (x : (F.obj ⟨i⟩).carrier) :
    (glueArrow (f ≫ g) x).hom ≫ (glue F l).map ((pushComp F f g).hom.app x) =
      (glueArrow f x).hom ≫ (glueArrow g ((push F f).obj x)).hom := by
  rw [glueArrow_hom, glueArrow_hom, glueArrow_hom]
  refine ((invertedArrows F).Q.map_comp _ _).symm.trans
    (Eq.trans (congrArg _ ?_) ((invertedArrows F).Q.map_comp _ _))
  refine (arrow_eq_comp_vert (f ≫ g) _).symm.trans ?_
  refine Eq.trans ?_ (arrow_comp_arrow f g _ _).symm
  simp

/-- A transformation of functors on the glued category from its values on the pieces. -/
theorem natural_of_pieces {E : Type*} [Category E] {G G' : Glued F ⥤ E}
    (app : ∀ (j : J) (x : (F.obj ⟨j⟩).carrier), G.obj ((glue F j).obj x) ⟶
      G'.obj ((glue F j).obj x))
    (hnat : ∀ (j : J) {x y : (F.obj ⟨j⟩).carrier} (u : x ⟶ y),
      G.map ((glue F j).map u) ≫ app j y = app j x ≫ G'.map ((glue F j).map u))
    (harr : ∀ {i j : J} (f : i ⟶ j) (x : (F.obj ⟨i⟩).carrier),
      G.map (glueArrow f x).hom ≫ app j ((push F f).obj x) =
        app i x ≫ G'.map (glueArrow f x).hom) {X Y : Fibres F} (a : X ⟶ Y) :
    G.map ((invertedArrows F).Q.map a) ≫ app Y.base Y.fiber =
      app X.base X.fiber ≫ G'.map ((invertedArrows F).Q.map a) := by
  have ha : (invertedArrows F).Q.map a =
      (glueArrow a.base X.fiber).hom ≫ (glue F Y.base).map a.fiber :=
    (congrArg _ (arrow_eq_comp_vert a.base a.fiber)).trans ((invertedArrows F).Q.map_comp _ _)
  exact (congrArg (· ≫ _) ((congrArg G.map ha).trans (G.map_comp _ _))).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hnat _ a.fiber)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (harr _ _)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((congrArg G'.map ha).trans (G'.map_comp _ _)).symm))))))

end FactorizationHomology.Bridge

end
