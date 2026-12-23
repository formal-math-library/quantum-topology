import Mathlib.CategoryTheory.Localization.Construction

/-!
# Spans over a functor and their classes

For a functor `F : D ⥤ C` a span over `F` is a pair of maps `bulk ← boundary → F positive`. When
`C` and `D` have weak equivalences, so have spans, componentwise. For a span `Z` whose legs are
weak equivalences the maps in the localization of spans from a span `X` to `Z` are the components
of the homotopy pullback of the mapping spaces
`Map(X.bulk, Z.bulk) → Map(X.boundary, Z.boundary) ← Map(X.positive, Z.positive)`: a map out of
the bulk, a map out of the positive object and a homotopy between their restrictions to the
boundary.

## Main definitions

* `PositivitySpan F`: the category of spans over `F`.
* `PositivitySpan.weakEquivalences F WC WD`, `PositivitySpan.Classes`: the classes of maps of
  spans; `toBulk`, `toPositive`, `restrict`: the two projections and the restriction along a map
  of spans.
-/

universe v v' u u'

open CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A span over a functor `F : D ⥤ C`: objects `bulk` and `boundary` of `C`, an object `positive` of
`D` and two maps `bulk ← boundary → F positive`, that is, an object of the comma category of the
diagonal `C ⥤ C × C` and `𝟭 C × F` (`PositivitySpan.bijective_toComma_obj`).

See more: standard textbooks -/
structure PositivitySpan (F : D ⥤ C) where
  /-- The object on which a theory is given. -/
  bulk : C
  /-- The object over which theories are compared. -/
  boundary : C
  /-- The object on which a positive theory is given. -/
  positive : D
  /-- The leg to the bulk. -/
  incl : boundary ⟶ bulk
  /-- The leg to the image of the positive object. -/
  proj : boundary ⟶ F.obj positive

namespace PositivitySpan

variable {F : D ⥤ C}

/-- A map of spans over `F`: maps of the bulks, of the boundaries and of the positive objects that
commute with both legs, that is, a map of that comma category
(`PositivitySpan.bijective_toComma_map`).

See more: standard textbooks -/
@[ext]
structure Hom (X Y : PositivitySpan F) where
  /-- The component at the bulk. -/
  bulk : X.bulk ⟶ Y.bulk
  /-- The component at the boundary. -/
  boundary : X.boundary ⟶ Y.boundary
  /-- The component at the positive object. -/
  positive : X.positive ⟶ Y.positive
  incl_comm : X.incl ≫ bulk = boundary ≫ Y.incl := by cat_disch
  proj_comm : X.proj ≫ F.map positive = boundary ≫ Y.proj := by cat_disch

attribute [reassoc] Hom.incl_comm Hom.proj_comm

instance : Category (PositivitySpan F) where
  Hom := Hom
  id X := { bulk := 𝟙 _, boundary := 𝟙 _, positive := 𝟙 _ }
  comp f g :=
    { bulk := f.bulk ≫ g.bulk
      boundary := f.boundary ≫ g.boundary
      positive := f.positive ≫ g.positive
      incl_comm := by simp [f.incl_comm_assoc, g.incl_comm]
      proj_comm := by simp [f.proj_comm_assoc, g.proj_comm] }

/-- The bulk, as a functor. -/
def bulkFunctor (F : D ⥤ C) : PositivitySpan F ⥤ C where
  obj X := X.bulk
  map f := Hom.bulk f

/-- The positive object, as a functor. -/
def positiveFunctor (F : D ⥤ C) : PositivitySpan F ⥤ D where
  obj X := X.positive
  map f := Hom.positive f

/-- The maps of spans with all three components weak equivalences. -/
def weakEquivalences (F : D ⥤ C) (WC : MorphismProperty C) (WD : MorphismProperty D) :
    MorphismProperty (PositivitySpan F) :=
  fun _ _ f => WC f.bulk ∧ WC f.boundary ∧ WD f.positive

variable (WC : MorphismProperty C) (WD : MorphismProperty D)

/-- The classes of maps from `X` to `Z`: the maps in the localization of spans at the componentwise
weak equivalences. -/
abbrev Classes (X Z : PositivitySpan F) : Type _ :=
  (weakEquivalences F WC WD).Q.obj X ⟶ (weakEquivalences F WC WD).Q.obj Z

variable {WC WD}

/-- The bulk component of a class. -/
noncomputable def toBulk {X Z : PositivitySpan F} (x : Classes WC WD X Z) :
    WC.Q.obj X.bulk ⟶ WC.Q.obj Z.bulk :=
  (Localization.Construction.lift (bulkFunctor F ⋙ WC.Q)
    (fun _ _ f hf => WC.Q_inverts f.bulk hf.1) :
      (weakEquivalences F WC WD).Localization ⥤ WC.Localization).map x

/-- The positive component of a class. -/
noncomputable def toPositive {X Z : PositivitySpan F} (x : Classes WC WD X Z) :
    WD.Q.obj X.positive ⟶ WD.Q.obj Z.positive :=
  (Localization.Construction.lift (positiveFunctor F ⋙ WD.Q)
    (fun _ _ f hf => WD.Q_inverts f.positive hf.2.2) :
      (weakEquivalences F WC WD).Localization ⥤ WD.Localization).map x

/-- The restriction of a class along a map of spans. -/
noncomputable def restrict {X Y Z : PositivitySpan F} (r : Y ⟶ X) (x : Classes WC WD X Z) :
    Classes WC WD Y Z :=
  (weakEquivalences F WC WD).Q.map r ≫ x

end PositivitySpan
