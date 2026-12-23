import Canon.Lemmas.CategoryTheory.PositivitySpan
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests of spans over a functor

The category of spans over `F` is the comma category of the diagonal and `𝟭 × F`; for sets, a
point of the boundary has images in both ends, and maps of spans commute with both legs. The
weak equivalences see the boundary, and classes of maps have the classes of the components as
projections.
-/

namespace PositivitySpan

universe v v' u u'

open CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : D ⥤ C)

/-- The comma category of the diagonal of `C` and `𝟭 C × F`. -/
abbrev SpanComma : Type _ := Comma ((𝟭 C).prod' (𝟭 C)) ((𝟭 C).prod F)

/-- A span as an object of the comma category. -/
def toSpanComma : PositivitySpan F ⥤ SpanComma F where
  obj X := { left := X.boundary, right := (X.bulk, X.positive), hom := (X.incl, X.proj) }
  map f :=
    { left := f.boundary
      right := (f.bulk, f.positive)
      w := Prod.ext f.incl_comm.symm f.proj_comm.symm }

/-- An object of the comma category as a span. -/
def ofSpanComma : SpanComma F ⥤ PositivitySpan F where
  obj X :=
    { bulk := X.right.1, boundary := X.left, positive := X.right.2,
      incl := X.hom.1, proj := X.hom.2 }
  map f :=
    { bulk := f.right.1, boundary := f.left, positive := f.right.2,
      incl_comm := (congrArg Prod.fst f.w).symm, proj_comm := (congrArg Prod.snd f.w).symm }

/-- Spans over `F` are the objects of the comma category, with its maps. -/
theorem toSpanComma_ofSpanComma :
    toSpanComma F ⋙ ofSpanComma F = 𝟭 _ ∧ ofSpanComma F ⋙ toSpanComma F = 𝟭 _ :=
  ⟨rfl, rfl⟩

/-- Both legs start at the boundary: with an empty bulk or an empty positive object the boundary is
empty. -/
theorem isEmpty_boundary (X : PositivitySpan (𝟭 (Type u))) :
    (IsEmpty X.bulk → IsEmpty X.boundary) ∧ (IsEmpty X.positive → IsEmpty X.boundary) :=
  ⟨fun h => ⟨fun x => h.false (X.incl x)⟩, fun h => ⟨fun x => h.false (X.proj x)⟩⟩

/-- The span `Bool ← Unit → Bool` of the point `true`. -/
def pointSpan : PositivitySpan (𝟭 Type) where
  bulk := Bool
  boundary := Unit
  positive := Bool
  incl := ↾fun _ => true
  proj := ↾fun _ => true

/-- A map of spans is not an arbitrary triple: the two ends move the images of the boundary as the
boundary moves. Here neither end can exchange the two values. -/
theorem pointSpan_hom_fixes (f : Hom pointSpan pointSpan) :
    f.bulk true = true ∧ f.positive true = true :=
  ⟨ConcreteCategory.congr_hom f.incl_comm (), ConcreteCategory.congr_hom f.proj_comm ()⟩

/-- The map that sends both ends to `true` is a map of spans. -/
theorem exists_pointSpan_hom_const :
    ∃ f : Hom pointSpan pointSpan, f.bulk false = true ∧ f.positive false = true :=
  ⟨{ bulk := ↾fun _ => true
     boundary := 𝟙 _
     positive := ↾fun _ => true
     incl_comm := rfl
     proj_comm := rfl }, rfl, rfl⟩

/-- The span of three empty sets. -/
def emptySpan : PositivitySpan (𝟭 Type) where
  bulk := Empty
  boundary := Empty
  positive := Empty
  incl := 𝟙 _
  proj := 𝟙 _

/-- All three components of a map go from the first span to the second: the span of three empty sets
has a map to `pointSpan`, and none comes back. -/
theorem emptySpan_hom :
    Nonempty (Hom emptySpan pointSpan) ∧ IsEmpty (Hom pointSpan emptySpan) :=
  ⟨⟨{ bulk := ↾Empty.elim
      boundary := ↾Empty.elim
      positive := ↾Empty.elim
      incl_comm := by ext x; exact x.elim
      proj_comm := by ext x; exact x.elim }⟩, ⟨fun f => (f.boundary ()).elim⟩⟩

/-- Composition of maps of spans is componentwise. -/
theorem comp_components {X Y Z : PositivitySpan F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.bulk (f ≫ g) = Hom.bulk f ≫ Hom.bulk g ∧
      Hom.boundary (f ≫ g) = Hom.boundary f ≫ Hom.boundary g ∧
      Hom.positive (f ≫ g) = Hom.positive f ≫ Hom.positive g :=
  ⟨rfl, rfl, rfl⟩

/-- The span `Bool ← ∅ → Bool`. -/
def unglued : PositivitySpan (𝟭 Type) where
  bulk := Bool
  boundary := Empty
  positive := Bool
  incl := ↾Empty.elim
  proj := ↾Empty.elim

/-- The boundary counts for weak equivalences: with the bijections as weak equivalences of sets, no
map from `Bool ← ∅ → Bool` to `Bool ← Unit → Bool` is one, whatever it does at the ends, and the
identity is one. -/
theorem weakEquivalences_unglued (f : unglued ⟶ pointSpan) :
    ¬ weakEquivalences (𝟭 Type) (.isomorphisms _) (.isomorphisms _) f ∧
      weakEquivalences (𝟭 Type) (.isomorphisms _) (.isomorphisms _) (𝟙 pointSpan) := by
  refine ⟨fun h => ?_, inferInstanceAs (IsIso (𝟙 Bool)), inferInstanceAs (IsIso (𝟙 Unit)),
    inferInstanceAs (IsIso (𝟙 Bool))⟩
  have : IsIso (Hom.boundary f) := h.2.1
  exact (inv (Hom.boundary f) ()).elim

variable {F} {WC : MorphismProperty C} {WD : MorphismProperty D}

/-- The projections of the class of a map are the classes of its components, and restriction along
a map composes with its components. -/
theorem projections_restrict {X Y Z : PositivitySpan F} (r : Y ⟶ X) (f : X ⟶ Z)
    (x : Classes WC WD X Z) :
    toBulk ((weakEquivalences F WC WD).Q.map f) = WC.Q.map (Hom.bulk f) ∧
      toPositive ((weakEquivalences F WC WD).Q.map f) = WD.Q.map (Hom.positive f) ∧
      toBulk (restrict r x) = WC.Q.map (Hom.bulk r) ≫ toBulk x ∧
      toPositive (restrict r x) = WD.Q.map (Hom.positive r) ≫ toPositive x := by
  have hb {X Y : PositivitySpan F} (f : X ⟶ Y) :
      toBulk ((weakEquivalences F WC WD).Q.map f) = WC.Q.map (Hom.bulk f) := Category.id_comp _
  have hp {X Y : PositivitySpan F} (f : X ⟶ Y) :
      toPositive ((weakEquivalences F WC WD).Q.map f) = WD.Q.map (Hom.positive f) :=
    Category.id_comp _
  exact ⟨hb f, hp f, (Functor.map_comp _ _ _).trans (congrArg (· ≫ _) (hb r)),
    (Functor.map_comp _ _ _).trans (congrArg (· ≫ _) (hp r))⟩
end PositivitySpan
