import Canon.ClassicalLanglands.GraphNeighbourhood
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Moving tuples of points and their incidence

For a scheme `X` over a base and a set of labels `ι`, the presheaves on schemes over the base of
`ι`-tuples of points, of pairs of a tuple and a point in the formal completion of its graphs, and of
pairs of tuples that are disjoint, with their projections and their functoriality in the labels.
-/

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace ClassicalLanglands

variable {B : Scheme.{u}} (X : Over B) (ι κ : Type v)

/-- A point in the graphs stays in them along a map of test schemes. -/
theorem LiesInGraphs.comp {X S T T' : Scheme.{u}} {ι : Type v} {x : ι → (S ⟶ X)} {g : T ⟶ S}
    {y : T ⟶ X} (h : LiesInGraphs x g y) (a : T' ⟶ T) : LiesInGraphs x (a ≫ g) (a ≫ y) := by
  intro t
  obtain ⟨i, hi⟩ := h (a t)
  exact ⟨i, by simpa using congrArg (fun φ ↦ Spec.map (a.residueFieldMap t) ≫ φ) hi⟩

/-- A point in the graphs stays in them after a change of test scheme. -/
theorem LiesInGraphs.restrict {X S S' : Scheme.{u}} {ι : Type v} {x : ι → (S ⟶ X)} {y : S ⟶ X}
    (h : LiesInGraphs x (𝟙 S) y) (a : S' ⟶ S) :
    LiesInGraphs (fun i ↦ a ≫ x i) (𝟙 S') (a ≫ y) := fun t ↦
  (h.comp a t).imp fun i hi ↦ by simpa using hi

/-- A point off the graphs stays off them after a change of test scheme. -/
theorem LiesOffGraphs.restrict {X S S' : Scheme.{u}} {ι : Type v} {x : ι → (S ⟶ X)} {y : S ⟶ X}
    (h : LiesOffGraphs x (𝟙 S) y) (a : S' ⟶ S) :
    LiesOffGraphs (fun i ↦ a ≫ x i) (𝟙 S') (a ≫ y) := by
  intro t i hi
  set f := a.residueFieldMap t
  have : Flat (Spec.map f) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    algebraize [f.hom]
    exact Module.Flat.of_free
  have : Surjective (Spec.map f) := ⟨fun p ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (Spec.map f)
  refine h (a t) i ((cancel_epi (Spec.map f)).mp ?_)
  simpa [f] using hi

/-- The presheaf `X^ι` of `ι`-tuples of points of `X`. Every `X` over every base and every set of labels
is allowed; the source has a smooth curve over a field and a finite non-empty set.

See more: zhu-intro-affine-grassmannians p.38 -/
def markedPoints : (Over B)ᵒᵖ ⥤ Type (max u v) where
  obj S := ι → (S.unop ⟶ X)
  map a := ↾fun x i ↦ a.unop ≫ x i

variable {X ι} in
/-- The formal completion of the graphs of a tuple of `S`-points of `X` in `X ×_B S`, by its functor of
points: over `T → S` the points of `X` that land, as a set, in the union of the graphs.

See more: zhu-intro-affine-grassmannians p.38 ; gaitsgory-outline-gl2 p.32
Convention: Γ̂_x is given as a subfunctor of the functor of points of X_R over R, by the maps that land in Γ_x as a set; this is for separated X, as a curve is, and the formula is kept for every X and every set of labels. -/
def graphsCompletion {S : Over B} (x : ι → (S ⟶ X)) :
    Subfunctor ((Over.forget S).op ⋙ yoneda.obj X) where
  obj T := {y | LiesInGraphs (fun i ↦ (x i).left) T.unop.hom.left y.left}
  map a y h := by
    have := LiesInGraphs.comp h a.unop.left.left
    rwa [← Over.comp_left, Over.w] at this

/-- The incidence presheaf: a tuple of points and a point in the formal completion of its graphs. Its
fibre over a tuple is the formal neighbourhood of the tuple in `X`.

See more: zhu-intro-affine-grassmannians p.38
Convention: the completions Γ̂_x of all tuples x taken together, as a presheaf over X^ι; the unions Γ_x themselves form none as closed subschemes, as they do not commute with change of R where points collide; over reduced R the points are those of Γ_x; for separated X, as a curve is, but any X and ι are allowed. -/
def markedIncidence : (Over B)ᵒᵖ ⥤ Type (max u v) where
  obj S := {p : (ι → (S.unop ⟶ X)) × (S.unop ⟶ X) //
    p.2 ∈ (graphsCompletion p.1).obj (op (Over.mk (𝟙 S.unop)))}
  map a := ↾fun p ↦ ⟨(fun i ↦ a.unop ≫ p.1.1 i, a.unop ≫ p.1.2),
    LiesInGraphs.restrict p.2 a.unop.left⟩

/-- The presheaf of pairs of tuples in which every point of the second lies off the graphs of
the first: the open locus where the two families are disjoint. Every `X` over every base and all
sets of labels are allowed, as for `markedPoints`.

See more: zhu-intro-affine-grassmannians p.38 -/
def disjointMarkedPoints : (Over B)ᵒᵖ ⥤ Type (max u v) where
  obj S := {p : (ι → (S.unop ⟶ X)) × (κ → (S.unop ⟶ X)) //
    ∀ j, LiesOffGraphs (fun i ↦ (p.1 i).left) (𝟙 S.unop.left) (p.2 j).left}
  map a := ↾fun p ↦ ⟨(fun i ↦ a.unop ≫ p.1.1 i, fun j ↦ a.unop ≫ p.1.2 j),
    fun j ↦ by simpa using (p.2 j).restrict a.unop.left⟩

variable {ι κ}

/-- A tuple of points over the base as an element of `X^ι`. -/
def markedPointsMk {S : (Over B)ᵒᵖ} (x : ι → (S.unop ⟶ X)) : (markedPoints X ι).obj S :=
  x

/-- The projection of the incidence to the tuple. -/
def markedIncidenceProj : markedIncidence X ι ⟶ markedPoints X ι where
  app _ := ↾fun p ↦ markedPointsMk X p.1.1

/-- The inclusion of the disjoint locus of two families in the tuples indexed by their union. -/
def disjointMarkedPointsι : disjointMarkedPoints X ι κ ⟶ markedPoints X (ι ⊕ κ) where
  app _ := ↾fun p ↦ markedPointsMk X (Sum.elim p.1.1 p.1.2)
  naturality _ _ _ := by
    ext p
    funext i
    cases i <;> rfl

/-- The diagonal `X^κ → X^ι` of a map `ι → κ` of labels. -/
def markedPointsDiagonal (φ : ι → κ) : markedPoints X κ ⟶ markedPoints X ι where
  app _ := ↾fun x ↦ x ∘ φ

/-- Along a surjection of labels the incidence pulls back to itself. -/
def markedIncidenceDiagonal (φ : ι → κ) (hφ : Function.Surjective φ) :
    markedIncidence X κ ⟶ markedIncidence X ι where
  app _ := ↾fun p ↦ ⟨(p.1.1 ∘ φ, p.1.2), fun t ↦ by
    obtain ⟨j, hj⟩ := p.2 t
    obtain ⟨i, rfl⟩ := hφ j
    exact ⟨i, hj⟩⟩

end ClassicalLanglands
