import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct
import Canon.HigherCat.ZeroTruncated
import Canon.CategoryTheory.InfinityOne.Spaces
import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Algebras with several objects

Let `V` be a simplicial set over the nerve of `Δᵒᵖ`. An algebra in `V` with the objects `S` is a map
to `V` from the nerve of the category of tuples in `S`. The file defines these algebras, their
objects of morphisms and their suspensions, composition with an edge on mapping spaces, and category
objects among simplicial objects.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

/-- The simplicial set whose `n`-simplices are the `(n + 1)`-tuples of elements of `S`, on which
maps of simplices act by reindexing. -/
def objectTuples (S : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → S
  map f := ↾fun σ => σ ∘ f.unop.toOrderHom

/-- The nerve of the category of tuples in `S`: its objects are an object `[n]` of `Δᵒᵖ` with an
`(n + 1)`-tuple of elements of `S`. -/
abbrev deltaOpOver (S : Type u) : SSet.{u} := nerve (objectTuples S).Elements

/-- The projection to the nerve of `Δᵒᵖ`, which forgets the tuples. -/
def deltaOpOver.proj (S : Type u) : deltaOpOver S ⟶ deltaOpNerve.{u} where
  app _ := ↾fun x => ULift.up (x ⋙ CategoryOfElements.π _)

/-- The object given by an `(n + 1)`-tuple. -/
abbrev deltaOpOver.vertex {S : Type u} (n : ℕ) (σ : Fin (n + 1) → S) : (deltaOpOver S) _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨op ⦋n⦌, σ⟩

/-- The arrow from `(x, y, z)` to `(x, z)` that leaves out the middle element. -/
def deltaOpOver.compositionEdge {S : Type u} (x y z : S) : (deltaOpOver S) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := ⟨op ⦋2⦌, ![x, y, z]⟩) (X₁ := ⟨op ⦋1⦌, ![x, z]⟩)
    ⟨(SimplexCategory.δ 1).op, by funext i; fin_cases i <;> rfl⟩

/-- The algebras in `V` with the objects `S`: maps to `V` over the nerve of `Δᵒᵖ` that send arrows
over inert ones to cocartesian edges. -/
def categoricalAlgebras {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    (relativeFunctorSpace (deltaOpOver.proj S) p).Subcomplex :=
  edgePreservingFunctors _ p (fun e => IsInertDeltaOpEdge ((deltaOpOver.proj S).app _ e))
    (IsCocartesianEdge p)

/-- An algebra in `V` with the objects `S`. -/
abbrev CategoricalAlgebra {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) : Type u :=
  (categoricalAlgebras p S : SSet.{u}) _⦋0⦌

namespace CategoricalAlgebra

variable {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u} (C : CategoricalAlgebra p S)

/-- The map to `V` that is the algebra. -/
def functor : deltaOpOver S ⟶ V := relativeFunctorSpace.toHom C.1

/-- The morphisms from `x` to `y`, an object of `V`: the value at the pair `(x, y)`. -/
def mor (x y : S) : V _⦋0⦌ := C.functor.app _ (deltaOpOver.vertex 1 ![x, y])

/-- The value at the arrow from `(x, y, z)` to `(x, z)`. -/
def composition (x y z : S) : V _⦋1⦌ := C.functor.app _ (deltaOpOver.compositionEdge x y z)

end CategoricalAlgebra

/-- The functor that reverses the order of simplices and of tuples. -/
def deltaOpOver.revFunctor (S : Type u) :
    (objectTuples S).Elements ⥤ (objectTuples S).Elements where
  obj x := ⟨x.1, x.2 ∘ Fin.rev⟩
  map {x y} f := ⟨(SimplexCategory.rev.map f.1.unop).op, by
    funext i; exact (congrArg x.2 (Fin.rev_rev _)).trans (congrFun f.2 (Fin.rev i))⟩
  map_id _ := CategoryOfElements.ext _ _ _ (by
    simp only [SimplexCategory.rev_obj, CategoryOfElements.id_val, unop_id,
      CategoryTheory.Functor.map_id, op_id, op_unop]; rfl)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (by
    simp only [SimplexCategory.rev_obj, CategoryOfElements.comp_val, unop_comp, Functor.map_comp,
      op_comp, op_unop]; rfl)

/-- The algebra read on reversed tuples. -/
def CategoricalAlgebra.opFunctor {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (C : CategoricalAlgebra p S) : deltaOpOver S ⟶ V :=
  nerveMap (deltaOpOver.revFunctor S) ≫ C.functor

/-- The object `unit` from each of `0` and `1` to itself, `A` from `0` to `1` and `initial` from `1`
to `0`. -/
def suspensionMor {V : SSet.{u}} (unit initial A : V _⦋0⦌) (i j : Fin 2) : V _⦋0⦌ :=
  if i = j then unit else if i = 0 then A else initial

/-- The object `[1]` of `Δᵒᵖ`. -/
abbrev deltaOpNerve.vertexOne : deltaOpNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋1⦌))

/-- The arrow from `[0]` to `[1]` in `Δᵒᵖ` that is given by the degeneracy. -/
abbrev deltaOpNerve.unitEdge : deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.σ (0 : Fin 1)).op)

/-- The object `unit` of `V` is the target of a cocartesian edge over the arrow from `[0]` to `[1]`.
-/
def IsTensorUnitOverDeltaOp {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (unit : V _⦋0⦌) : Prop :=
  ∃ e : V _⦋1⦌, IsCocartesianEdge p e ∧ V.δ 0 e = unit ∧ p.app _ e = deltaOpNerve.unitEdge

/-- The object `initial` of `V` is an initial object of the fibre over `[1]`. -/
def IsInitialInFibre {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (initial : V _⦋0⦌) : Prop :=
  ∃ i : (fiber p deltaOpNerve.vertexOne) _⦋0⦌,
    (pullback.fst p (const deltaOpNerve.vertexOne)).app _ i = initial ∧
      IsHomInitial (fiber p deltaOpNerve.vertexOne) i

/-- The algebra `C` with two objects is a suspension of `A`, for a tensor unit `unit` and an initial
object `initial`: its objects of morphisms are isomorphic to those of `suspensionMor`. -/
def CategoricalAlgebra.IsSuspension {V : SSet.{u}} [V.Quasicategory] {p : V ⟶ deltaOpNerve.{u}}
    (unit initial A : V _⦋0⦌) (C : CategoricalAlgebra p (ULift.{u} (Fin 2))) : Prop :=
  IsTensorUnitOverDeltaOp p unit ∧ IsInitialInFibre p initial ∧
    ∀ i j : Fin 2, IsIsomorphic (C.mor ⟨i⟩ ⟨j⟩) (suspensionMor unit initial A i j)

/-- The largest subcomplex of the simplicial set of arrows of `X` all of whose vertices are edges
with a terminal source. -/
def pointedObjectsOfArrows (X : SSet.{u}) : ((ihom Δ[1]).obj X).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsHomTerminal X (X.δ 1 (edgeOfArrowVertex v))

/-- The edge `f` as a point of the simplicial set of arrows. -/
def Edge.arrow {X : SSet.{u}} {a b : X _⦋0⦌} (f : Edge a b) : Δ[0] ⟶ (ihom Δ[1]).obj X :=
  MonoidalClosed.curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm f.edge)

/-- The restriction of maps from `Δ[2]` to the face opposite to the vertex `i`. -/
def twoSimplexEdge (X : SSet.{u}) (i : Fin 3) : (ihom Δ[2]).obj X ⟶ (ihom Δ[1]).obj X :=
  (MonoidalClosed.pre (stdSimplex.δ i)).app X

/-- The map `φ` is composition with the edge `f` from `b` to `c`: some map to the simplicial set of
triangles of `X` sends an arrow from `a` to `b` to a triangle with this arrow as its first edge, `f`
as its second one and the image under `φ` as their composite. -/
def homSpace.IsPostcomposition {X : SSet.{u}} {a b c : X _⦋0⦌} (f : Edge b c)
    (φ : homSpace X a b ⟶ homSpace X a c) : Prop :=
  ∃ σ : homSpace X a b ⟶ (ihom Δ[2]).obj X, σ ≫ twoSimplexEdge X 2 = pullback.fst _ _ ∧
    σ ≫ twoSimplexEdge X 0 = stdSimplex.isTerminalObj₀.from _ ≫ f.arrow ∧
      σ ≫ twoSimplexEdge X 1 = φ ≫ pullback.fst _ _

/-- The map `φ` is composition with the edge `f` from `a` to `b`: some map to the simplicial set of
triangles of `X` sends an arrow from `b` to `c` to a triangle with `f` as its first edge, this arrow
as its second one and the image under `φ` as their composite. -/
def homSpace.IsPrecomposition {X : SSet.{u}} {a b c : X _⦋0⦌} (f : Edge a b)
    (φ : homSpace X b c ⟶ homSpace X a c) : Prop :=
  ∃ σ : homSpace X b c ⟶ (ihom Δ[2]).obj X,
    σ ≫ twoSimplexEdge X 2 = stdSimplex.isTerminalObj₀.from _ ≫ f.arrow ∧
      σ ≫ twoSimplexEdge X 0 = pullback.fst _ _ ∧ σ ≫ twoSimplexEdge X 1 = φ ≫ pullback.fst _ _

/-- The map `f` has an inverse up to simplicial homotopies from the composites to the identities. -/
def IsHomotopyEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (Homotopy (f ≫ g) (𝟙 _)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 _))

end SSet

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

/-- The simplicial objects `X` such that for every object `T` the simplicial set of maps from `T` to
`X` satisfies the strict Segal condition. -/
def isCategoryObject : ObjectProperty (SimplicialObject C) := fun X =>
  ∀ T : C, SSet.IsStrictSegal (X ⋙ coyoneda.obj (op T))

/-- The category objects whose object of vertices has the property `W`. -/
def isCategoryObjectWith (W : ObjectProperty C) : ObjectProperty (SimplicialObject C) := fun X =>
  isCategoryObject X ∧ W (X _⦋0⦌)

end CategoryTheory.SimplicialObject
