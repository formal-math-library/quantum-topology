import Canon.InfinityCat.AdjointableSquare
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Adjointable squares in families of infinity-categories

A coCartesian fibration over the nerve of a category `P` gives each morphism of `P` a functor
between the fibres.  For a commutative square in `P` the two composite functors from the fibre
over the first corner are canonically equivalent: the equivalence is the one that is compatible
with the coCartesian transformations.  The square of fibres is left (right) adjointable when
this equivalence makes it one.

## Main definitions

* `InfinityCat.Transport p f`: a functor associated to the morphism `f`, with its coCartesian
  transformation.
* `InfinityCat.IsLeftAdjointableAlong p top left right bottom`: the square of fibres over the
  square of `P` with these sides is left adjointable.
* `InfinityCat.IsRightAdjointableAlong p top left right bottom`: it is right adjointable.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} (p : X ⟶ nerve P) [InnerFibration p]

/-- The fibre of `p` over an object of `P`, as a quasicategory. -/
noncomputable def fibreQCat (a : P) : SSet.QCat.{max u v} :=
  ⟨(fibre p (nerveEquiv.symm a) : SSet.{max u v}), quasicategory_fibre p _⟩

/-- The total simplicial set of an inner fibration over a nerve, as a quasicategory. -/
noncomputable def totalQCat : SSet.QCat.{max u v} :=
  ⟨X, quasicategory_of_innerFibration p⟩

/-- The inclusion of a fibre. -/
noncomputable def fibreInclusion (a : P) : fibreQCat p a ⟶ totalQCat p :=
  ObjectProperty.homMk (fibre p (nerveEquiv.symm a)).ι

/-- A functor associated to a morphism `f : a ⟶ b` of `P` by a map `p` to the nerve, together
with a transformation exhibiting it: a homotopy over `f` with `p`-coCartesian components, from
the inclusion of the fibre over `a` to the functor followed by the inclusion of the fibre over
`b`.

See more: lurie-htt p.361
Convention: the coCartesian form of HTT 5.2.1.1, over any morphism of a category; the same condition as IsAssociatedFunctor with the transformation kept as data. -/
structure Transport {a b : P} (f : a ⟶ b) where
  /-- The functor between the fibres. -/
  functor : fibreQCat p a ⟶ fibreQCat p b
  /-- The coCartesian transformation. -/
  homotopy : (fibreQCat p a).obj ⊗ Δ[1] ⟶ (totalQCat p).obj
  /-- The transformation is coCartesian over `f`. -/
  isCoCartesian : IsCoCartesianTransformation p (nerve.edgeMk f).edge homotopy
  /-- It starts at the inclusion of the fibre over the source. -/
  ι₀_homotopy : ι₀ ≫ homotopy = (fibreInclusion p a).hom
  /-- It ends at the functor followed by the inclusion of the fibre over the target. -/
  ι₁_homotopy : ι₁ ≫ homotopy = (functor ≫ fibreInclusion p b).hom

variable {p}

/-- The class of the transformation of a transport in the homotopy 2-category. -/
noncomputable def Transport.cell {a b : P} {f : a ⟶ b} (t : Transport p f) :
    fibreInclusion p a ⟶ t.functor ≫ fibreInclusion p b :=
  TwoCells.twoCell t.homotopy t.ι₀_homotopy t.ι₁_homotopy

/-- For transports along the sides of a square of `P`, an invertible transformation between the
two composite functors is compatible if whiskered with the inclusion of the last fibre it carries
the composite coCartesian transformation along one path to that along the other. -/
def IsCompatibleTransformation {i j k l : P} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l}
    {bottom : k ⟶ l} (G : Transport p top) (U : Transport p left) (V : Transport p right)
    (G' : Transport p bottom) (α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor) : Prop :=
  G.cell ≫ Bicategory.whiskerLeft G.functor V.cell ≫
      (Bicategory.associator _ _ _).inv ≫ Bicategory.whiskerRight α.hom (fibreInclusion p l) =
    U.cell ≫ Bicategory.whiskerLeft U.functor G'.cell ≫ (Bicategory.associator _ _ _).inv

variable (p)

/-- For a coCartesian fibration `p` over the nerve of `P` and morphisms `top : i ⟶ j`,
`left : i ⟶ k`, `right : j ⟶ l`, `bottom : k ⟶ l` forming a commutative square, the square of
fibres is *left adjointable*: with functors associated to the four sides and the equivalence
between the composites that is compatible with their coCartesian transformations, the functors
along `top` and `bottom` have left adjoints and the mate is invertible.

See more: lurie-ha p.697 ; lurie-ha p.698 ; lurie-htt p.361
Convention: a diagram of ∞-categories indexed by a category is given by its coCartesian fibration over the nerve, the square commuting by the canonical equivalence; only the functors along top and bottom get adjoints. -/
def IsLeftAdjointableAlong {i j k l : P} (top : i ⟶ j) (left : i ⟶ k) (right : j ⟶ l)
    (bottom : k ⟶ l) : Prop :=
  ∃ (G : Transport p top) (U : Transport p left) (V : Transport p right)
    (G' : Transport p bottom) (α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor),
    IsCompatibleTransformation G U V G' α ∧ IsLeftAdjointable α

/-- For a coCartesian fibration `p` over the nerve of `P` and morphisms `top : i ⟶ j`,
`left : i ⟶ k`, `right : j ⟶ l`, `bottom : k ⟶ l` forming a commutative square, the square of
fibres is *right adjointable*: with functors associated to the four sides and the equivalence
between the composites that is compatible with their coCartesian transformations, the functors
along `top` and `bottom` have right adjoints and the mate of its inverse is invertible.

See more: lurie-ha p.697 ; lurie-ha p.698 ; lurie-htt p.361
Convention: a diagram of ∞-categories indexed by a category is given by its coCartesian fibration over the nerve, the square commuting by the canonical equivalence; only the functors along top and bottom get adjoints. -/
def IsRightAdjointableAlong {i j k l : P} (top : i ⟶ j) (left : i ⟶ k) (right : j ⟶ l)
    (bottom : k ⟶ l) : Prop :=
  ∃ (G : Transport p top) (U : Transport p left) (V : Transport p right)
    (G' : Transport p bottom) (α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor),
    IsCompatibleTransformation G U V G' α ∧ IsRightAdjointable α

end InfinityCat
