/-
Linear monoidal and braided categories read off cells of the fully dualizable part of a symmetric
monoidal 3-category.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor

/-!
# Categories read off the fully dualizable part

Let the fully dualizable part of a symmetric monoidal 3-category `C` contain `Fus`. The
endomorphisms of a 1-morphism of the part form a complex linear monoidal category, the
endomorphisms of the identity of an object a braided one, and a 1-morphism `w` from the unit to
itself has a linear category of morphisms from the identity to `w`, its category of objects.

## Main definitions

* `HigherFusion.IsCentreOf B Φ`: `B` is the Drinfeld centre of `Φ`, up to linear braided
  equivalence.
* `HigherFusion.FusEmbedding.IsObjLift E x x'`, `HigherFusion.FusEmbedding.IsArrowLift E w p`:
  cells of the part over given cells of `C`.
* `HigherFusion.FusEmbedding.IsEndCategory E B f`: `B` is the linear monoidal category of
  endomorphisms of `f`, the algebra object `f^R ∘ f`.
* `HigherFusion.FusEmbedding.IsLoopCategory E x B`: `B` is the linear braided category of
  endomorphisms of the identity of `x`.
* `HigherFusion.FusEmbedding.IsUnderlyingCategory E p B`: `B` is the linear category underlying a
  1-morphism from the unit to itself.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherNotions.EndAlgebra

universe v w

/-- The functor `L` is composition with the 1-morphism `f`, `g ↦ f ∘ g` on the 1-morphisms from `z`:
it is the long side of composition witnesses with short sides `g` and `f`, chosen functorially in
`g`. -/
def IsPostcomposition {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 2)) (z : X.Obj) {a b : X.Obj}
    (f : (X.homSpace a b).Obj) (L : hoCat (X.homSpace z a) ⥤ hoCat (X.homSpace z b)) : Prop :=
  ∃ W : hoCat (X.homSpace z a) ⥤ hoCat (X.compSpace z a b),
    Nonempty (W ⋙ hoCat.map (X.compFirst z a b) ≅ 𝟭 _) ∧
      Nonempty (W ⋙ hoCat.map (X.compSecond z a b) ≅ (Functor.const _).obj (hoCat.mk f)) ∧
        Nonempty (W ⋙ hoCat.map (X.compComposite z a b) ≅ L)

variable (B : Type w) [Category.{v} B] [MonoidalCategory B]

/-- The objects of `B`, up to isomorphism, are the maps from `o` to `R (L o)` for an adjunction
`L ⊣ R`. The unit object is the unit of the adjunction, and `x ⊗ y` is the product of `y` and `x`
that the counit gives. -/
def IsPointMonoid {M : Type*} [Category* M] {N : Type*} [Category* N] {L : M ⥤ N} {R : N ⥤ M}
    (adj : L ⊣ R) (o : M) : Prop :=
  ∃ P : B → (o ⟶ R.obj (L.obj o)), Function.Surjective P ∧
    (∀ x y, P x = P y ↔ Nonempty (x ≅ y)) ∧ P (𝟙_ B) = adj.unit.app o ∧
      ∀ x y, P (x ⊗ y) = P y ≫ R.map (L.map (P x) ≫ adj.counit.app (L.obj o))

/-- `B` is the algebra object `f^R ∘ f` of the homotopy 2-category, read through its points: for
every right adjoint `R` of composition with `f`, that is for the right internal hom, the objects of
`B`, up to isomorphism, are the maps from the identity to `R (f ∘ 1)`. -/
def IsEndAlgebra {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 2)) {a b : X.Obj}
    (f : (X.homSpace a b).Obj) : Prop :=
  ∀ (L : hoCat (X.homSpace a a) ⥤ hoCat (X.homSpace a b))
    (R : hoCat (X.homSpace a b) ⥤ hoCat (X.homSpace a a)) (adj : L ⊣ R),
    IsPostcomposition X a f L → IsPointMonoid B adj (hoCat.mk (X.idHom a))

end FurtherNotions.EndAlgebra

namespace HigherFusion

open TensorCat in
/-- The complex linear braided category `B` is, up to linear braided equivalence, the Drinfeld
centre of the finite tensor category `Φ`.

Convention: an object of the centre has its half-braiding as `X ⊗ U ≅ U ⊗ X`, and the braiding of `X` and `Y` is that of `X` at `Y`, as in `TensorCat.DrinfeldCenter`.

See more: freed-teleman-gapped-boundary-3d p.7
See more: freed-teleman-gapped-boundary-3d p.6 -/
def IsCentreOf (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] (Φ : FinTensorCat.{0, 0, 1} ℂ) : Prop :=
  IsBraidedEquivalent ℂ B (DrinfeldCenter Φ.carrier)

section Models

universe v w

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ C)

/-- The object `x` of `D` lies over the object `x'` of `C`: its image is equivalent to `x'`. -/
def LiesOver (x : (D.obj (1 : ℕ)).Obj) (x' : (C.obj (1 : ℕ)).Obj) : Prop :=
  IsEquivalentObj (C.obj (1 : ℕ)) (objMap (ι.app (1 : ℕ)) x) x'

/-- The 1-morphism `w` of `D` lies over the 1-morphism `p` of `C`: its image is equivalent to `p`
in the space of all 1-morphisms. -/
def ArrowLiesOver {a b : (D.obj (1 : ℕ)).Obj} (w : ((D.obj (1 : ℕ)).homSpace a b).Obj)
    (p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj) : Prop :=
  IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌)
    (objMap ((curryMap (ι.app (1 : ℕ))).app (op ⦋1⦌)) (objMap (homSpaceArrow _ a b) w)) p

/-- The category of endomorphisms of `y`: the arrows from `y` to itself and the arrows between
these. -/
abbrev FusEmbedding.IsEndCategory.Endomorphisms (Y : NUpleSimplicialSpace.{0} 2) (y : Y.Obj) :
    Type :=
  hoCat (Y.homSpace y y)

variable (B : Type w) [Category.{v} B]

/-- `B` is a model of the endomorphisms of `y` for a notion of linear functor: some comparisons
with the chains of endomorphisms of `y` are linear in that sense. -/
def IsEndModel [MonoidalCategory B] (Y : NUpleSimplicialSpace.{0} 2) (y : Y.Obj)
    (Linear : (FusEmbedding.IsEndCategory.Endomorphisms Y y ⥤ B) → Prop) : Prop :=
  ∃ c : EndComparisons Y y B, Linear c.realize

/-- `B` is a model of the endomorphisms of the identity of `x` for a notion of linear functor:
some comparisons with the grids of such endomorphisms are linear in that sense. -/
def IsLoopModel [MonoidalCategory B] [BraidedCategory B] (X : NUpleSimplicialSpace.{0} 3)
    (x : X.Obj)
    (Linear : (hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B) → Prop) : Prop :=
  ∃ c : LoopComparisons X x B, Linear c.realize

/-- `B` is a model of the category underlying `p` for a notion of linear functor: some 1-morphism
`w` of `D` from a unit to itself lies over `p`, and the 2-morphisms from the identity to `w` have a
linear equivalence to `B`. -/
def IsUnderlyingModel
    (Linear : ∀ {x y : (D.obj (1 : ℕ)).Obj} {f f' : ((D.obj (1 : ℕ)).homSpace x y).Obj},
      (hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B) → Prop)
    (p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj) : Prop :=
  ∃ (u : (D.obj (1 : ℕ)).Obj) (w : ((D.obj (1 : ℕ)).homSpace u u).Obj),
    TensorCat.IsUnitObj D u ∧ ArrowLiesOver ι w p ∧
      ∃ G : hoCat (((D.obj (1 : ℕ)).homSpace u u).homSpace ((D.obj (1 : ℕ)).idHom u) w) ⥤ B,
        G.IsEquivalence ∧ Linear G

end Models

namespace FusEmbedding

universe v w

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The object `x` of the fully dualizable part lies over the object `x'` of `C`: its image is
equivalent to `x'`.

Convention: up to equivalence, as values of field theories are; such an `x` exists exactly when `x'` is equivalent to an object of the part.

See more: freed-teleman-gapped-boundary-3d p.7 -/
def IsObjLift (x : (E.part.obj (1 : ℕ)).Obj) (x' : (C.obj (1 : ℕ)).Obj) : Prop :=
  LiesOver E.partι x x'

/-- The 1-morphism `w` of the fully dualizable part lies over the 1-morphism `p` of `C`: its image
is equivalent to `p` in the space of all 1-morphisms.

Convention: up to equivalence in the space of all 1-morphisms, the ends up to paths, as values of field theories are.

See more: freed-teleman-gapped-boundary-3d p.7 -/
def IsArrowLift {a b : (E.part.obj (1 : ℕ)).Obj} (w : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
    (p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj) : Prop :=
  ArrowLiesOver E.partι w p

variable (B : Type w) [Category.{v} B] [Preadditive B] [Linear ℂ B]

/-- The complex linear monoidal category `B` is the endomorphism category `End_{C^fd}(f)` of the
1-morphism `f` of the fully dualizable part, the algebra object `End^R(f) = f^R ∘ f` as a tensor
category. In that part `f` has a right adjoint, hence `f ∘ -` has one, and for each such adjoint the
objects of `B`, up to isomorphism, are the maps `1 → f^R ∘ f`; the unit object is the unit of the
adjunction, and the tensor product is formed with the counit. By transposition these maps are the
2-morphisms from `f` to `f`: comparisons with the chains of those, linear for the scalars of `Fus`,
give the morphisms of `B` and its associativity.

See more: freed-teleman-gapped-boundary-3d p.7
See more: freed-teleman-gapped-boundary-3d p.5
See more: calaque-scheimbauer-infinity-n-cobordisms p.27
See more: freed-teleman-gapped-boundary-3d p.21
See more: freed-teleman-gapped-boundary-3d p.17
Convention: `B` is not the object f^R ∘ f but the tensor category of its points 1 → f^R ∘ f, as in (3.8): of the 2-endomorphisms of f in C^fd, not in C; x ⊗ y is x ∘ y, y first, so the factors of (2.14) are reversed; ⊗ is bilinear. -/
def IsEndCategory [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    {a b : (E.part.obj (1 : ℕ)).Obj}
    (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) : Prop :=
  FurtherNotions.EndAlgebra.IsEndAlgebra B (E.part.obj (1 : ℕ)) f ∧
    IsEndModel B ((E.part.obj (1 : ℕ)).homSpace a b) f E.PreservesScalarMultiples

/-- The complex linear braided monoidal category `B` is the category of endomorphisms of the
identity of the object `x` of the fully dualizable part: comparisons with the grids of such
endomorphisms exhibit it so, linearly for the scalars of `Fus`.

Convention: the braiding is that of Eckmann and Hilton in the orientation of `LoopComparisons`; the endomorphisms are taken in the fully dualizable part, not in `C`.

See more: freed-teleman-gapped-boundary-3d p.7
See more: freed-teleman-gapped-boundary-3d p.9 -/
def IsLoopCategory [MonoidalCategory B] [BraidedCategory B] (x : (E.part.obj (1 : ℕ)).Obj) :
    Prop :=
  IsLoopModel B (E.part.obj (1 : ℕ)) x E.PreservesScalarMultiples

/-- The complex linear category `B` is the category underlying the 1-morphism `p` from the unit of
`C` to itself: some 1-morphism `w` of the fully dualizable part from a unit to itself lies over
`p`, and the 2-morphisms from the identity to `w` form, linearly, a category equivalent to `B`.

Convention: an object of `ΩC` is read as the category of morphisms into it from the unit, all taken in the fully dualizable part; every `w` over `p` from a unit to itself is allowed, over meaning equivalent in the space of all 1-morphisms with the ends up to paths.

See more: freed-teleman-gapped-boundary-3d p.7
See more: freed-teleman-gapped-boundary-3d p.8 -/
def IsUnderlyingCategory (p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj) : Prop :=
  IsUnderlyingModel E.partι B (fun {_ _ _ _} G => E.PreservesScalarMultiples G) p

end FusEmbedding

end HigherFusion
