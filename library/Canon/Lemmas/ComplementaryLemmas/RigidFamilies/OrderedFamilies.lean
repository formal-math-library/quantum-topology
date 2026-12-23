import Canon.InfinityCat.AdjointableFamily
import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.Compatible
import Canon.Lemmas.InfinityCat.OrderedElementsVertices

/-!
# Adjointable squares in families of partial orders

A functor `F` from a category to partial orders gives a family of infinity-categories over the nerve
of the category.  Its transports are the maps `F f`, and a square of the family is right adjointable
exactly when the monotone maps along its top and bottom have right adjoints with the Beck–Chevalley
equality.

## Main results

* `ComplementaryLemmas.elementMap_transport`: transports.
* `ComplementaryLemmas.isRightAdjointableAlong_iff`: right adjointable squares.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.OrderedElements

namespace ComplementaryLemmas

attribute [local instance] TwoCells.homCategoryQCat

variable {B : Type} [Category.{0} B] {F : B ⥤ PartOrd.{0}}

instance innerFibration_nerveMap_π : InnerFibration (nerveMap (π F)) :=
  (isCoCartesianFibration_nerveMap_π F).1

/-- The transport along `f` is `F f` on elements. -/
theorem elementMap_transport {a b : B} {f : a ⟶ b} (t : Transport (nerveMap (π F)) f)
    (x : F.obj a) : elementMap (F := F) (a := a) (b := b) t.functor x = F.map f x := by
  have h := app_fibrePoint_of_isAssociatedFunctor (F := F) (f := f) (G := t.functor.hom)
    ⟨t.homotopy, t.isCoCartesian, t.ι₀_homotopy, t.ι₁_homotopy⟩ x
  exact (congrArg fibreElement h).trans (fibreElement_fibrePoint _)

/-- A square of a family of partial orders is right adjointable exactly when the monotone maps along
its top and bottom have right adjoints with the Beck–Chevalley equality. -/
theorem isRightAdjointableAlong_iff {i j k l : B} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l}
    {bottom : k ⟶ l} (w : top ≫ right = left ≫ bottom) :
    IsRightAdjointableAlong (nerveMap (π F)) top left right bottom ↔
      ∃ (R : F.obj j → F.obj i) (R' : F.obj l → F.obj k), GaloisConnection (F.map top) R ∧
        GaloisConnection (F.map bottom) R' ∧ ∀ d, F.map left (R d) = R' (F.map right d) := by
  constructor
  · rintro ⟨G, U, V, G', α, -, R, R', adj, adj', hi⟩
    have hg := galoisConnection_of_adjunction (F := F) (a := j) (b := i) adj
    have hg' := galoisConnection_of_adjunction (F := F) (a := l) (b := k) adj'
    rw [funext (elementMap_transport G)] at hg
    rw [funext (elementMap_transport G')] at hg'
    refine ⟨_, _, hg, hg', fun d => ?_⟩
    have h := (isIso_iff_fibreElement (F := F) (a := j) (b := k) _).1 hi d
    rw [← elementMap_transport V, ← elementMap_transport U]
    exact ((elementMap_comp (F := F) _ _ d).symm.trans h).trans (elementMap_comp (F := F) _ _ d)
  · rintro ⟨R, R', hg, hg', heq⟩
    have hp := isCoCartesianFibration_nerveMap_π F
    obtain ⟨G⟩ := Transport.exists_transport hp top
    obtain ⟨U⟩ := Transport.exists_transport hp left
    obtain ⟨V⟩ := Transport.exists_transport hp right
    obtain ⟨G'⟩ := Transport.exists_transport hp bottom
    obtain ⟨α, hα⟩ := exists_isCompatibleTransformation hp w G U V G'
    let R₁ : orderedFibre F j ⟶ orderedFibre F i := OrderedElements.fibreMap ⟨R, hg.monotone_u⟩
    let R₂ : orderedFibre F l ⟶ orderedFibre F k := OrderedElements.fibreMap ⟨R', hg'.monotone_u⟩
    have g₁ : GaloisConnection (elementMap (F := F) (a := i) (b := j) G.functor) (elementMap R₁) :=
      by rw [funext (elementMap_fibreMap _), funext (elementMap_transport G)]; exact hg
    have g₂ : GaloisConnection (elementMap (F := F) (a := k) (b := l) G'.functor) (elementMap R₂) :=
      by rw [funext (elementMap_fibreMap _), funext (elementMap_transport G')]; exact hg'
    refine ⟨G, U, V, G', α, hα, R₁, R₂, adjunctionOfGaloisConnection g₁,
      adjunctionOfGaloisConnection g₂,
      (isIso_iff_fibreElement (F := F) (a := j) (b := k) _).2 fun d => ?_⟩
    refine (elementMap_comp (F := F) _ _ d).trans (Eq.trans ?_
      (elementMap_comp (F := F) _ _ d).symm)
    rw [elementMap_transport V, elementMap_transport U, elementMap_fibreMap, elementMap_fibreMap]
    exact heq d

end ComplementaryLemmas
