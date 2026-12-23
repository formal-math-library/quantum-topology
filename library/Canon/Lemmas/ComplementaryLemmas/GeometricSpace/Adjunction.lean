import Canon.AlgebraicGeometry.FunctorOfPoints.GeometricSpace
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The geometric space of a functor is the colimit of the spectra over it

## Main definitions

* `ComplementaryLemmas.GeometricSpace.isColimit`: the geometric space `|X|` is the colimit of the spectra
  over `X`.
* `ComplementaryLemmas.GeometricSpace.isoSpec`: the geometric space of a functor corepresented by `B` is
  `Spec B`.
* `ComplementaryLemmas.GeometricSpace.adjunction`: `|-|` is left adjoint to `S(-)`.

## Main results

* `ComplementaryLemmas.GeometricSpace.cocone_base`: the map `Spec B → |X|` given by an element of `X(B)`,
  on points.
-/

universe t v u

open CategoryTheory Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace ComplementaryLemmas.GeometricSpace

/-- The restriction of a locally ringed space along an isomorphism of topological spaces. -/
theorem isIso_ofRestrict (Y : LocallyRingedSpace.{u}) {U : TopCat.{u}} (f : U ⟶ Y.toTopCat)
    [IsIso f] (h : Topology.IsOpenEmbedding f) : IsIso (Y.ofRestrict h) := by
  have : Epi (Y.ofRestrict h).base := inferInstanceAs (Epi f)
  exact LocallyRingedSpace.IsOpenImmersion.to_iso _

variable {R : Type u} [CommRing R] (X : CommAlgCat.{v} R ⥤ Type t)

/-- The geometric space of `X` is isomorphic to the colimit of the spectra over `X`. -/
def isoColimit : geometricSpace X ≅ colimit (spectraOver X) :=
  have := isIso_ofRestrict (colimit (spectraOver X))
    (TopCat.isoOfHomeo (X := TopCat.of (GeometricPoint X)) (homeomorph X)).hom
    (homeomorph X).isOpenEmbedding
  @asIso _ _ _ _ _ this

/-- The maps from the spectra over `X` to the geometric space of `X`. -/
def cocone : Cocone (spectraOver X) :=
  (colimit.cocone (spectraOver X)).extend (isoColimit X).inv

/-- The geometric space of `X` is the colimit of the spectra over `X`. -/
def isColimit : IsColimit (cocone X) :=
  IsColimit.extendIso _ (colimit.isColimit _)

variable {X} {B : CommAlgCat.{v} R}

/-- The map from `Spec B` to the geometric space of `X` given by an element `x` of `X(B)` sends a
prime `p` to the class of the image of `x` in `X(κ(p))`. -/
theorem cocone_base (x : X.obj B) (p : PrimeSpectrum B) :
    ((cocone X).ι.app (op (X.elementsMk B x))).base
      (PrimeSpectrum.comap ULift.ringEquiv.toRingHom p) = toGeometric (fieldPoint x p) := by
  refine (homeomorph X).injective (Eq.trans ?_ (toSpace_fieldPoint x p).symm)
  exact congrArg (fun f => f.base (point x p)) (isoColimit X).inv_hom_id

/-- The geometric space of a functor corepresented by `B` is `Spec B`. -/
theorem isIso_leg (h : X.CorepresentableBy B) :
    IsIso ((cocone X).ι.app (op (Functor.Elements.initialOfCorepresentableBy h))) :=
  (isColimit X).isIso_ι_app_of_isTerminal _ (Functor.Elements.isInitialOfCorepresentableBy h).op

/-- The isomorphism of `Spec B` with the geometric space of a functor corepresented by `B`. -/
def isoSpec (h : X.CorepresentableBy B) :
    Spec.toLocallyRingedSpace.obj (op (.of (ULift.{max u (v + 1) t} B))) ≅ geometricSpace X :=
  @asIso _ _ _ _ _ (isIso_leg h)

section Adjunction

/-- A map from the geometric space of `X` to `Y` is a natural map from `X` to the points of `Y`. -/
def homEquiv (X : CommAlgCat.{v} R ⥤ Type (max u (v + 1)))
    (Y : LocallyRingedSpace.{max u (v + 1)}) :
    (geometricSpace X ⟶ Y) ≃ (X ⟶ (geometricRightAdjoint.{max u (v + 1), v} R).obj Y) where
  toFun f :=
    { app B := TypeCat.ofHom fun x => (cocone X).ι.app (op (X.elementsMk B x)) ≫ f
      naturality A B g := by
        ext x
        let φ : X.elementsMk A x ⟶ X.elementsMk B (X.map g x) := CategoryOfElements.homMk _ _ g rfl
        exact (congrArg (· ≫ f) ((cocone X).w φ.op).symm).trans (Category.assoc _ _ _) }
  invFun α := (isColimit X).desc
    { pt := Y
      ι := { app j := α.app j.unop.1 j.unop.2
             naturality i j f := by
              have h := NatTrans.naturality_apply α f.unop.1 j.unop.2
              rw [f.unop.2] at h
              exact h.symm.trans (Category.comp_id _).symm } }
  left_inv f := (isColimit X).hom_ext fun j => (isColimit X).fac _ _
  right_inv α := by
    ext B x
    exact (isColimit X).fac _ _

variable (R)

/-- The geometric space as a functor `|-|`. -/
def space : (CommAlgCat.{v} R ⥤ Type (max u (v + 1))) ⥤ LocallyRingedSpace.{max u (v + 1)} :=
  Adjunction.leftAdjointOfEquiv (G := geometricRightAdjoint.{max u (v + 1), v} R)
    (F_obj := geometricSpace) homEquiv fun X Y Y' g f => by
      ext B x
      exact (Category.assoc _ _ _).symm

/-- The functor `|-|` is left adjoint to `S(-)`. -/
def adjunction : space.{v} R ⊣ geometricRightAdjoint.{max u (v + 1), v} R :=
  Adjunction.adjunctionOfEquivLeft _ _

theorem space_obj (X : CommAlgCat.{v} R ⥤ Type (max u (v + 1))) :
    (space R).obj X = geometricSpace X :=
  rfl

end Adjunction

end ComplementaryLemmas.GeometricSpace
