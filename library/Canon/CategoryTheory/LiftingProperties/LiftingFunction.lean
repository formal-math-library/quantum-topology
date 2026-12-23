import Mathlib.CategoryTheory.LiftingProperties.Basic
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.SmallObject.Construction
import Canon.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Lifting functions and functorial factorisations

This file follows Riehl, *Categorical homotopy theory*, §12.4 and §12.5.

* `CategoryTheory.SmallObject.genericLiftingProblem`: one square that encodes all lifting
  problems of a family of generators against a fixed map.
* `CategoryTheory.SmallObject.LiftingFunction`: the diagonals of that square.
* `CategoryTheory.Functor.CoherentRlpCat`: the category of arrows equipped with coherent lifts
  against a category of arrows.
* `CategoryTheory.MorphismProperty.FunctorialFactorizationData.L` and `R`: the endofunctors of
  the arrow category given by the two factors of a functorial factorisation.
-/

namespace CategoryTheory

open Limits

universe w v u v' u'

variable {C : Type u}
variable [Category.{v} C]

namespace SmallObject

variable {ι : Type w} {S T : ι → C} (gen : ∀ i, S i ⟶ T i)
variable {U V : C} (p : U ⟶ V) [HasColimitsOfShape (Discrete (FunctorObjIndex gen p)) C]

/-- The generic lifting problem of `p` against the family `gen`. Its left side is the coproduct
of the generators over all squares from a generator to `p`, and its right side is `p`. -/
noncomputable def genericLiftingProblem : Arrow.mk (functorObjLeft gen p) ⟶ Arrow.mk p :=
  Arrow.homMk (functorObjTop gen p) (π'FunctorObj gen p)
    (by exact Sigma.hom_ext _ _ (fun k ↦ by simp))

/-- A lifting function of `p` against `gen`: one diagonal filler that solves the generic lifting
problem. -/
abbrev LiftingFunction : Type v := Arrow.LiftStruct (genericLiftingProblem gen p)

end SmallObject

namespace Functor

variable {D : Type*} [Category D]

/-- An arrow equipped with a coherent choice of lifts against `J`. -/
structure CoherentRlpCat (J : D ⥤ Arrow C) where
  /-- The arrow itself. -/
  (arrow : Arrow C)
  /-- The coherent choice of lifts of that arrow against `J`. -/
  (lifts : J.CoherentLifts arrow.hom)

namespace CoherentRlpCat

variable {J : D ⥤ Arrow C}

/-- A morphism is a square between the underlying arrows that is compatible with the lifts. -/
@[ext]
structure Hom (P Q : CoherentRlpCat J) where
  /-- The square between the underlying arrows. -/
  (hom : P.arrow ⟶ Q.arrow)
  /-- The square carries the chosen lift of a problem to the chosen lift of the composite. -/
  comm (i : D) (s : J.obj i ⟶ P.arrow) :
    Q.lifts.lift i (s ≫ hom) = P.lifts.lift i s ≫ hom.left

/-- The category of arrows with coherent lifts, where squares compose as in the arrow
category. -/
instance category :
    Category J.CoherentRlpCat where
  Hom := Hom
  id M :=
    { hom := 𝟙 M.arrow
      comm := fun i s ↦ by
        have unit := congrArg (M.lifts.lift i) (Category.comp_id s)
        exact unit.trans (Category.comp_id _).symm }
  comp {M N O} a b :=
    { hom := a.hom ≫ b.hom
      comm := fun i s ↦ by
        calc
          O.lifts.lift i (s ≫ a.hom ≫ b.hom) = O.lifts.lift i ((s ≫ a.hom) ≫ b.hom) :=
            congrArg (O.lifts.lift i) (Category.assoc s a.hom b.hom).symm
          _ = N.lifts.lift i (s ≫ a.hom) ≫ b.hom.left := b.comm i (s ≫ a.hom)
          _ = (M.lifts.lift i s ≫ a.hom.left) ≫ b.hom.left :=
            congrArg (· ≫ b.hom.left) (a.comm i s)
          _ = M.lifts.lift i s ≫ (a.hom ≫ b.hom).left := Category.assoc _ _ _ }

/-- The functor to the arrow category that forgets the chosen lifts. -/
@[simps]
def forget :
    J.CoherentRlpCat ⥤ Arrow C where
  obj := CoherentRlpCat.arrow
  map := Hom.hom

end CoherentRlpCat

end Functor

namespace MorphismProperty

namespace FunctorialFactorizationData

variable {P Q : MorphismProperty C} (F : P.FunctorialFactorizationData Q)

/-- The endofunctor of the arrow category that sends an arrow to the first factor of its
factorisation. -/
@[simps]
def L :
    Arrow C ⥤ Arrow C where
  obj x := Arrow.mk (F.i.app x)
  map {x y} s := Arrow.homMk s.left (F.Z.map s) (F.i.naturality s)

/-- The endofunctor of the arrow category that sends an arrow to the second factor of its
factorisation. -/
@[simps]
def R :
    Arrow C ⥤ Arrow C where
  obj x := Arrow.mk (F.p.app x)
  map {x y} s := Arrow.homMk (F.Z.map s) s.right (F.p.naturality s)

end FunctorialFactorizationData

end MorphismProperty

end CategoryTheory
