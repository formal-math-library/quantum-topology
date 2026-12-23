import Canon.ClassicalLanglands.QuasiCoherentDerived.SchemeFibre
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# The family of points of pointed finite sets

Over the base of schemes and pointed finite sets, the points of the pointed set form a family all
of whose edges are coCartesian.  Replacing every point by the base point is natural and follows
the zero maps of pointed sets.

## Main definitions

* `AlgebraicGeometry.Scheme.PointedSetPoints.family P`: the family.
* `AlgebraicGeometry.Scheme.PointedSetPoints.toBaseFibre X`: replacing points by the base point.
* `AlgebraicGeometry.Scheme.PointedSetPoints.zeroMaps P`: the transformation to it from the
  identity.
-/

noncomputable section

namespace AlgebraicGeometry.Scheme.PointedSetPoints

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

variable {S : Scheme.{u}} (P : ObjectProperty (Over S))

/-- The points of a pointed set, as a functor on schemes and pointed sets. -/
def points : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} ⥤ Type (u + 1) where
  obj c := ULift.{u + 1} (Option (Fin c.2.card))
  map g := ↾fun a => ULift.up (a.down.bind g.2)
  map_id _ := by ext ⟨a⟩; cases a <;> rfl
  map_comp g h := by ext ⟨a⟩; cases a <;> rfl

/-- Replacing a point by the base point. -/
def toBase : (points P).Elements ⥤ (points P).Elements where
  obj v := ⟨v.1, ULift.up none⟩
  map g := CategoryOfElements.homMk _ _ g.val rfl
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

/-- The family of points of pointed sets. -/
abbrev family : nerve (points P).Elements ⟶ operatorBase P :=
  nerveMap (CategoryOfElements.π _)

/-- The zero maps of pointed sets carry every point to the base point. -/
def zeroMaps : 𝟭 (points P).Elements ⟶ toBase P where
  app v := CategoryOfElements.homMk _ _ (𝟙 v.1.1, fun _ => none) <| by
    obtain ⟨c, ⟨a⟩⟩ := v
    cases a <;> rfl
  naturality v w g := CategoryOfElements.ext _ _ _ <| Prod.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (funext fun i => by
      change (g.val.2 i).bind (fun _ => none) = (none : Option _).bind g.val.2
      cases g.val.2 i <;> rfl)

variable {P}

/-- Replacing points by the base point, on the fibres over a scheme. -/
def toBaseFibre (X : P.FullSubcategory) :
    (schemeFibre (family P) X : SSet.{u + 1}) ⟶ schemeFibre (family P) X :=
  Subcomplex.lift ((schemeFibre (family P) X).ι ≫ nerveMap (toBase P))
    (range_le_fibre _ _ _ <| by
    rw [Category.assoc]
    exact fibre_ι_comp (family P ≫ operatorBase.toSchemes) _)

end AlgebraicGeometry.Scheme.PointedSetPoints

end
