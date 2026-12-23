import Canon.DerivedGeometry.QuasiCoherentComplexes

/-!
# Tuples of K-flat complexes on fewer schemes

If every scheme with a property `P` has a property `Q`, tuples of K-flat complexes on schemes with
the property `P` are tuples on schemes with the property `Q`, over the same schemes and pointed
finite sets.

## Main definitions

* `AlgebraicGeometry.Scheme.KFlatTuple.ofLE`: the inclusion.
-/

universe u

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace AlgebraicGeometry.Scheme.KFlatTuple

variable {S : Scheme.{u}} {P Q : ObjectProperty (Over S)}

/-- Tuples on schemes with the property `P` as tuples on schemes with a weaker property. -/
@[simps!]
def ofLE (h : P ≤ Q) : KFlatTuple P ⥤ KFlatTuple Q where
  obj A := ⟨⟨A.base.obj, h _ A.base.property⟩, A.arity, A.complex⟩
  map f := ⟨f.base, f.index, f.map⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion keeps the scheme and the pointed finite set. -/
theorem ofLE_proj (h : P ≤ Q) :
    ofLE h ⋙ proj.{u} (P := Q) =
      proj.{u} (P := P) ⋙ (ObjectProperty.ιOfLE h).op.prod (𝟭 FinPtd.{u + 1}) :=
  rfl

end AlgebraicGeometry.Scheme.KFlatTuple

end
