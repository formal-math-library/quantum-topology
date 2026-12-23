import Canon.Lemmas.DerivedGeometry.DGModule.TensorFamily

/-!
# Tensoring with fixed modules

The family of simplicial functors that is the identity at one position and constant at the others:
its tensor product is the functor tensoring a module with fixed modules.

## Main definitions

* `DerivedGeometry.constantModule`: the constant simplicial functor at a module.
* `DerivedGeometry.slotFunctors R i M`: the identity at `i`, constant elsewhere.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The constant simplicial functor at a module. -/
noncomputable def constantModule (A : Type (u + 1)) [Category.{u} A] [SimplicialCategory A]
    (M : (semifreeModules R).Obj) : EnrichedFunctor SSet.{u} A (semifreeModules R).Obj where
  obj _ := M
  map X Y := SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet M
  map_id X := by
    ext d ⟨⟩
    rfl
  map_comp X Y Z := by
    ext d ⟨F, G⟩
    exact (CoherentNerve.sId_comp (CoherentNerve.sId M d)).symm

variable (R) {n : ℕ}

/-- The identity at the position `i` and constant functors at the others. -/
noncomputable def slotFunctors (i : Fin n) (M : {j : Fin n // j ≠ i} → (semifreeModules R).Obj)
    (j : Fin n) : EnrichedFunctor SSet.{u} (semifreeModules R).Obj (semifreeModules R).Obj :=
  if h : j = i then EnrichedFunctor.id SSet _ else constantModule _ (M ⟨j, h⟩)

variable {R}

/-- At the position `i` the family is the identity. -/
theorem slotFunctors_self (i : Fin n) (M : {j : Fin n // j ≠ i} → (semifreeModules R).Obj) :
    slotFunctors R i M i = EnrichedFunctor.id SSet _ :=
  dif_pos rfl

/-- At the other positions the family is constant. -/
theorem slotFunctors_ne (i : Fin n) (M : {j : Fin n // j ≠ i} → (semifreeModules R).Obj)
    (j : {j : Fin n // j ≠ i}) : slotFunctors R i M j = constantModule _ (M j) :=
  dif_neg j.2

end DerivedGeometry
