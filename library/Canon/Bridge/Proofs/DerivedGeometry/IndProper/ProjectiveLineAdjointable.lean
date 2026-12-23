import Canon.Lemmas.SatakeTheory.IndProper.Proofs.ProjectiveLine

/-!
# The de Rham prestack of the projective line is universally left adjointable

The de Rham prestack of the union of the two standard charts is an atlas shaped like a line over
the point: each de Rham line has the line as a left adjointable chart, the two meet in the Laurent
chart, and over an affine prestack the structure sheaf with the coordinate gives the values of an
affine line.  The union has the same sheaves as the projective line, which is therefore
universally left adjointable over the point.

## Main results

* `DerivedGeometry.Prestack.exists_dgPoint_pathReplacement_point`: initial points over the point.
* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_toPoint_union`: the two charts.
* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_projectiveLine`: the projective line.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u}

/-- A map to the point is the structure map. -/
theorem hom_eq_toPoint [CommRing k] {Y : Prestack k} (f : Y ⟶ point k) : f = toPoint Y :=
  SatakeTheory.ProjectiveLine.hom_eq_toPoint f

variable [Field k] [CharZero k]

/-- The path replacement of an affine prestack over the point has a strongly initial dg point. -/
theorem exists_dgPoint_pathReplacement_point {A : (animatedAlgebras k) _⦋0⦌}
    (g : Spec A ⟶ point k) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (y : (dgPoints (pathReplacement g) : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra (pathReplacement g)).app _ y = algebraVertex R ∧
        InfinityCat.IsStronglyInitial y :=
  SatakeTheory.ProjectiveLine.exists_dgPoint_pathReplacement_point g

/-- **The union of the two charts is universally left adjointable over the point.** -/
theorem isUniversallyLeftAdjointable_toPoint_union :
    IsUniversallyLeftAdjointable
      (toPoint (deRhamOfFunctor.obj (⨆ j, LineCover.chartImage k j).toFunctor)) :=
  SatakeTheory.ProjectiveLine.isUniversallyLeftAdjointable_toPoint_union

/-- **The de Rham prestack of the projective line is universally left adjointable over that of the
point.** -/
theorem isUniversallyLeftAdjointable_projectiveLine :
    IsUniversallyLeftAdjointable ((schemeDeRham k).map
      (Over.homMk (projectiveLine k).hom (Category.comp_id _) :
        Over.mk (projectiveLine k).hom ⟶
        Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))) :=
  SatakeTheory.ProjectiveLine.isUniversallyLeftAdjointable_projectiveLine

end DerivedGeometry.Prestack

end
