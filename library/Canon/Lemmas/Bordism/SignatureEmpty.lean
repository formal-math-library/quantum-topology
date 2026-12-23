/-
The cells without points of the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.SignatureClosed

/-!
# Cells without points

The empty manifold is a bounding manifold of the empty manifold, and the empty 3-manifold with
the empty bounding 4-manifold represents a 2-morphism between any two 1-morphisms whose
closed-up surfaces have no points.

## Main definitions

* `BordismB.Bounding.empty o`: the empty bounding manifold of a manifold without points.
* `BordismB.CSig.Obj.empty`: the empty 1-manifold with the empty bounding surface.
* `BordismB.CSig.Hom.empty A B`: the 1-morphism without points between two objects without
  points.
* `BordismB.CSig.TwoHom.empty f g`: the representative without points of a 2-morphism between
  two 1-morphisms whose closed-up surfaces have no points.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

section Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- The empty manifold, as a bounding manifold of a manifold without points. -/
def Bounding.empty [IsEmpty P] (o : Manifold.Orientation I P) : Bounding I P o :=
  letI : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Empty := ChartedSpace.empty _ _
  { carrier := Empty
    orientation := Manifold.Orientation.ofIsEmpty
    collar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_collar := fun p => isEmptyElim p.2
    injective_collar := fun p => isEmptyElim p.2
    reverses_collar := fun p => isEmptyElim p.2
    boundary_eq := Subsingleton.elim _ _ }

/-- The empty bounding manifold has no points. -/
instance Bounding.isEmpty_empty [IsEmpty P] (o : Manifold.Orientation I P) :
    IsEmpty (Bounding.empty o).carrier :=
  inferInstanceAs (IsEmpty Empty)

end Bounding

namespace CSig

open ClosedOrientedManifold (empty)

/-- The object without points: the empty 1-manifold with the empty bounding surface. -/
def Obj.empty : Obj :=
  ⟨ClosedOrientedManifold.empty 1, emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1), fun w => isEmptyElim w, fun x => isEmptyElim x⟩

/-- The object without points has no points. -/
instance Obj.isEmpty_manifold_empty : IsEmpty Obj.empty.manifold.carrier :=
  inferInstanceAs (IsEmpty Empty)

/-- The 1-morphism without points between two objects without points: the empty surface with
the empty bounding 3-manifold. -/
def Hom.empty (A B : Obj) [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier] : Hom A B :=
  letI : ChartedSpace (EuclideanHalfSpace (1 + 1)) Empty := ChartedSpace.empty _ _
  letI : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) Empty :=
    ChartedSpace.empty _ _
  haveI : BoundarylessManifold (𝓡∂ (1 + 1)) Empty := ⟨fun x => isEmptyElim x⟩
  haveI : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Empty := ⟨fun x => isEmptyElim x⟩
  haveI : IsEmpty (BordismB.ofClosed (m := 1) Empty Manifold.Orientation.ofIsEmpty :
      BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)).carrier :=
    inferInstanceAs (IsEmpty Empty)
  Hom.ofClosed A B Empty Manifold.Orientation.ofIsEmpty
    (TwoBordism.ofClosed _ _ Empty Manifold.Orientation.ofIsEmpty)
    ⟨fun w => Empty.elim w, fun x => Empty.elim x⟩

/-- The closed-up surface of the 1-morphism without points has no points. -/
instance Hom.isEmpty_closed_empty (A B : Obj) [IsEmpty A.manifold.carrier]
    [IsEmpty B.manifold.carrier] : IsEmpty (Hom.empty A B).closed.carrier :=
  inferInstanceAs (IsEmpty Empty)

/-- A representative of a 2-morphism whose bounding 4-manifold has no points has a bordism
without points. -/
theorem TwoHom.isEmpty_bordism {A B : Obj} {f g : Hom A B} (x : TwoHom f g)
    [IsEmpty x.bounding.carrier] : IsEmpty x.bordism.carrier :=
  ⟨fun p => isEmptyElim (x.bounding.collar (Manifold.halfLineMk 0, x.inclBordism p))⟩

/-- A representative of a 2-morphism whose bounding 4-manifold has no points starts at a
1-morphism whose bounding 3-manifold has no points. -/
theorem TwoHom.isEmpty_bounding_source {A B : Obj} {f g : Hom A B} (x : TwoHom f g)
    [IsEmpty x.bounding.carrier] : IsEmpty f.bounding.carrier :=
  ⟨fun p => isEmptyElim (x.bounding.collar (Manifold.halfLineMk 0, x.inclSource p))⟩

/-- A representative of a 2-morphism whose bounding 4-manifold has no points ends at a
1-morphism whose bounding 3-manifold has no points. -/
theorem TwoHom.isEmpty_bounding_target {A B : Obj} {f g : Hom A B} (x : TwoHom f g)
    [IsEmpty x.bounding.carrier] : IsEmpty g.bounding.carrier :=
  ⟨fun p => isEmptyElim (x.bounding.collar (Manifold.halfLineMk 0, x.inclTarget p))⟩

section Empty

variable {A B : Obj} (f g : Hom A B) [IsEmpty f.closed.carrier] [IsEmpty g.closed.carrier]

/-- The representative without points of a 2-morphism between two 1-morphisms `f` and `g`
whose closed-up surfaces have no points: the empty 3-manifold with the empty bounding
4-manifold. -/
def TwoHom.empty : TwoHom f g :=
  letI : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) Empty :=
    ChartedSpace.empty _ _
  haveI : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Empty := ⟨fun x => isEmptyElim x⟩
  TwoHom.ofClosed f g Empty Manifold.Orientation.ofIsEmpty
    (Bounding.empty Manifold.Orientation.ofIsEmpty)
    ⟨fun w => isEmptyElim w, fun x => isEmptyElim x⟩

/-- The bounding 4-manifold of the representative without points has no points. -/
instance TwoHom.isEmpty_bounding_empty : IsEmpty (TwoHom.empty f g).bounding.carrier :=
  inferInstanceAs (IsEmpty Empty)

end Empty

end CSig

end BordismB
