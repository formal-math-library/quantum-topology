import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsMap
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint

/-!
# The dg points of a de Rham prestack over the points on ordinary algebras

The dg points of the de Rham prestack of a prestack in groupoids are the pullback of its points
along the reduced quotient of the components.

## Main results

* `DerivedGeometry.ClassicalPrestack.isPullback_classicalPoints`: the pullback;
* `DerivedGeometry.ClassicalPrestack.classicalPointAt`,
  `DerivedGeometry.ClassicalPrestack.classicalHom`: the point and the morphism under a dg point
  and an edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- The dg points of a de Rham prestack are the pullback of the points on ordinary algebras. -/
theorem isPullback_classicalPoints (X : ClassicalPrestack k) :
    IsPullback (classicalPoints X) (Prestack.dgPoints.algebra (deRham X)) X.pointsProjection
      (ClosedSupport.dgReducedPiZero k) :=
  (Prestack.isPullback_dgPoints (deRham X)).paste_horiz
    (isPullback_fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k))

/-- Taking the point on an ordinary algebra commutes with simplicial operators. -/
theorem map_classicalPoints_app {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
    (x : (Prestack.dgPoints (deRham X) : SSet.{u + 1}).obj d) :
    X.points.map g ((classicalPoints X).app d x) =
      (classicalPoints X).app d' ((Prestack.dgPoints (deRham X) : SSet.{u + 1}).map g x) :=
  (NatTrans.naturality_apply (classicalPoints X) g x).symm

/-- The point on an ordinary algebra of a dg point, as an object. -/
abbrev classicalPointAt (x : (Prestack.dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) : X.obj :=
  nerveEquiv ((classicalPoints X).app _ x)

/-- The morphism of points on ordinary algebras of an edge. -/
abbrev classicalHom {x y : (Prestack.dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌}
    (ε : SSet.Edge x y) : classicalPointAt x ⟶ classicalPointAt y :=
  nerve.homEquiv (ε.map (classicalPoints X))

/-- Equal maps to a nerve give the same arrows. -/
theorem homEquiv_map_eq {C : Type (u + 1)} [Category.{u} C] {S : SSet.{u + 1}}
    {H H' : S ⟶ nerve C} (h : H = H') {x y : S _⦋0⦌} (e : SSet.Edge x y) :
    nerve.homEquiv (e.map H) = eqToHom (by rw [h]) ≫ nerve.homEquiv (e.map H') ≫
      eqToHom (by rw [h]) := by
  subst h
  simp

/-- In a commutative square over nerves, the objects under a vertex agree. -/
theorem obj_nerveEquiv_app_eq {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)}
    [Category.{u} D] {S B : SSet.{u + 1}} {H : S ⟶ nerve C} {F : C ⥤ D} {al : S ⟶ B}
    {Q : B ⟶ nerve D} (h : H ≫ nerveMap F = al ≫ Q) {x : S _⦋0⦌} {v : B _⦋0⦌}
    (hx : al.app _ x = v) : F.obj (nerveEquiv (H.app _ x)) = nerveEquiv (Q.app _ v) := by
  subst hx
  exact congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app h _) x)

/-- The algebra of the point under a dg point is the reduced quotient of the components. -/
theorem obj_classicalPointAt {x : (Prestack.dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌}
    {v : (DGAlgebra k) _⦋0⦌} (h : (Prestack.dgPoints.algebra (deRham X)).app _ x = v) :
    X.p.obj (classicalPointAt x) = nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _ v) :=
  obj_nerveEquiv_app_eq (isPullback_classicalPoints X).w h

/-- An edge lying over another gives, in a nerve, the same arrow. -/
theorem exists_homEquiv_map_eq_of_app_edge {C : Type (u + 1)} [Category.{u} C] {S B : SSet.{u + 1}}
    {H : S ⟶ nerve C} {al : S ⟶ B} {Q : B ⟶ nerve C} (hH : H = al ≫ Q) {x y : S _⦋0⦌}
    {v w : B _⦋0⦌} (e : SSet.Edge x y) (e' : SSet.Edge v w) (h : al.app _ e.edge = e'.edge) :
    ∃ (h₁ : nerveEquiv (H.app _ x) = nerveEquiv (Q.app _ v))
      (h₂ : nerveEquiv (H.app _ y) = nerveEquiv (Q.app _ w)),
      nerve.homEquiv (e.map H) = eqToHom h₁ ≫ nerve.homEquiv (e'.map Q) ≫ eqToHom h₂.symm := by
  obtain rfl : v = al.app _ x :=
    e'.src_eq.symm.trans ((congrArg (B.δ 1) h.symm).trans (e.map al).src_eq)
  obtain rfl : w = al.app _ y :=
    e'.tgt_eq.symm.trans ((congrArg (B.δ 0) h.symm).trans (e.map al).tgt_eq)
  obtain rfl : e' = e.map al := SSet.Edge.ext h.symm
  subst hH
  exact ⟨rfl, rfl, (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)⟩

end DerivedGeometry.ClassicalPrestack

end
