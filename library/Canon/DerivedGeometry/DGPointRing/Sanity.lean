import Canon.DerivedGeometry.DGPointRing
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.DGExamples.AffineSpacePoint
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DGPointRing

/-!
# Tests for the components of cycles of dg points

Taking components identifies the homology of degree zero with the ring of the point, as algebras
over the ground ring and naturally in the dg point.  At the derived zero locus of polynomials this
is their quotient ring.
-/

namespace DerivedGeometry.DGPointRingSanity

universe u

open CategoryTheory Simplicial Opposite SSet Prestack CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)

/-- A scalar has itself as component. -/
theorem cycleComponent_algebraMap (r : k) :
    dgPoints.cycleComponent v (algebraMap k _ r) =
      algebraMap k (pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ v))
        r := by
  rw [← dgPoints.pointRingEquiv_toZeroHomology, AlgHom.commutes, AlgEquiv.commutes]

/-- The component of a sum is the sum of the components. -/
theorem cycleComponent_add (a b : zeroCycles (algebraOf ((dgPoints.algebra Y).app _ v)).1) :
    dgPoints.cycleComponent v (a + b) =
      dgPoints.cycleComponent v a + dgPoints.cycleComponent v b := by
  simp only [← dgPoints.pointRingEquiv_toZeroHomology, map_add]

/-- The component of a product is the product of the components. -/
theorem cycleComponent_mul (a b : zeroCycles (algebraOf ((dgPoints.algebra Y).app _ v)).1) :
    dgPoints.cycleComponent v (a * b) =
      dgPoints.cycleComponent v a * dgPoints.cycleComponent v b := by
  simp only [← dgPoints.pointRingEquiv_toZeroHomology, map_mul]

/-- Every element of the ring of the point is a component. -/
theorem surjective_cycleComponent : Function.Surjective (dgPoints.cycleComponent v) := fun r => by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((dgPoints.pointRingEquiv v).symm r)
  exact ⟨a, (dgPoints.pointRingEquiv_toZeroHomology v a).symm.trans
    ((congrArg (dgPoints.pointRingEquiv v) ha).trans
      ((dgPoints.pointRingEquiv v).apply_symm_apply r))⟩

/-- A cycle has the component zero exactly when it bounds. -/
theorem cycleComponent_eq_zero_iff (a : zeroCycles (algebraOf ((dgPoints.algebra Y).app _ v)).1) :
    dgPoints.cycleComponent v a = 0 ↔
      ∃ b ∈ (algebraOf ((dgPoints.algebra Y).app _ v)).1.obj.deg 1,
        (algebraOf ((dgPoints.algebra Y).app _ v)).1.obj.d b = a.1 := by
  rw [← dgPoints.pointRingEquiv_toZeroHomology, ← map_zero (dgPoints.pointRingEquiv v),
    (dgPoints.pointRingEquiv v).injective.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Along a map of dg points the components map as the cycles do. -/
theorem pointMap_cycleComponent {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge)
    (a : zeroCycles (algebraOf ((dgPoints.algebra Y).app _ v)).1) :
    (pointMap (animatedAlgebras.piZero k) Y.proj (E.map (dgPoints.point Y))).hom
        (dgPoints.cycleComponent v a) =
      dgPoints.cycleComponent w (zeroCyclesMap f a) := by
  rw [← dgPoints.pointRingEquiv_toZeroHomology, dgPoints.pointMap_pointRingEquiv E hE,
    zeroHomologyMap_toZeroHomology, dgPoints.pointRingEquiv_toZeroHomology]

/-- At the ground ring the unit has a component other than zero. -/
theorem cycleComponent_one_ne_zero (k : Type u) [CommRing k] [Algebra ℚ k] [Nontrivial k]
    (w : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
    (hw : (dgPoints.algebra (Prestack.point k)).app _ w = algebraVertex (groundSemifree k)) :
    dgPoints.cycleComponent w 1 ≠ 0 := by
  intro h
  obtain ⟨b, hb, e⟩ := (cycleComponent_eq_zero_iff w 1).1 h
  revert b
  rw [hw]
  intro b hb e
  have hb0 : b = 0 := eq_zero_of_mem_groundDeg k one_ne_zero hb
  subst hb0
  have h₄ : ((groundSemifree k).1.obj.d 0 : (groundSemifree k).1.obj.carrier) = 1 := e
  rw [map_zero] at h₄
  exact zero_ne_one h₄

/-- The derived zero locus of polynomials, as a dg point of the point. -/
noncomputable def zeroLocusPoint {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k) :
    (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((toAnimated k).app _ (algebraVertex (DGExamples.zeroLocus f)),
    algebraVertex (DGExamples.zeroLocus f)), rfl⟩

/-- At the derived zero locus of the polynomials `f` a polynomial has the component zero exactly
when it lies in their ideal. -/
theorem cycleComponent_zeroLocus_eq_zero_iff {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    (p : MvPolynomial (Fin n) k) :
    dgPoints.cycleComponent (zeroLocusPoint f) (MvPolynomial.aeval (Koszul.coordinate f) p) = 0 ↔
      p ∈ Ideal.span (Set.range f) := by
  rw [← Koszul.ker_classMap]
  exact (Eq.congr_left (dgPoints.pointRingEquiv_toZeroHomology (zeroLocusPoint f) _).symm).trans
    ((dgPoints.pointRingEquiv (zeroLocusPoint f)).injective.eq_iff' (map_zero _))

end DerivedGeometry.DGPointRingSanity
