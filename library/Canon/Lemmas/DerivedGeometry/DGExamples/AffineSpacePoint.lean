import Canon.Lemmas.DerivedGeometry.BaseChange.PointSelfIntersectionHomology
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusClasses
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AlgebraPoint
import Mathlib.RingTheory.Smooth.Flat

/-!
# Points of derived zero loci and the origin of the line

A common zero `a` of polynomials is a point of their derived zero locus: a map of dg algebras to the
ground ring that takes a polynomial to its value at `a`.  The origin of the line is not smooth over
the line.

## Main results

* `DerivedGeometry.DGExamples.exists_pointMap`
* `DerivedGeometry.DGExamples.origin_notMem_smoothPoints`
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat MvPolynomial

namespace DerivedGeometry.DGExamples

open DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)

/-- The derived zero locus as a semifree algebra. -/
noncomputable abbrev zeroLocus : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨Koszul.algebra f, isSemifree_koszul f⟩

/-- **The map of a point** of a derived zero locus evaluates functions there. -/
theorem exists_pointMap (a : Fin n → k) (ha : ∀ j, eval a (f j) = 0) :
    ∃ φ : (zeroLocus f).1 ⟶ (groundSemifree k).1, ∀ p,
      zeroHomologyMap φ (Presentation.classMap (Koszul.coordinate f) p) =
        algebraMap k (groundAlgebra k).zeroHomology (eval a p) := by
  let x : Fin n → (groundAlgebra k).zeroCycles := fun i => algebraMap k _ (a i)
  have hx (p : MvPolynomial (Fin n) k) :
      aeval x p = algebraMap k (groundAlgebra k).zeroCycles (eval a p) :=
    aeval_algebraMap_apply _ a p
  obtain ⟨φ, hφ, -⟩ := Koszul.exists_hom f x (fun _ => 0) (fun _ => zero_mem _) fun j =>
    (map_zero _).trans (congrArg Subtype.val ((hx (f j)).trans (by rw [ha, map_zero]))).symm
  have h : (zeroHomologyMap φ).comp (Presentation.classMap (Koszul.coordinate f)) =
      (groundAlgebra k).toZeroHomology.comp (aeval x) := MvPolynomial.algHom_ext fun i => by
    simp only [AlgHom.comp_apply, Presentation.classMap, aeval_X, zeroHomologyMap_toZeroHomology]
    exact congrArg (groundAlgebra k).toZeroHomology (Subtype.ext (hφ i))
  exact ⟨φ, fun p => (DFunLike.congr_fun h p).trans
    (congrArg (groundAlgebra k).toZeroHomology (hx p))⟩

/-- The line over the rational numbers. -/
noncomputable abbrev rationalLine : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  zeroLocus (n := 1) (m := 0) Fin.elim0

/-- **The origin of the line** is not smooth over the line. -/
theorem origin_notMem_smoothPoints {φ : rationalLine.1 ⟶ (groundSemifree ℚ).1}
    (hφ : ∀ p, zeroHomologyMap φ (Presentation.classMap (Koszul.coordinate _) p) =
      algebraMap ℚ (groundAlgebra ℚ).zeroHomology (eval 0 p)) :
    Prestack.Spec.algebraPoint φ ∉ (Prestack.smoothPoints (Prestack.Spec ((toAnimated ℚ).app _
      (algebraVertex rationalLine)))).obj (op ⦋0⦌) := by
  rw [Prestack.Spec.algebraPoint_mem_smoothPoints_iff]
  rintro ⟨-, h⟩
  let c := Presentation.classMap (Koszul.coordinate (Fin.elim0 : Fin 0 → MvPolynomial (Fin 1) ℚ))
  have hc : Function.Bijective c := by
    refine ⟨(RingHom.injective_iff_ker_eq_bot c.toRingHom).2 ?_, Koszul.classMap_surjective _⟩
    exact (Koszul.ker_classMap _).trans (by simp [Set.range_eq_empty])
  let e := RingEquiv.ofBijective c hc
  have : IsNoetherianRing rationalLine.1.zeroHomology := isNoetherianRing_of_ringEquiv _ e
  have : IsDomain rationalLine.1.zeroHomology := e.symm.toMulEquiv.isDomain _
  algebraize [(zeroHomologyMap φ).toRingHom]
  have hflat : Module.Flat rationalLine.1.zeroHomology (groundSemifree ℚ).1.zeroHomology :=
    Algebra.Smooth.flat_of_isNoetherianRing _ _
  have hreg : IsSMulRegular rationalLine.1.zeroHomology (c (X 0)) :=
    isSMulRegular_iff_right_eq_zero_of_smul.2 fun y hy => (mul_eq_zero.1 hy).resolve_left fun h0 =>
      X_ne_zero (R := ℚ) (0 : Fin 1) (hc.1 (h0.trans (map_zero c).symm))
  refine one_ne_zero_zeroHomology_groundSemifree (k := ℚ) (hreg.of_flat ?_)
  have h0 : zeroHomologyMap φ (c (X 0)) = 0 := (hφ (X 0)).trans (by simp)
  change zeroHomologyMap φ (c (X 0)) • (1 : (groundSemifree ℚ).1.zeroHomology) =
    zeroHomologyMap φ (c (X 0)) • 0
  rw [h0, zero_smul, zero_smul]

end DerivedGeometry.DGExamples
