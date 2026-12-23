import Canon.DerivedGeometry.SchemePoints
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Points of the affine line

The points of the affine line over an algebra are its elements; in particular over a nonzero
algebra there are the two different points `0` and `1`.

## Main results

* `DerivedGeometry.exists_ne_points_affineLine`;
* `DerivedGeometry.nonempty_points_affineLine_equiv`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace DerivedGeometry

/-- Over a nonzero algebra the affine line has two different points. -/
theorem exists_ne_points_affineLine (k : Type u) [CommRing k] (R : CommAlgCat.{u} k) [Nontrivial R] :
    ∃ a b : ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Polynomial k))))).obj R, a ≠ b := by
  let pt (r : R) : (algSpec (CommRingCat.of k)).obj (op R) ⟶
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Polynomial k))) :=
    (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (X := Polynomial k) (Y := R) (Polynomial.aeval r)).op
  refine ⟨pt 0, pt 1, fun h => ?_⟩
  have h' := Spec.map_injective (congrArg CommaMorphism.left h)
  exact zero_ne_one ((Polynomial.aeval_X (0 : R)).symm.trans
    ((congrArg (fun φ : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of R => φ.hom Polynomial.X) h').trans
      (Polynomial.aeval_X (1 : R))))

/-- The points of the affine line over an algebra are its elements. -/
theorem nonempty_points_affineLine_equiv (k : Type u) [CommRing k]
    (R : CommAlgCat.{u} (CommRingCat.of k)) :
    Nonempty (((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of (CommRingCat.of k) (Polynomial k))))).obj R ≃ R) :=
  ⟨algSpec.fullyFaithful.homEquiv.symm.trans
    ((Quiver.Hom.opEquiv (V := CommAlgCat.{u} (CommRingCat.of k))).symm.trans
      { toFun := fun φ => φ.hom Polynomial.X
        invFun := fun r => CommAlgCat.ofHom (Polynomial.aeval r)
        left_inv := fun φ => CommAlgCat.hom_ext (Polynomial.algHom_ext (Polynomial.aeval_X _))
        right_inv := fun r => Polynomial.aeval_X r })⟩

end DerivedGeometry
