import Canon.Lemmas.ClassicalLanglands.Picard.Functor.BundleClassMul
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ClassAt
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.GroupObj

/-!
# The group law of the Jacobian on classes on two charts

Taking the point of a class is multiplicative, so on points with values in an algebra the group
law of a scheme representing `Pic⁰` is the product of classes; the law is commutative.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.classAt_mul`, `classAt_one`, `classAt_mul_eq_homEquiv`.
* `AlgebraicGeometry.isCommMonObj_jacobianGrpObj`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite AlgebraicGeometry
open scoped MonObj

noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

namespace ClassicalLanglands.Picard.TwoChartCover

variable (C : TwoChartCover X.hom) (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
  {R : Type u} [CommRing R] [Algebra k R]

/-- The point of a product of classes is the product of their points. -/
theorem classAt_mul (a b : C.toTwoChartCurve.BundleClass R) :
    C.classAt x (a * b) =
      letI := picardGroup x (surjective_app_snd_left x) (specOver k R)
      C.classAt x a * C.classAt x b := by
  obtain ⟨L, rfl⟩ := C.bundleClass_surjective a
  obtain ⟨L', rfl⟩ := C.bundleClass_surjective b
  rw [← C.bundleClass_tensorObj L L' (L.2.tensorObj L'.2), classAt_bundleClass,
    classAt_bundleClass, classAt_bundleClass]
  exact classOf_tensorObj x (surjective_app_snd_left x) L L'

/-- The point of the trivial class is one. -/
theorem classAt_one :
    C.classAt x (1 : C.toTwoChartCurve.BundleClass R) =
      letI := picardGroup x (surjective_app_snd_left x) (specOver k R)
      1 := by
  rw [← C.bundleClass_unit (Scheme.LineBundle.trivial _).2, classAt_bundleClass]
  exact classOf_trivial x (surjective_app_snd_left x) _

/-- On points of the Jacobian the law is the product of classes. -/
theorem classAt_mul_eq_homEquiv {P : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor x 0).RepresentableBy P) (a b : specOver k R ⟶ P)
    (c c' : C.toTwoChartCurve.BundleClass R) (hc : C.classAt x c = (r.homEquiv a).1)
    (hc' : C.classAt x c' = (r.homEquiv b).1) :
    C.classAt x (c * c') = letI := jacobianGrpObj C x r; (r.homEquiv (a * b)).1 := by
  rw [classAt_mul, hc, hc']
  exact (homEquiv_mul C x r _ a b).symm

end ClassicalLanglands.Picard.TwoChartCover

namespace AlgebraicGeometry

open ClassicalLanglands.Picard

/-- The group law of a scheme representing `Pic⁰` is commutative. -/
theorem isCommMonObj_jacobianGrpObj (C : TwoChartCover X.hom)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {P : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor x 0).RepresentableBy P) :
    letI := jacobianGrpObj C x r
    IsCommMonObj P := by
  let := jacobianGrpObj C x r
  refine ⟨r.homEquiv.injective (Subtype.ext ?_)⟩
  have h : μ[P] = fst P P * snd P P := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  rw [h, comp_mul, show (β_ P P).hom ≫ fst P P = snd P P from braiding_hom_fst P P,
    show (β_ P P).hom ≫ snd P P = fst P P from braiding_hom_snd P P, homEquiv_mul, homEquiv_mul]
  exact @mul_comm _ (picardGroup x (surjective_app_snd_left x) (P ⊗ P)).toCommMagma _ _

end AlgebraicGeometry
