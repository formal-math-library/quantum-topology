import Canon.ClassicalLanglands.Picard.Statements
import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Assembly
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ProjectiveAllDegrees
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Generation
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.GroupClasses
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.GroupObj
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.PointMap
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.CurveCohomology
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.DegreeSplit

/-!
# The Picard stack and the Jacobian of a curve: proof
-/

universe w₁ w₂ u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open ClassicalLanglands ClassicalLanglands.Picard ClassicalLanglands.CurveBridge AlgebraicSet
  CurveField

namespace AlgebraicGeometry

/-- The Picard stack and the Jacobian of a smooth projective curve.

Route: representability of each `Pic^d` by affine charts on a cover of the curve by two affines
(`ClassicalLanglands.Picard.TwoChartCover.exists_picardScheme`, in place of the symmetric products
of Milne, III §4); the degree by the Euler characteristic, that is Riemann-Roch
(`TwoChartCover.hasLineDegree_iff`); the map `y ↦ 𝒪(y - x)` by representability, as in Milne, III
1.7, on each of the two affines (`TwoChartCover.exists_pointMap`); properness and connectedness as
the image of a power of the curve (`TwoChartCover.isProper_and_connectedSpace`); projectivity from
classes of degree at least `3g` and translations (`TwoChartCover.isProjectiveOver_toUnit`, in place
of Milne, I 6.4); the stack by classes and restrictions along the point
(`TwoChartCover.picardStack_isEquivalentTo_sigma`); the dimension by smoothness
(`topologicalKrullDim_eq_of_smoothOfRelativeDimension`, in place of Milne, 2.1); autoduality through
the determinant of cohomology in place of the theta divisor (Milne, 6.6)
(`Autoduality.exists_isDualAbelianVariety_jacobian`). -/
theorem picardStack_jacobian_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    [HasDerivedCategory.{w₁} X.left.Modules]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))] :
    ∃ (P : ℤ → Over (Spec (CommRingCat.of k))) (U : ∀ d, RigidifiedLineBundle x (P d)),
      (∀ d, (∃ r : (picardDegreeFunctor x d).RepresentableBy (P d),
          (r.homEquiv (𝟙 (P d))).1 = Quotient.mk'' (U d)) ∧
        Smooth (P d).hom ∧ IsProjectiveOver (toUnit (P d)) ∧ ConnectedSpace (P d).left) ∧
      (picardStack X).IsEquivalentTo
        (Pseudofunctor.discreteProd (yoneda.obj (∐ P)) (classifyingStackGm _)) ∧
      ∃ (_ : GrpObj (P 0)) (_ : IsAbelianVariety (P 0)),
        (∀ (S : Over (Spec (CommRingCat.of k))) (a b : S ⟶ P 0),
          Nonempty ((Scheme.Modules.pullback (X ◁ (a * b)).left).obj (U 0).bundle.1 ≅
            Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj (U 0).bundle.1)
              ((Scheme.Modules.pullback (X ◁ b).left).obj (U 0).bundle.1))) ∧
        topologicalKrullDim (P 0).left =
          (Module.finrank (CommRingCat.of k)
            (Scheme.Modules.cohomologyModule X.hom
              (SheafOfModules.unit X.left.ringCatSheaf) 1) : ℕ) ∧
        ∃ f : X ⟶ P 0,
          (∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
            Nonempty (Scheme.Modules.tensorObj
                ((Scheme.Modules.pullback (X ◁ (y ≫ f)).left).obj (U 0).bundle.1)
                (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
              Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left)) ∧
          (∀ f' : X ⟶ P 0,
            (∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
              Nonempty (Scheme.Modules.tensorObj
                ((Scheme.Modules.pullback (X ◁ (y ≫ f')).left).obj (U 0).bundle.1)
                  (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
                Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left)) → f' = f) ∧
          ∃ (D : Over (Spec (CommRingCat.of k))) (_ : GrpObj D)
            (Q : RigidifiedLineBundle η[P 0] D),
            IsDualAbelianVariety (P 0) D Q ∧ Q.IsTensorLaw ∧ IsAbelianVariety D ∧
              ∃ φ : D ≅ P 0, IsMonHom φ.hom ∧
                ∀ (S : Over (Spec (CommRingCat.of k))) (a : S ⟶ D),
                  Nonempty ((Scheme.Modules.pullback (X ◁ (a ≫ φ.hom)).left).obj (U 0).bundle.1 ≅
                    (Scheme.Modules.pullback (f ▷ S).left).obj
                      ((Scheme.Modules.pullback (P 0 ◁ a).left).obj Q.bundle.1)) := by
  obtain ⟨C⟩ : Nonempty (TwoChartCover X.hom) := by
    have := CurveBridge.isIntegral X.hom
    let _ := functionFieldAlgebra X.hom
    have := isCurveField X.hom
    obtain ⟨u, hu⟩ := exists_transcendental (k := k) (K := X.left.functionField)
    exact ⟨(exists_twoChartCover X.hom hu).choose⟩
  choose P r j hj hcov hju hsm using fun d : ℤ ↦ C.exists_picardScheme x (d := d)
  let U : ∀ d, RigidifiedLineBundle x (P d) := fun d ↦
    Quotient.out (s := RigidifiedLineBundle.setoid x (P d)) ((r d).homEquiv (𝟙 (P d))).1
  have hU : ∀ d, ((r d).homEquiv (𝟙 (P d))).1 = Quotient.mk'' (U d) := fun d ↦
    (Quotient.out_eq _).symm
  have hsmooth : ∀ d, Smooth (P d).hom := fun d ↦
    have := hsm d
    SmoothOfRelativeDimension.smooth (n := (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  have hne : Nonempty (P 0).left := ⟨((r 0).homEquiv.symm
    (⟨C.classAt x (1 : C.toTwoChartCurve.BundleClass k), (C.classAt_mem_iff x _ 0).2
      fun K _ _ _ _ ↦ by rw [map_one, add_zero]⟩ :
      (picardDegreeFunctor x 0).obj (op (specOver k k)))).left (IsLocalRing.closedPoint k)⟩
  let grp : GrpObj (P 0) := jacobianGrpObj C x (r 0)
  obtain ⟨f, hf⟩ := C.exists_pointMap x (r 0)
  obtain ⟨hproper, hconn⟩ : IsProper (P 0).hom ∧ ConnectedSpace (P 0).left :=
    have := hsmooth 0
    C.isProper_and_connectedSpace x f (r 0)
      (fun a b c c' hc hc' ↦ C.classAt_mul_eq_homEquiv x (r 0) a b c c' hc hc') hf
  have hav : IsAbelianVariety (P 0) :=
    have := hsmooth 0
    have := GeometricallyReduced.of_smooth (P 0).hom
    have : IsAlgebraicVariety (P 0).hom := {}
    have : IsGroupVariety (P 0) := {}
    { connectedSpace := hconn }
  refine ⟨P, U, fun d ↦ ⟨⟨r d, hU d⟩, hsmooth d, C.isProjectiveOver_toUnit x (r 0) (r d),
      C.connectedSpace_of_representableBy x (r 0) (r d)⟩,
    C.picardStack_isEquivalentTo_sigma x P r, grp, hav,
    nonempty_pullback_mul_iso C x (r 0) (hU 0), ?_, f,
    C.nonempty_tensor_idealModule_iso x (r 0) hf (hU 0),
    C.eq_of_forall_point_comp_eq x (r 0) hf (hU 0), ?_⟩
  · rw [C.finrank_cohomologyModule_unit]
    have := hsm 0
    exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (P 0).hom _
  · have := isCommMonObj_jacobianGrpObj C x (r 0)
    exact Autoduality.exists_isDualAbelianVariety_jacobian C f (r 0) (hU 0) (hj 0) (hju 0)
      (nonempty_pullback_mul_iso C x (r 0) (hU 0))
      (C.nonempty_tensor_idealModule_iso x (r 0) hf (hU 0))

end AlgebraicGeometry
