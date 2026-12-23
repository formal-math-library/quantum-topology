import Canon.ClassicalLanglands.DModule.Constants
import Canon.ClassicalLanglands.DModule.Dimension
import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FreeModule
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.SmoothCoordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferSections
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.RingHom.Smooth

/-!
# The pullback of functions in the transfer bimodule, and a point in the line

The pullback of functions along `f : X ⟶ Y` is a global section of `D_{X→Y}`, non-zero when `X`
is not empty, so the derived tensor product of `D_{X→Y}` with the free module is not zero and is
in degree zero. The origin of the affine line over `ℚ` is the example: a point of dimension zero
in a scheme of dimension one.

## Main definitions

* `ClassicalLanglands.rationalPoint`, `ClassicalLanglands.rationalLine`,
  `ClassicalLanglands.rationalOrigin`: the origin of the affine line over `ℚ`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

theorem pullbackOperator_ne_zero [Nonempty X.left] : pullbackOperator f ⊤ ≠ 0 := by
  intro h
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨Classical.arbitrary X.left, trivial⟩⟩
  have h' := congrArg (fun φ : (functionSetting f).operators ⊤ =>
    φ.1 ⟨(⊤, ⊤), le_rfl, fun _ _ => trivial⟩ (1 : Γ(Y.left, ⊤))) h
  exact one_ne_zero (α := Γ(X.left, ⊤))
    ((map_one (pullbackSections f (U := ⊤) (V := ⊤) fun _ _ => trivial)).symm.trans h')

/-- `D_{X→Y}` is a sheaf. -/
theorem functionSetting_isSheaf : (functionSetting f).presheaf.IsSheaf :=
  (functionSetting f).isSheaf
    (fun {U ι} T hT hcover x hx => by
      let s : ∀ i, Γ(X.left, T i) := fun i => x i
      obtain ⟨y, hy, huniq⟩ := X.left.sheaf.existsUnique_gluing' T U (fun i => homOfLE (hT i))
        hcover s fun i j => hx i j
      exact ⟨y, fun i => hy i, fun z hz => huniq z fun i => hz i⟩)
    (fun h h' n => restrictSections_restrictSections X h h' n)
    (fun m => restrictSections_self Y _ m)

section Field

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- `D_{X→Y} ⊗ D_Y` is not zero when `X` is not empty. -/
theorem not_isZero_transfer_free [Nonempty X.left] :
    ¬ IsZero ((transferBimodule f).sheafTensorOnSheaves.obj
      (RelativeBimodule.freeModule (differentialOperatorSheaf Y))) :=
  RelativeBimodule.not_isZero_sheafTensor_free (transferBimodule f)
    (functionSetting_isSheaf f) (pullbackOperator f ⊤) (pullbackOperator_ne_zero f)

end Field

section Line

/-- The point over `ℚ`. -/
abbrev rationalPoint : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))

/-- The affine line over `ℚ`. -/
abbrev rationalLine : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial Unit ℚ))))

/-- The origin of the line. -/
def rationalOrigin : rationalPoint ⟶ rationalLine :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (MvPolynomial.aeval (fun _ : Unit => (0 : ℚ))).toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext c
      simp)

theorem smoothOfRelativeDimension_rationalLine :
    SmoothOfRelativeDimension 1 rationalLine.hom := by
  change SmoothOfRelativeDimension 1 (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
  simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial ℚ Unit

instance smooth_rationalPoint : Smooth rationalPoint.hom :=
  inferInstanceAs (Smooth (𝟙 _))

instance smooth_rationalLine : Smooth rationalLine.hom :=
  have := smoothOfRelativeDimension_rationalLine
  SmoothOfRelativeDimension.smooth 1 _

instance quasiCompact_rationalPoint : QuasiCompact rationalPoint.hom :=
  inferInstanceAs (QuasiCompact (𝟙 _))

instance nonempty_rationalPoint : Nonempty rationalPoint.left :=
  inferInstanceAs (Nonempty (PrimeSpectrum ℚ))

theorem dimensionLocus_rationalPoint : dimensionLocus rationalPoint 0 = ⊤ := by
  have : SmoothOfRelativeDimension 0 rationalPoint.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of ℚ))))
  refine eq_top_iff.2 (le_sSup ?_)
  simpa using smoothOfRelativeDimension_comp (n := 0) (m := 0)
    (⊤ : rationalPoint.left.Opens).ι rationalPoint.hom

theorem dimensionLocus_rationalLine : dimensionLocus rationalLine 1 = ⊤ := by
  have := smoothOfRelativeDimension_rationalLine
  refine eq_top_iff.2 (le_sSup ?_)
  simpa using smoothOfRelativeDimension_comp (n := 0) (m := 1)
    (⊤ : rationalLine.left.Opens).ι rationalLine.hom

/-- The only part of the origin is that of dimensions zero and one. -/
theorem eq_of_mem_rationalOrigin {n m : ℕ} {x : rationalPoint.left}
    (hn : x ∈ dimensionLocus rationalPoint n)
    (hm : rationalOrigin.left x ∈ dimensionLocus rationalLine m) : n = 0 ∧ m = 1 := by
  have key : ∀ {Z : Over (Spec (CommRingCat.of ℚ))} {a b : ℕ} {z : Z.left},
      z ∈ dimensionLocus Z a → z ∈ dimensionLocus Z b → a = b := fun {Z a b z} ha hb => by
    obtain ⟨V, hV, hzV, hVa⟩ := exists_standardSmooth_of_mem_dimensionLocus ha
    exact (eq_of_mem_dimensionLocus hV hVa hzV hb).symm
  exact ⟨key hn (dimensionLocus_rationalPoint ▸ trivial),
    key hm (dimensionLocus_rationalLine ▸ trivial)⟩

end Line

end ClassicalLanglands
