import Canon.AlgebraicGeometry.DModule.ShriekTensor
import Canon.ClassicalLanglands.DModule.Duality.Sanity
import Canon.ClassicalLanglands.DModule.InverseImage.Sanity
import Canon.Lemmas.ComplementaryLemmas.ShriekTensor.DeltaLine
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackTriangulated
import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.FurtherNotions.DModuleExamples.DerivedTensorUnit
import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorSwap

/-!
# Tests for the extraordinary tensor product of D-modules

On a smooth scheme of dimension `n` the product `M ⊗^! N` of two modules is their derived tensor
product over the functions, moved to degree `n`. So `M ⊗^! O` is `M` in degree `n`, and the product
is symmetric. For the delta module `δ` at the origin of the line the two shifts cancel: `δ ⊗^! δ`
is `δ`.

The internal Hom from the functions to a module is the module in degree `n`. On the line the
internal Hom from `δ` to the functions is `δ` in degree one, and from `δ` to `δ` it is `δ`.
-/

namespace ComplementaryLemmas.ShriekTensorTests

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  SatakeTheory.DModuleFunctors

section General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [QuasiCompact X.hom] [Nonempty X.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The product of two modules is their derived tensor product over the functions**, moved to the
degree of the dimension. The modules may stand in any degrees. -/
theorem nonempty_shriekTensor_iso {n : ℕ} (hn : dimensionLocus X n = ⊤) (a b : ℤ) {c : ℤ}
    (h : a + b + n = c) (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty (((shriekTensor X).obj ((DerivedCategory.singleFunctor _ a).obj M)).obj
        ((DerivedCategory.singleFunctor _ b).obj N) ≅
      ((derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj M,
        (DerivedCategory.singleFunctor _ 0).obj N))⟦-c⟧) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ X)))
  have := smooth_square X
  have h₂ : dimensionLocus (X ⨯ X) (n + n) = ⊤ :=
    eq_top_iff.2 fun z _ => LanglandsSatake.mem_dimensionLocus_prod
      (hn.ge (TopologicalSpace.Opens.mem_top ((prod.fst : X ⨯ X ⟶ X).left z)))
      (hn.ge (TopologicalSpace.Opens.mem_top ((prod.snd : X ⨯ X ⟶ X).left z)))
  let e := ShriekTensor.derivedExternalProductSingle X X (rfl : a + b = a + b) M N ≪≫
    (((DerivedCategory.singleFunctors _).shiftIso (-(a + b)) (a + b) 0 (by simp)).app
      (((LanglandsSatake.externalProduct X X).obj M).obj N)).symm
  obtain ⟨p⟩ := InverseImageTests.shriekPullback_of_dimension (diag X) n (n + n) hn h₂
  obtain ⟨t⟩ := InverseImageTensor.nonempty_derivedTensorProduct_iso_diag X M N
  exact ⟨(shriekPullback (diag X)).mapIso e ≪≫
    ((shriekPullback (diag X)).commShiftIso (-(a + b))).app _ ≪≫
    (shiftFunctor _ (-(a + b))).mapIso (p.app _ ≪≫ (shiftFunctor _ _).mapIso t.symm) ≪≫
    ((shiftFunctorAdd' _ _ _ (-c) (by omega)).app _).symm⟩

/-- **The functions in minus the degree of the dimension are a unit.** -/
theorem nonempty_shriekTensor_functions {n : ℕ} (hn : dimensionLocus X n = ⊤)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty (((shriekTensor X).obj ((DerivedCategory.singleFunctor _ 0).obj M)).obj
        ((DerivedCategory.singleFunctor _ (-n)).obj (structureModule X)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M) := by
  obtain ⟨a⟩ := nonempty_shriekTensor_iso hn 0 (-n) (c := 0) (by simp) M (structureModule X)
  obtain ⟨b⟩ := nonempty_derivedTensorProduct_structureModule_iso M
  exact ⟨a ≪≫ (shiftFunctor _ (-0 : ℤ)).mapIso b ≪≫ (shiftFunctorZero' _ _ neg_zero).app _⟩

/-- **The product of two modules is symmetric.** -/
theorem nonempty_shriekTensor_comm {n : ℕ} (hn : dimensionLocus X n = ⊤) (a b : ℤ)
    (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty (((shriekTensor X).obj ((DerivedCategory.singleFunctor _ a).obj M)).obj
        ((DerivedCategory.singleFunctor _ b).obj N) ≅
      ((shriekTensor X).obj ((DerivedCategory.singleFunctor _ b).obj N)).obj
        ((DerivedCategory.singleFunctor _ a).obj M)) := by
  obtain ⟨e⟩ := nonempty_shriekTensor_iso hn a b rfl M N
  obtain ⟨e'⟩ := nonempty_shriekTensor_iso hn b a (by rw [add_comm b a]) N M
  obtain ⟨s⟩ := nonempty_derivedTensorProduct_swap X ((DerivedCategory.singleFunctor _ 0).obj M)
    ((DerivedCategory.singleFunctor _ 0).obj N)
  exact ⟨e ≪≫ (shiftFunctor _ _).mapIso s ≪≫ e'.symm⟩

/-- **The internal Hom from the functions to a module is the module in the degree of the
dimension.** -/
theorem nonempty_internalHomDModule_functions [IsAlgClosed k] (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (F : (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).FullSubcategory)
    (hF : F.obj = (DerivedCategory.singleFunctor _ 0).obj (structureModule X)) :
    Nonempty (((internalHomDModule X).obj (op F)).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦-(n : ℤ)⟧) := by
  obtain ⟨a⟩ := DualityTests.nonempty_duality_functions (X := X) n
  obtain ⟨b⟩ := nonempty_shriekTensor_iso (DimensionTests.dimensionLocus_eq_top (X := X) n) 0 0
    (c := n) (by simp) (structureModule X) M
  obtain ⟨c⟩ := nonempty_derivedTensorProduct_structureModule_left_iso M
  exact ⟨((shriekTensor X).mapIso ((duality X).mapIso (eqToIso hF.symm).op ≪≫ a)).app _ ≪≫ b ≪≫
    (shiftFunctor _ _).mapIso c⟩

/-- **The internal Hom from the operators to a module** is, in a chart, their tensor product over
the functions: the shifts of the duality and of the product cancel. -/
theorem nonempty_internalHomDModule_operators {n : ℕ} (hX : IsAffineOpen (⊤ : X.left.Opens))
    (c : letI := sectionsAlgebra (X := X) ⊤; CoordinateSystem k Γ(X.left, ⊤) (Fin n))
    (hn : dimensionLocus X n = ⊤) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (F : (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).FullSubcategory)
    (hF : F.obj = (DerivedCategory.singleFunctor _ 0).obj
      (SheafOfModules.unit (differentialOperatorSheaf X))) :
    Nonempty (((internalHomDModule X).obj (op F)).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (differentialOperatorSheaf X)),
          (DerivedCategory.singleFunctor _ 0).obj M)) := by
  obtain ⟨a⟩ := DualityTests.nonempty_duality_chart X hX c hn
  obtain ⟨b⟩ := nonempty_shriekTensor_iso hn (-n) 0 (c := 0) (by simp)
    (SheafOfModules.unit (differentialOperatorSheaf X)) M
  let e := eqToIso hF ≪≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).app _
  exact ⟨((shriekTensor X).mapIso ((duality X).mapIso e.symm.op ≪≫ a)).app _ ≪≫ b ≪≫
    (shiftFunctorZero' _ _ neg_zero).app _⟩

end General

section Line

variable (k : Type u) [Field k] [CharZero k]

/-- **For the delta module `δ` at the origin of the line, `δ ⊗^! δ` is `δ`.** -/
theorem nonempty_shriekTensor_delta
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)))] :
    Nonempty (((shriekTensor (affineLineOver k)).obj
        ((DerivedCategory.singleFunctor _ 0).obj (deltaLine k))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (deltaLine k)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (deltaLine k)) := by
  have := smoothOfRelativeDimension_affineLineOver (k := k)
  obtain ⟨a⟩ := nonempty_shriekTensor_iso (DimensionTests.dimensionLocus_eq_top
    (X := affineLineOver k) 1) 0 0 (c := 1) (by simp) (deltaLine k) (deltaLine k)
  obtain ⟨b⟩ := nonempty_derivedTensorProduct_deltaLine_iso k
  exact ⟨a ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso b ≪≫ shiftShiftNeg _ (1 : ℤ)⟩

/-- **The internal Hom from `δ` to the functions is `δ` in degree one, and to `δ` it is `δ`.** -/
theorem nonempty_internalHomDModule_delta [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (F : (DerivedCategory.boundedHomologyIn
      (IsCoherentDModule (X := affineLineOver k))).FullSubcategory)
    (hF : F.obj = (DerivedCategory.singleFunctor _ 0).obj (deltaLine k)) :
    let H := (internalHomDModule (affineLineOver k)).obj (op F)
    Nonempty (H.obj ((DerivedCategory.singleFunctor _ (-1)).obj (structureModule _)) ≅
        (DerivedCategory.singleFunctor _ 0).obj (deltaLine k)) ∧
      Nonempty (H.obj ((DerivedCategory.singleFunctor _ 0).obj (deltaLine k)) ≅
        (DerivedCategory.singleFunctor _ 0).obj (deltaLine k)) := by
  have := smoothOfRelativeDimension_affineLineOver (k := k)
  obtain ⟨a⟩ := (isHolonomic_and_duality_deltaLine k).2
  obtain ⟨b⟩ := nonempty_shriekTensor_functions (DimensionTests.dimensionLocus_eq_top
    (X := affineLineOver k) 1) (deltaLine k)
  obtain ⟨c⟩ := nonempty_shriekTensor_delta k
  let e := (shriekTensor (affineLineOver k)).mapIso
    ((duality (affineLineOver k)).mapIso (eqToIso hF.symm).op ≪≫ a)
  exact ⟨⟨e.app _ ≪≫ b⟩, ⟨e.app _ ≪≫ c⟩⟩

end Line

section AlgebraicNumbers

attribute [local instance] HasDerivedCategory.standard

/-- On the line over the algebraic numbers `δ ⊗^! δ` is `δ`. -/
theorem nonempty_shriekTensor_delta_algebraic :
    Nonempty (((shriekTensor (affineLineOver (AlgebraicClosure ℚ))).obj
        ((DerivedCategory.singleFunctor _ 0).obj (deltaLine (AlgebraicClosure ℚ)))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (deltaLine (AlgebraicClosure ℚ))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (deltaLine (AlgebraicClosure ℚ))) :=
  nonempty_shriekTensor_delta _

/-- There the internal Hom from `δ` to itself is `δ`. -/
theorem nonempty_internalHomDModule_delta_algebraic
    (F : (DerivedCategory.boundedHomologyIn
      (IsCoherentDModule (X := affineLineOver (AlgebraicClosure ℚ)))).FullSubcategory)
    (hF : F.obj = (DerivedCategory.singleFunctor _ 0).obj (deltaLine (AlgebraicClosure ℚ))) :
    Nonempty (((internalHomDModule (affineLineOver (AlgebraicClosure ℚ))).obj (op F)).obj
        ((DerivedCategory.singleFunctor _ 0).obj (deltaLine (AlgebraicClosure ℚ))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (deltaLine (AlgebraicClosure ℚ))) :=
  (nonempty_internalHomDModule_delta _ F hF).2

end AlgebraicNumbers

end

end ComplementaryLemmas.ShriekTensorTests
