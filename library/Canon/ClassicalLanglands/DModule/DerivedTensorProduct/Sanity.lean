import Canon.ClassicalLanglands.DModule.DerivedTensorProduct
import Canon.ClassicalLanglands.DModule.BidifferentialBimodule.Sanity
import Canon.Lemmas.ClassicalLanglands.DModule.ExternalTensorFree
import Canon.Lemmas.FurtherNotions.DModuleExamples.DeltaTensor
import Canon.Lemmas.FurtherNotions.DModuleExamples.DiagonalTensor
import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorNatural
import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorSwap
import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorTor
import Mathlib.AlgebraicGeometry.Properties

/-!
# Tests for the derived tensor product over the functions

On a smooth scheme the functions are a unit, the tensor product is symmetric and associative, and
in degree zero it is the tensor product over the functions, of modules and of maps, where vector
fields act by the Leibniz rule. On flat complexes it is their tensor product, and on stalks its
cohomology is Tor over the local ring. It is the derived inverse image of the external product along
the diagonal, and commutes with derived inverse images. The delta module at the origin of the line
has a higher Tor with itself.

The tensor product of `D_X` with itself is in degree zero, where it is the sheaf of bidifferential
operators acted on by the free module, and it is not zero on a non-empty scheme: multiplication
is a non-zero section. The tensor product with zero is zero.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.DerivedTensorProductTests

open BidifferentialBimoduleTests

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- On the classes of complexes it is the derived tensor product of the tensor product over `k`. -/
theorem nonempty_derivedTensorProduct_Q
    (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) :
    letI := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
    Nonempty ((derivedTensorProduct X).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      (RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)).obj
        (DerivedCategory.Q.obj ((externalTensor X).obj (K, L)))) :=
  letI := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  ⟨(RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)).mapIso
    ((Localization.fac (externalTensor X ⋙ DerivedCategory.Q) (externalTensor_isInvertedBy X)
      (DerivedCategory.Q.prod DerivedCategory.Q)).app (K, L))⟩

/-- The tensor product of `D_X` with itself is in degree zero. -/
theorem nonempty_derivedTensorProduct_operators :
    Nonempty ((derivedTensorProduct X).obj (DerivedCategory.Q.obj (operatorsComplex X),
        DerivedCategory.Q.obj (operatorsComplex X)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((bidifferentialBimodule X).sheafTensorOnSheaves.obj
          (RelativeBimodule.freeModule (biOperatorSheaf X)))) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  obtain ⟨e₁⟩ := nonempty_derivedTensorProduct_Q X (operatorsComplex X) (operatorsComplex X)
  obtain ⟨e₂⟩ := nonempty_externalTensor_free X
  obtain ⟨e₃⟩ := RelativeBimodule.nonempty_derivedTensor_free (biConstantsHom X)
    (bidifferentialBimodule X)
  exact ⟨e₁ ≪≫ (RelativeBimodule.derivedTensor (biConstantsHom X)
    (bidifferentialBimodule X)).mapIso (DerivedCategory.Q.mapIso e₂ ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (SheafOfModules.{u} (biOperatorSheaf X)) 0).app
        (RelativeBimodule.freeModule (biOperatorSheaf X))).symm) ≪≫ e₃⟩

/-- The tensor product of `D_X` with itself is the sheaf of bidifferential operators, in degree
zero, on which vector fields act by the Leibniz rule. -/
theorem nonempty_derivedTensorProduct_operators_iso :
    Nonempty ((derivedTensorProduct X).obj (DerivedCategory.Q.obj (operatorsComplex X),
        DerivedCategory.Q.obj (operatorsComplex X)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (bidifferentialLeftModule X)) := by
  obtain ⟨e⟩ := nonempty_derivedTensorProduct_operators X
  obtain ⟨e'⟩ := RelativeBimodule.nonempty_sheafTensor_free_iso (bidifferentialBimodule X)
    (R := biOperatorSheaf X) (bidifferentialLeftModule X).isSheaf
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e'⟩

/-- The tensor product of `D_X` with itself is not zero in degree zero. -/
theorem not_isZero_derivedTensorProduct_operators [Nonempty X.left] :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj ((derivedTensorProduct X).obj
      (DerivedCategory.Q.obj (operatorsComplex X),
        DerivedCategory.Q.obj (operatorsComplex X)))) := by
  intro h
  obtain ⟨e⟩ := nonempty_derivedTensorProduct_operators X
  refine RelativeBimodule.not_isZero_sheafTensor_free (bidifferentialBimodule X)
    (bidifferentialLeftModule X).isSheaf (toBimodule (bidifferentialMul X ⊤)) ?_
    ((h.of_iso ((DerivedCategory.homologyFunctor _ 0).mapIso e.symm)).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm)
  intro h0
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨Classical.arbitrary X.left, trivial⟩⟩
  have e : (1 : Γ(X.left, ⊤)) = 0 := (one_mul (1 : Γ(X.left, ⊤))).symm.trans
    (congrArg (fun Φ : Bidifferential X ⊤ => Φ.1 ⟨⊤, le_rfl⟩ 1 1)
      (toBimodule_injective (h0.trans (map_zero ((toBidifferentialSheaf X).app (op ⊤)).hom).symm)))
  have := subsingleton_of_zero_eq_one e.symm
  exact not_nontrivial Γ(X.left, ⊤) inferInstance

/-- The tensor product of `D_X` with itself is zero outside degree zero. -/
theorem isZero_homology_derivedTensorProduct_operators (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj ((derivedTensorProduct X).obj
      (DerivedCategory.Q.obj (operatorsComplex X),
        DerivedCategory.Q.obj (operatorsComplex X)))) := by
  obtain ⟨e⟩ := nonempty_derivedTensorProduct_operators X
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso e)
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

/-- The tensor product with zero is zero. -/
theorem isZero_derivedTensorProduct_zero
    (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (h : (∀ p, IsZero (K.X p)) ∨ ∀ q, IsZero (L.X q)) :
    IsZero ((derivedTensorProduct X).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  obtain ⟨e⟩ := nonempty_derivedTensorProduct_Q X K L
  exact ((RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)).map_isZero
    (DerivedCategory.Q.map_isZero (isZero_externalTensor_of_isZero K L h))).of_iso e

section Stalks

open DerivedTensor (stalkObj)
open SatakePackage.LanglandsSatake TensorProduct

attribute [local instance] stalkFunctionModule

/-- The derived tensor product of two modules in degree zero, as a functor of both. -/
def tensorInDegreeZero :
    SheafOfModules.{u} (differentialOperatorSheaf X) ×
      SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (DerivedCategory.singleFunctor _ 0).prod (DerivedCategory.singleFunctor _ 0) ⋙
    derivedTensorProduct X ⋙ DerivedCategory.homologyFunctor _ 0

variable {X} {x : X.left}

variable (x) in
/-- For any two modules an additive bijection of the tensor product `M_x ⊗ N_x` over the local ring
with the stalk at `x` of the derived tensor product in degree zero. -/
def StalkEquivs : Type _ :=
  ∀ M N : SheafOfModules.{u} (differentialOperatorSheaf X),
    StalkProduct M N x ≃+ stalkObj ((tensorInDegreeZero X).obj (M, N)).val x

/-- The bijections are linear over the local ring. -/
def StalkEquivs.IsLinear (e : StalkEquivs x) : Prop :=
  ∀ M N (r : X.left.presheaf.stalk x) t, e M N (r • t) = stalkCoeff X x r • e M N t

/-- Vector fields near `x` act by the Leibniz rule. -/
def StalkEquivs.IsLeibniz (e : StalkEquivs x) : Prop :=
  ∀ (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) (hx : x ∈ U)
    (v : differentialOperatorsOn X U), IsVectorField v →
    ∀ (a : stalkObj M.val x) (b : stalkObj N.val x), operatorGerm X x hx v • e M N (a ⊗ₜ b) =
      e M N ((operatorGerm X x hx v • a) ⊗ₜ b) + e M N (a ⊗ₜ (operatorGerm X x hx v • b))

/-- Two maps of modules go to their tensor product. -/
def StalkEquivs.IsNatural (e : StalkEquivs x) : Prop :=
  ∀ {M M' N N'} (φ : M ⟶ M') (ψ : N ⟶ N') t,
    stalkLinearMap ((tensorInDegreeZero X).map ((φ, ψ) : (M, N) ⟶ (M', N'))) x (e M N t) =
      e M' N' (TensorProduct.map (stalkLinearMap φ x) (stalkLinearMap ψ x) t)

/-- **In degree zero it is the tensor product over the functions**, of modules and of maps, where
vector fields act by the Leibniz rule. -/
theorem exists_stalkEquivs [CharZero k] [Smooth X.hom] (x : X.left) :
    ∃ e : StalkEquivs x, e.IsLinear ∧ e.IsLeibniz ∧ e.IsNatural :=
  exists_stalk_equiv_of_natIso (nonempty_homology_derivedTensorProduct_iso_tensorModules X).some x

end Stalks

section Laws

variable [CharZero k] [Smooth X.hom]

/-- **The functions are a unit**: `M ⊗^L_{O_X} O_X` is `M`. -/
theorem nonempty_derivedTensorProduct_functions
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj M,
      (DerivedCategory.singleFunctor _ 0).obj (structureModule X)) ≅
        (DerivedCategory.singleFunctor _ 0).obj M) :=
  nonempty_derivedTensorProduct_structureModule_iso M

open DerivedTensor (stalkObj) in
open SatakePackage.LanglandsSatake TensorProduct in
attribute [local instance] stalkFunctionModule in
/-- **In degree zero it is the tensor product over the functions**: its stalk at `x` is `M_x ⊗ N_x`
over the local ring at `x`, where vector fields act by the Leibniz rule. -/
theorem exists_stalk_equiv (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left) :
    ∃ e : StalkProduct M N x ≃+ stalkObj ((DerivedCategory.homologyFunctor _ 0).obj
        ((derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj M,
          (DerivedCategory.singleFunctor _ 0).obj N))).val x,
      (∀ (r : X.left.presheaf.stalk x) t, e (r • t) = stalkCoeff X x r • e t) ∧
      ∀ (U : X.left.Opens) (hx : x ∈ U) (v : differentialOperatorsOn X U), IsVectorField v →
        ∀ (a : stalkObj M.val x) (b : stalkObj N.val x), operatorGerm X x hx v • e (a ⊗ₜ b) =
          e ((operatorGerm X x hx v • a) ⊗ₜ b) + e (a ⊗ₜ (operatorGerm X x hx v • b)) :=
  exists_stalk_equiv_derivedTensorProduct M N x

open DerivedTensor (stalkObj) in
open SatakePackage.LanglandsSatake TensorProduct in
attribute [local instance] stalkFunctionModule in
/-- **Two maps of modules go to their tensor product**: the stalks in degree zero are `M_x ⊗ N_x`
naturally in both modules. -/
theorem exists_stalk_equiv_natural (x : X.left) :
    ∃ e : ∀ M N : SheafOfModules.{u} (differentialOperatorSheaf X), StalkProduct M N x ≃+
        stalkObj ((DerivedCategory.homologyFunctor _ 0).obj ((derivedTensorProduct X).obj
          ((DerivedCategory.singleFunctor _ 0).obj M,
            (DerivedCategory.singleFunctor _ 0).obj N))).val x,
      (∀ M N (r : X.left.presheaf.stalk x) t, e M N (r • t) = stalkCoeff X x r • e M N t) ∧
      (∀ (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) (hx : x ∈ U)
        (v : differentialOperatorsOn X U), IsVectorField v →
        ∀ (a : stalkObj M.val x) (b : stalkObj N.val x),
          operatorGerm X x hx v • e M N (a ⊗ₜ b) =
            e M N ((operatorGerm X x hx v • a) ⊗ₜ b) + e M N (a ⊗ₜ (operatorGerm X x hx v • b))) ∧
      ∀ {M M' N N'} (φ : M ⟶ M') (ψ : N ⟶ N') (t : StalkProduct M N x),
        stalkLinearMap ((DerivedCategory.homologyFunctor _ 0).map ((derivedTensorProduct X).map
            ((DerivedCategory.singleFunctor _ 0).map φ,
              (DerivedCategory.singleFunctor _ 0).map ψ))) x (e M N t) =
          e M' N' (TensorProduct.map (stalkLinearMap φ x) (stalkLinearMap ψ x) t) :=
  exists_stalk_equiv_of_natIso (nonempty_homology_derivedTensorProduct_iso_tensorModules X).some x

open TensorAssociator SatakePackage.LanglandsSatake in
/-- **It is derived from the tensor product of complexes over the functions**: on complexes bounded
above, one of them with flat terms, it is their total tensor product, naturally in both. -/
theorem exists_natTrans_total :
    let E := externalTensor X ⋙
      (bidifferentialBimodule X).sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)
    ∃ η : DerivedCategory.Q.prod DerivedCategory.Q ⋙ derivedTensorProduct X ⟶
        E ⋙ DerivedCategory.Q,
      ∀ (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) (a b : ℤ),
        (∀ p, a < p → IsZero (K.X p)) → (∀ q, b < q → IsZero (L.X q)) →
        Nonempty (CochainComplex.TotalSplitting (tensorFunctor X) K L (E.obj (K, L))) ∧
          (HasFlatTerms K ∨ HasFlatTerms L → IsIso (η.app (K, L))) := by
  obtain ⟨η, h⟩ := exists_natTrans_tensorComplex X
  exact ⟨η, fun K L a b hK hL => ⟨⟨tensorSplitting K L hK hL⟩, h K L a b hK hL⟩⟩

open SatakePackage.ClassicalLanglands in
/-- **Its cohomology is Tor**: the stalk at `x` in degree `-n` is the `n`-th Tor of `M_x` and `N_x`
over the local ring at `x`. -/
theorem nonempty_stalk_iso_tor (M N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (x : X.left) (n : ℕ) :
    let S := stalkScalars (stalkCoeff X x)
    Nonempty (S.obj ((DerivedCategory.homologyFunctor _ (-n)).obj ((derivedTensorProduct X).obj
        ((DerivedCategory.singleFunctor _ 0).obj M, (DerivedCategory.singleFunctor _ 0).obj N))) ≅
      ((Tor _ n).obj (S.obj M)).obj (S.obj N)) :=
  nonempty_stalk_derivedTensorProduct_iso_tor x M N n

/-- **It is associative**, for objects bounded above. -/
theorem nonempty_derivedTensorProduct_assoc
    (M N P : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (a b c : ℤ) [M.IsLE a] [N.IsLE b] [P.IsLE c] :
    Nonempty ((derivedTensorProduct X).obj ((derivedTensorProduct X).obj (M, N), P) ≅
      (derivedTensorProduct X).obj (M, (derivedTensorProduct X).obj (N, P))) :=
  TensorAssociator.nonempty_derivedTensorProduct_assoc M N P a b c

/-- **It is the inverse image of the external product along the diagonal.** -/
theorem nonempty_derivedTensorProduct_diag
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ X)))]
    (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((derivedTensorProduct X).obj
        ((DerivedCategory.singleFunctor _ 0).obj M, (DerivedCategory.singleFunctor _ 0).obj N) ≅
      (derivedInverseImage (diag X)).obj ((DerivedCategory.singleFunctor _ 0).obj
        (((LanglandsSatake.externalProduct X X).obj M).obj N))) :=
  InverseImageTensor.nonempty_derivedTensorProduct_iso_diag X M N

/-- **It commutes with inverse images**, for objects bounded above. -/
theorem nonempty_derivedInverseImage_derivedTensorProduct {Z : Over (Spec (CommRingCat.of k))}
    [Smooth Z.hom] [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    (g : Z ⟶ X) (M N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (a b : ℤ) [M.IsLE a] [N.IsLE b] :
    Nonempty ((derivedInverseImage g).obj ((derivedTensorProduct X).obj (M, N)) ≅
      (derivedTensorProduct Z).obj
        ((derivedInverseImage g).obj M, (derivedInverseImage g).obj N)) :=
  InverseImageTensor.nonempty_derivedInverseImage_derivedTensorProduct g M N a b

omit [CharZero k] [Smooth X.hom]

/-- **It is symmetric.** -/
theorem nonempty_derivedTensorProduct_comm
    (M N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :
    Nonempty ((derivedTensorProduct X).obj (M, N) ≅ (derivedTensorProduct X).obj (N, M)) :=
  nonempty_derivedTensorProduct_swap X M N

/-- The tensor product of two modules has no cohomology in positive degrees. -/
theorem isZero_homology_of_pos (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (i : ℤ)
    (hi : 0 < i) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj ((derivedTensorProduct X).obj
      ((DerivedCategory.singleFunctor _ 0).obj M, (DerivedCategory.singleFunctor _ 0).obj N))) :=
  (isZero_homology_tensorResolution_externalModuleOfPair M N hi).of_iso
    (nonempty_homology_derivedTensorProduct_single_iso M N i).some

end Laws

section Line

open SatakeTheory.DModuleFunctors SatakePackage.LanglandsSatake

variable (k : Type u) [Field k] [CharZero k]

/-- The delta module `δ` at the origin of the line is not zero, and `δ ⊗_O δ` is zero. -/
theorem not_isZero_delta_and_isZero_tensor :
    ¬ IsZero (deltaLine k) ∧ IsZero (tensorOverFunctions (deltaLine k) (deltaLine k)) := by
  obtain ⟨e⟩ := nonempty_deltaLine_iso k
  exact ⟨fun h => not_isZero_principalParts_line k (h.of_iso e.symm),
    isZero_tensorOverFunctions_deltaLine k⟩

/-- **It has higher terms**: for the functions with poles at the origin of the line, modulo the
functions, the derived tensor square is the module itself in degree `-1`. -/
theorem nonempty_derivedTensorProduct_principalParts
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)))] :
    Nonempty ((derivedTensorProduct (affineLineOver k)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (principalParts (affineLineOver k) (lineFunction k)),
          (DerivedCategory.singleFunctor _ 0).obj
            (principalParts (affineLineOver k) (lineFunction k))) ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (principalParts (affineLineOver k) (lineFunction k)))⟦(1 : ℤ)⟧) := by
  have := smooth_affineLineOver k
  exact nonempty_derivedTensorProduct_self_iso (Iso.refl _)

/-- The same holds for the delta module: the derived tensor product of `δ` with itself is `δ` in
degree `-1`. -/
theorem nonempty_derivedTensorProduct_delta
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)))] :
    Nonempty ((derivedTensorProduct (affineLineOver k)).obj
        ((DerivedCategory.singleFunctor _ 0).obj (deltaLine k),
          (DerivedCategory.singleFunctor _ 0).obj (deltaLine k)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (deltaLine k))⟦(1 : ℤ)⟧) :=
  nonempty_derivedTensorProduct_deltaLine_iso k

end Line

section Point

attribute [local instance] HasDerivedCategory.standard

/-- On the point over `ℚ` the tensor product of `D` with zero is zero and with `D` is not. -/
theorem tensor_values_point :
    let P : Over (Spec (CommRingCat.of ℚ)) := Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj ((derivedTensorProduct P).obj
        (DerivedCategory.Q.obj (operatorsComplex P), DerivedCategory.Q.obj (operatorsComplex P)))) ∧
      IsZero ((derivedTensorProduct P).obj (DerivedCategory.Q.obj (operatorsComplex P),
        DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (HasZeroObject.zero' (SheafOfModules.{0} (differentialOperatorSheaf P))).zero))) := by
  intro P
  have : Nonempty P.left := inferInstanceAs (Nonempty (PrimeSpectrum ℚ))
  refine ⟨not_isZero_derivedTensorProduct_operators P,
    isZero_derivedTensorProduct_zero P _ _ (Or.inr fun q => ?_)⟩
  by_cases hq : q = 0
  · subst hq
    exact (isZero_zero _).of_iso (HomologicalComplex.singleObjXSelf _ _ _)
  · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hq

end Point

end ClassicalLanglands.DerivedTensorProductTests

end
