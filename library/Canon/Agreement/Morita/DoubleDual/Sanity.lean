/-
Tests for the double dual.
-/
import Canon.Agreement.Morita.DoubleDual.Monoidal
import Canon.Agreement.Morita.DoubleDual.Evaluation.Sanity
import Canon.Lemmas.Agreement.Morita.CentreDualFusion
import Canon.Lemmas.Agreement.Morita.DoubleDualExamples
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.VecG.CarryNotSelfDual
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.TensorCat.Invertible.Sanity
import Canon.TensorCat.VecG.Sanity

/-!
# Tests for the double dual

* Evaluation is bilinear; for fusion categories `M` is exact over its dual, and the double dual
  is tensor equivalent to the category and is fusion.
* The double dual: its objects are all right exact linear functors with a module structure over
  `C*_M`, its tensor product applies the second factor first, its unit is the identity, and its
  morphisms commute with the constraints.
* Examples: the carry category, not equivalent to its opposite, is its own double dual; for the
  representations of the symmetric group on three letters the double dual is not
  pointed and the dual is; the images of two transpositions compose in the order of the product;
  for rational vector spaces the unit constraint fixes the vectors of the line; for the regular
  action the internal Hom over the dual is a right multiplication.
* Non-examples: a nonzero constant functor underlies no object of the double dual; neither does,
  for vector
  spaces graded by a nonabelian group, right multiplication by a homogeneous line.
-/

namespace RefAgreement.DoubleDualSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open doubleDualCat (toModuleEnd)

universe w v₁ u₁ v₂ u₂ v u

section Evaluation

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

variable [Preadditive C] [Linear k C] [ActionLinear k C M]

/-- The evaluation action is bilinear on morphisms. -/
theorem bilinear_evaluation :
    letI := evaluationAction k C M
    ActionLinear k (ModuleEnd k C M) M :=
  actionLinear_evaluationAction k C M

end Evaluation

section Exact

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  [TensorCat.IsSemisimple M] [MonoidalLeftAction C M] [ActionLinear k C M]

omit [MonoidalLinear k C] in
/-- For a fusion category and an indecomposable semisimple module category, evaluation makes `M`
an exact module category over the dual category. -/
theorem isExact_evaluation (hM : IsIndecomposableModuleCategory C M) :
    letI := evaluationAction k C M
    IsExactModuleCategory k (ModuleEnd k C M) M := by
  have := isFusion_moduleEnd k C M hM
  let _ := evaluationAction k C M
  have := actionLinear_evaluationAction k C M
  exact isExactModuleCategory_of_isSemisimple k (ModuleEnd k C M) M

/-- The double dual theorem as a property: for a fusion category and an indecomposable semisimple
module category the double dual is tensor equivalent to the category, and so is a fusion
category too. -/
theorem isTensorEquivalent_and_isFusion_doubleDual
    (hM : IsIndecomposableModuleCategory C M) :
    IsTensorEquivalent k C (doubleDualCat k C M) ∧ IsFusion k (doubleDualCat k C M) :=
  ⟨isTensorEquivalent_doubleDualCat k C M hM, isFusion_doubleDualCat k C M hM⟩

end Exact

section DoubleDual

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- Reading the double dual as module endofunctors over the dual category loses nothing. -/
theorem bijective_toModuleEnd :
    letI := evaluationAction k C M
    Function.Bijective (toModuleEnd k C M).obj ∧
      ∀ Φ Ψ : doubleDualCat k C M, Function.Bijective
        ((toModuleEnd k C M).map : (Φ ⟶ Ψ) → ((toModuleEnd k C M).obj Φ ⟶ _)) :=
  ⟨Function.bijective_id, fun _ _ => Function.bijective_id⟩

/-- The tensor product is composition, the second factor applied first, and the unit is the
identity functor. -/
theorem toFunctor_tensor (Φ Ψ : doubleDualCat k C M) :
    letI := evaluationAction k C M
    ((toModuleEnd k C M).obj (Φ ⊗ Ψ)).toFunctor =
        ((toModuleEnd k C M).obj Ψ).toFunctor ⋙ ((toModuleEnd k C M).obj Φ).toFunctor ∧
      ((toModuleEnd k C M).obj (𝟙_ (doubleDualCat k C M))).toFunctor = 𝟭 M :=
  ⟨rfl, rfl⟩

/-- The associativity and unit constraints of the double dual have identity components, as
composition of functors is strict. -/
theorem natTrans_constraints (Φ Ψ Ω : doubleDualCat k C M) (m : M) :
    letI := evaluationAction k C M
    (ModuleEnd.natTrans ((toModuleEnd k C M).map (α_ Φ Ψ Ω).hom)).app m =
        𝟙 (((toModuleEnd k C M).obj ((Φ ⊗ Ψ) ⊗ Ω)).toFunctor.obj m) ∧
      (ModuleEnd.natTrans ((toModuleEnd k C M).map (λ_ Φ).hom)).app m =
        𝟙 (((toModuleEnd k C M).obj Φ).toFunctor.obj m) ∧
      (ModuleEnd.natTrans ((toModuleEnd k C M).map (ρ_ Φ).hom)).app m =
        𝟙 (((toModuleEnd k C M).obj Φ).toFunctor.obj m) :=
  ⟨rfl, rfl, rfl⟩

/-- A morphism of the double dual commutes, at every module endofunctor `F`, with the constraints
that exchange `F` with its source and with its target. -/
theorem natTrans_comm {Φ Ψ : doubleDualCat k C M} (f : Φ ⟶ Ψ) (F : ModuleEnd k C M) (m : M) :
    letI := evaluationAction k C M
    δₗ ((toModuleEnd k C M).obj Φ).toFunctor F m ≫
        F.toFunctor.map ((ModuleEnd.natTrans ((toModuleEnd k C M).map f)).app m) =
      (ModuleEnd.natTrans ((toModuleEnd k C M).map f)).app (F.toFunctor.obj m) ≫
        δₗ ((toModuleEnd k C M).obj Ψ).toFunctor F m :=
  letI := evaluationAction k C M
  ModuleEnd.δₗ_natTrans ((toModuleEnd k C M).map f) F m

/-- Non-example. A constant functor at an object that is not zero underlies no object. -/
theorem not_exists_toFunctor_eq_const (m : M) (hm : 𝟙 m ≠ 0) :
    letI := evaluationAction k C M
    ¬ ∃ Φ : doubleDualCat k C M,
      ((toModuleEnd k C M).obj Φ).toFunctor = (Functor.const M).obj m := by
  let _ := evaluationAction k C M
  rintro ⟨Φ, hΦ⟩
  have h : ((Functor.const M).obj m).Additive :=
    hΦ ▸ ((toModuleEnd k C M).obj Φ).additive
  exact hm (h.map_add (X := m) (Y := m) (f := 0) (g := 0) |> left_eq_add.mp)

/-- An endofunctor that does not commute with some object of the dual category `C*_M` underlies
no object of the double dual. -/
theorem not_exists_toFunctor_of_not_commute (G : M ⥤ M) (F : ModuleEnd k C M) (m : M)
    (h : IsEmpty (G.obj (F.toFunctor.obj m) ≅ F.toFunctor.obj (G.obj m))) :
    letI := evaluationAction k C M
    ¬ ∃ Φ : doubleDualCat k C M, ((toModuleEnd k C M).obj Φ).toFunctor = G := by
  let _ := evaluationAction k C M
  rintro ⟨Φ, rfl⟩
  exact h.false
    { hom := δₗ ((toModuleEnd k C M).obj Φ).toFunctor F m
      inv := μₗ ((toModuleEnd k C M).obj Φ).toFunctor F m
      hom_inv_id := δₗ_comp_μₗ _ F m
      inv_hom_id := μₗ_comp_δₗ _ F m }

end DoubleDual

section Graded

/-- The rational vector spaces graded by the symmetric group on three letters. -/
abbrev vecS3 : Type 1 :=
  VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)

/-- Non-example. For the rational vector spaces graded by the symmetric group on three letters,
acting on themselves, right multiplication by a transposition is in the dual category and
underlies no object of the double dual: it does not commute with right multiplication by another
transposition. -/
theorem not_exists_toFunctor_tensorRight_perm :
    haveI : IsTensor ℚ vecS3 := VecG.isFusion.toIsTensor
    letI := evaluationAction ℚ vecS3 vecS3
    (∃ F : ModuleEnd ℚ vecS3 vecS3,
        F.toFunctor = tensorRight (VecG.single ℚ 1 (Equiv.swap 0 1))) ∧
      ¬ ∃ Φ : doubleDualCat ℚ vecS3 vecS3,
        ((toModuleEnd ℚ _ _).obj Φ).toFunctor =
          tensorRight (VecG.single ℚ 1 (Equiv.swap 0 1)) := by
  have : IsTensor ℚ vecS3 := VecG.isFusion.toIsTensor
  obtain ⟨hr⟩ := IsMultitensor.rigid (k := ℚ) (C := vecS3)
  have : ∀ Z : vecS3, PreservesFiniteColimits (tensorRight Z) := preservesFiniteColimits_tensorRight
  refine ⟨⟨rightMul ℚ _ (VecG.single ℚ 1 (Equiv.swap 0 1)), rfl⟩,
    not_exists_toFunctor_of_not_commute ℚ _ _ _
      (rightMul ℚ _ (VecG.single ℚ 1 (Equiv.swap 1 2))) (𝟙_ vecS3)
      ⟨fun e => VecGSanity.not_iso_tensor_swap_perm.false ?_⟩⟩
  exact whiskerRightIso (λ_ _).symm _ ≪≫ e.symm ≪≫ whiskerRightIso (λ_ _) _

/-- In the double dual of the same category the composite of the images of two transpositions
depends on their order. -/
theorem toFunctor_tensor_comm_ne_perm :
    haveI : IsTensor ℚ vecS3 := VecG.isFusion.toIsTensor
    letI := evaluationAction ℚ vecS3 vecS3
    IsEmpty
      (((toModuleEnd ℚ vecS3 vecS3).obj
          ((canonicalActionFunctor ℚ vecS3 vecS3).obj (VecG.single ℚ 1 (Equiv.swap 0 1)) ⊗
            (canonicalActionFunctor ℚ vecS3 vecS3).obj
              (VecG.single ℚ 1 (Equiv.swap 1 2)))).toFunctor.obj
          (𝟙_ vecS3) ≅
        VecG.single ℚ 1 (Equiv.swap 1 2) ⊗ VecG.single ℚ 1 (Equiv.swap 0 1)) :=
  ⟨fun e => VecGSanity.not_iso_tensor_swap_perm.false
    ((whiskerLeftIso _ (ρ_ _)).symm ≪≫ e)⟩

/-- The composite of the images of two transpositions has their product, in that order, as its
value at the unit object. -/
theorem toFunctor_tensor_perm_iso :
    haveI : IsTensor ℚ vecS3 := VecG.isFusion.toIsTensor
    letI := evaluationAction ℚ vecS3 vecS3
    Nonempty
      (((toModuleEnd ℚ vecS3 vecS3).obj
          ((canonicalActionFunctor ℚ vecS3 vecS3).obj (VecG.single ℚ 1 (Equiv.swap 0 1)) ⊗
            (canonicalActionFunctor ℚ vecS3 vecS3).obj
              (VecG.single ℚ 1 (Equiv.swap 1 2)))).toFunctor.obj
          (𝟙_ vecS3) ≅
        VecG.single ℚ 1 (Equiv.swap 0 1) ⊗ VecG.single ℚ 1 (Equiv.swap 1 2)) :=
  ⟨whiskerLeftIso _ (ρ_ _)⟩

end Graded

section Carry

open groupCohomology

/-- The complex vector spaces graded by the group of order three, with the carry cocycle. -/
abbrev vecCarry : Type 1 :=
  VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)

/-- Example. The carry category is tensor equivalent to its double dual with respect to itself;
it is not equivalent to its opposite, so this tells the two orders of composition apart. -/
theorem isTensorEquivalent_doubleDualCat_carry :
    IsTensorEquivalent ℂ vecCarry (doubleDualCat ℂ vecCarry vecCarry) :=
  haveI : IsFusion ℂ vecCarry := VecG.isFusion
  isTensorEquivalent_doubleDualCat_self ℂ vecCarry

end Carry

section Fibre

attribute [local instance] fiberAction actionLinear_fiber

/-- Example. For the complex representations of the symmetric group on three letters acting on
vector spaces through the fibre functor the double dual is tensor equivalent to the
representations and is not pointed, while the dual category is pointed. -/
theorem not_isPointed_doubleDual_fdRep :
    IsTensorEquivalent ℂ (FDRep ℂ (DihedralGroup 3))
        (doubleDualCat ℂ (FDRep ℂ (DihedralGroup 3)) (FGModuleCat.{0} ℂ)) ∧
      ¬ TensorCat.IsPointed (doubleDualCat ℂ (FDRep ℂ (DihedralGroup 3)) (FGModuleCat.{0} ℂ)) ∧
      TensorCat.IsPointed (ModuleEnd ℂ (FDRep ℂ (DihedralGroup 3)) (FGModuleCat.{0} ℂ)) :=
  ⟨(isEquivalence_canonicalFunctor_fdRep _).2,
    fun h => not_isPointed_fdRep_dihedralThree ((isPointed_doubleDualCat_fdRep_iff _).1 h),
    isPointed_moduleEnd_fdRep _⟩

end Fibre

section InternalHom

/-- The source's worked example for the trivial algebra: for a category acting on itself, the
internal Hom from `W` to `N` over the dual category is right multiplication by `Y ⊗ N`, for a
dual `Y` of `W`. -/
theorem exists_internalHom_evaluation (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ X : C, PreservesFiniteColimits (tensorRight X)] (W N Y : C) [ExactPairing Y W] :
    letI := evaluationAction k C C
    ∃ ih : InternalHom (ModuleEnd k C C) W N, ih.obj = rightMul k C (Y ⊗ N) :=
  exists_internalHom_evaluation_regular k C W N Y

end InternalHom

section Vec

/-- Non-example. The constant endofunctor of the rational vector spaces at the line underlies no
object of their double dual. -/
theorem not_exists_toFunctor_eq_const_vec :
    letI := evaluationAction ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    ¬ ∃ Φ : doubleDualCat ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ),
      ((toModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj Φ).toFunctor =
        (Functor.const (FGModuleCat.{0} ℚ)).obj (𝟙_ (FGModuleCat.{0} ℚ)) :=
  not_exists_toFunctor_eq_const ℚ _ _ _
    (id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end)

/-- In the double dual of the rational vector spaces the left unit constraint of the unit object
sends the vector `1` of the line to `1`. -/
theorem leftUnitor_vec_apply :
    letI := evaluationAction ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    ((ModuleEnd.natTrans ((toModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).map
        (λ_ (𝟙_ (doubleDualCat ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)))).hom)).app
          (𝟙_ (FGModuleCat.{0} ℚ))).hom.hom (1 : ℚ) = (1 : ℚ) :=
  rfl

end Vec

end RefAgreement.DoubleDualSanity
