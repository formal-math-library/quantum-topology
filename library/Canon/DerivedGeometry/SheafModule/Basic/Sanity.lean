import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.SheafModule.Basic
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.EmptyQCohTensor
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.BilinearDomain.Bilinear
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesGenerated
import Canon.Lemmas.FurtherNotions.SelfModule.SheafTensor
import Canon.Lemmas.FurtherNotions.SelfModule.TerminalAlgebra
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Tests for sheaves as modules over complexes

A complex acts on a sheaf by the tensor product with its pullback, with all the laws of an action.
The sheaves on every prestack are stable and cocomplete and the action preserves colimits in each
variable, as the source asks of a DG category.  The sheaves on an affine prestack are the modules
over its algebra, and the sheaves on the point are the complexes, which act on themselves.

On a prestack without points there are only zero sheaves, so that a family of the module is a
family of complexes with the place of the zero sheaf marked.
-/

namespace DerivedGeometry.SheafModuleSanity

universe u

open CategoryTheory Simplicial InfinityCat Limits
open MonoidalCategory CartesianMonoidalCategory

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-! ### The module -/

/-- The set with a marked point over which a family of the module lies. -/
noncomputable abbrev base (Z : Prestack k) : Prestack.sheafModule Z ⟶ NMarked.{u + 1} Unit :=
  functorModule.toBase _ _

/-- The complexes in a family of the module. -/
noncomputable abbrev complexes (Z : Prestack k) :
    Prestack.sheafModule Z ⟶ Prestack.QCohTensor (Prestack.point k) :=
  functorModule.toAlgebra _ _

/-- The sheaves on a prestack are a module over complexes, with all the laws of an action. -/
theorem isCommutativeModule (Z : Prestack k) :
    IsCommutativeModule (Prestack.qcohProj (Prestack.point k)) (base Z) (complexes Z) :=
  have hq := isCoCartesianFamily_moduleFamilyProj k
  FurtherNotions.isCommutativeModule_functorModule (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymmetricMonoidal_qcohProj hq Z) (Prestack.isSymMonFunctor_pullback hq _)

/-- The sheaves on a prestack carry the structure of a module over complexes. -/
theorem exists_isCommutativeModule (Z : Prestack k) :
    ∃ (s : Prestack.sheafModule Z ⟶ NMarked.{u + 1} Unit)
      (r : Prestack.sheafModule Z ⟶ Prestack.QCohTensor (Prestack.point k)),
      IsCommutativeModule (Prestack.qcohProj (Prestack.point k)) s r :=
  ⟨_, _, isCommutativeModule Z⟩

/-- The objects of the module over `{1, …, n}`: `n` complexes and a sheaf. -/
noncomputable abbrev family (Z : Prestack k) (n : ℕ) : SSet.{u + 1} :=
  (fibre (base Z) (NMarked.pt n) : SSet.{u + 1})

/-- The families of `n` sheaves on `Z`. -/
noncomputable abbrev tuples (Z : Prestack k) (n : ℕ) : SSet.{u + 1} :=
  (fibre (Prestack.qcohProj Z) (NFin.pt n) : SSet.{u + 1})

/-- The sheaves that an object of the module consists of: the pullbacks of the complexes and, as
the last one, the sheaf on which they act. -/
noncomputable abbrev sheaves (Z : Prestack k) (n : ℕ) : family Z n ⟶ tuples Z (n + 1) :=
  FurtherNotions.functorModuleFamily _ _ n

/-- The infinity-category on which the complexes act is `QCoh(Z)`. -/
theorem isEquivalence_sheaves (Z : Prestack k) :
    IsEquivalence (sheaves Z 0 : family Z 0 ⟶ Prestack.QCoh Z) :=
  have hq := isCoCartesianFamily_moduleFamilyProj k
  FurtherNotions.isEquivalence_functorModuleFamily_zero (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymmetricMonoidal_qcohProj hq Z) (Prestack.isSymMonFunctor_pullback hq _)

/-- An object of the module over `{1, …, n}` is a family of `n` complexes and a sheaf. -/
theorem exists_isEquivalence_family (Z : Prestack k) (n : ℕ) :
    ∃ F : family Z n ⟶ (Prestack.QCoh Z : SSet.{u + 1}), IsEquivalence (lift
      (fibreMapOver NMarked.collapse (complexes Z) (isCommutativeModule Z).comp_eq (NMarked.pt n))
      F) := by
  have h := isCommutativeModule Z
  obtain ⟨F, -, hF⟩ := h.segal n
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_fibre (Prestack.qcohProj (Prestack.point k))
    (NMarked.collapse.app _ (NMarked.pt.{u + 1} (ι := Unit) n))
  have hF' := hF.comp (FurtherNotions.isEquivalence_id_tensorHom (isEquivalence_sheaves Z))
  rw [lift_map, Category.comp_id] at hF'
  exact ⟨F ≫ sheaves Z 0, hF'⟩

/-- The sheaves on an affine prestack are the modules over its dg algebra. -/
theorem isEquivalence_evaluation (R : (DGAlgebra k) _⦋0⦌) :
    IsEquivalence (Prestack.underlyingEvaluation (Prestack.Spec ((toAnimated k).app _ R))
      (Prestack.Spec.dgIdentityPoint R)) := by
  have := animatedAlgebras.quasicategory k
  have h : IsStronglyInitial (Prestack.Spec.identityPoint ((toAnimated k).app _ R)) :=
    HomInitial.isStronglyInitial_identity _
  exact Prestack.isEquivalence_underlyingEvaluation_of_isStronglyInitial _
    ((Prestack.isEquivalence_dgPoints_fst
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) _).isStronglyInitial_of_app h)

/-- On an affine prestack the complexes act on the modules over its dg algebra. -/
theorem isEquivalence_modules (R : (DGAlgebra k) _⦋0⦌) :
    IsEquivalence (sheaves (Prestack.Spec ((toAnimated k).app _ R)) 0 ≫
      Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint R)) :=
  (isEquivalence_sheaves _).comp (isEquivalence_evaluation R)

/-- The ground ring, as a point of the point. -/
noncomputable def ground (k : Type u) [CommRing k] :
    (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
    rfl⟩

/-- Over a field of characteristic zero the sheaves on the point, which act, are the complexes of
vector spaces. -/
theorem isEquivalence_vect (K : Type u) [Field K] [CharZero K] :
    IsEquivalence (sheaves (Prestack.point K) 0 ≫ Prestack.underlyingEvaluation _ (ground K) :
      family (Prestack.point K) 0 ⟶ underlying (vectProj K)) :=
  (isEquivalence_sheaves _).comp (Prestack.isEquivalence_underlyingEvaluation_of_isStronglyInitial _
    ((Prestack.isStronglyInitial_dgPoint_iff _ Prestack.trivialFibrations_point _).1
      (isStronglyInitial_groundSemifree K)))

/-! ### The action -/

/-- The functor `T` takes the tensor product of the two sheaves of a family. -/
abbrev IsTensor {Z : Prestack k} (T : tuples Z 2 ⟶ tuples Z 1) : Prop :=
  IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.fold 2) T

/-- The functor `A` lets the complex of a family act on the sheaf. -/
abbrev IsAction {Z : Prestack k} (A : family Z 1 ⟶ family Z 0) : Prop :=
  IsAssociatedFunctor (base Z) (nerve.edgeMk (fun _ => .marked () :
    MarkedFin.of.{u + 1} (ι := Unit) 1 ⟶ MarkedFin.of 0)) A

/-- A complex `V` acts on a sheaf `F` by the tensor product of `F` with the pullback of `V`. -/
theorem action_eq_tensor (Z : Prestack k) {A : family Z 1 ⟶ family Z 0} (hA : IsAction A)
    {T : tuples Z 2 ⟶ tuples Z 1} (hT : IsTensor T) :
    AreNaturallyEquivalent (A ≫ sheaves Z 0) (sheaves Z 1 ≫ T) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have e : MarkedFin.withMarked.map
      (fun _ => .marked () : MarkedFin.of.{u + 1} (ι := Unit) 1 ⟶ MarkedFin.of 0) =
        FinPtd.fold 2 := by
    funext i
    fin_cases i <;> rfl
  exact FurtherNotions.areNaturallyEquivalent_functorModuleFamily
    (Prestack.isSymmetricMonoidal_qcohProj hq _) (Prestack.isSymmetricMonoidal_qcohProj hq Z)
    (Prestack.isSymMonFunctor_pullback hq _) _ hA (e ▸ hT)

/-- The first sheaves of a family are the pullbacks of the complexes that act. -/
theorem sheaves_complexes (Z : Prestack k) (n : ℕ)
    {R : tuples Z (n + 1) ⟶ tuples Z n} (hR : IsAssociatedFunctor (Prestack.qcohProj Z)
      (nerve.edgeMk (MarkedPos.forgetKept n : FinPtd.of.{u + 1} (n + 1) ⟶ FinPtd.of n)) R) :
    AreNaturallyEquivalent
      (fibreMapOver NMarked.collapse (complexes Z) (isCommutativeModule Z).comp_eq (NMarked.pt n) ≫
        fibreMap (Prestack.pullback (Prestack.toPoint Z)) (Prestack.pullback_proj _) (NFin.pt n))
      (sheaves Z n ≫ R) :=
  FurtherNotions.areNaturallyEquivalent_functorModule_toAlgebra
    (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z) _ n _ hR

/-- The complex of a family. -/
noncomputable abbrev complex (Z : Prestack k) :
    family Z 1 ⟶ (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) :=
  fibreMapOver NMarked.collapse (complexes Z) (isCommutativeModule Z).comp_eq (NMarked.pt 1)

/-- The functor `F` forgets the complex of a family. -/
abbrev IsForgetful {Z : Prestack k} (F : family Z 1 ⟶ family Z 0) : Prop :=
  IsAssociatedFunctor (base Z) (NMarked.forgetEdge Unit 1) F

/-- **A DG category in the sense of the source.**  The sheaves on every prestack are a cocomplete
stable infinity-category, on which complexes act by a functor that preserves small colimits in each
variable. -/
theorem exists_cocontinuous_action (Z : Prestack k) :
    SSet.IsStableCategory (Prestack.QCoh Z : SSet.{u + 1}) ∧
      SSet.IsCocomplete.{u} (Prestack.QCoh Z : SSet.{u + 1}) ∧
      ∃ T : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⊗ (Prestack.QCoh Z : SSet.{u + 1}) ⟶
          Prestack.QCoh Z,
        PreservesColimitsInEachVariable.{u} T ∧ ∀ A F : family Z 1 ⟶ family Z 0,
          IsAction A → IsForgetful F →
            AreNaturallyEquivalent (A ≫ sheaves Z 0) (lift (complex Z) (F ≫ sheaves Z 0) ≫ T) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := (FurtherNotions.sheafTensor Z).isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct (FurtherNotions.sheafTensor Z)
  refine ⟨FurtherNotions.isStableCategory_sheaves Z, FurtherTheory.SheafColimits.isCocomplete_qcoh Z,
    (Prestack.underlyingPullback (Prestack.toPoint Z) ▷ _) ≫ T,
    (FurtherNotions.preservesColimitsInEachVariable_sheafTensor hT).whiskerRight_comp
      (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback (Prestack.toPoint Z)),
    fun A F hA hF => ?_⟩
  obtain ⟨A₂, G, hA₂, hG, hAG⟩ := hT
  have h₀ := sheaves_complexes Z 1 (R := G 0) (by
    have e : (MarkedPos.forgetKept 1 : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1) = FinPtd.rho 2 0 := by
      funext i
      fin_cases i <;> rfl
    exact e ▸ hG 0)
  have h₁ : AreNaturallyEquivalent (F ≫ sheaves Z 0) (sheaves Z 1 ≫ G 1) :=
    FurtherNotions.areNaturallyEquivalent_functorModuleFamily
      (Prestack.isSymmetricMonoidal_qcohProj hq _) (Prestack.isSymmetricMonoidal_qcohProj hq Z)
      (Prestack.isSymMonFunctor_pullback hq _) _ hF
      ((FurtherNotions.withMarked_map_forget.{u + 1, u + 1} 1).symm ▸ hG 1)
  have h₂ := ((action_eq_tensor Z hA hA₂).trans (hAG.comp_left _)).trans
    ((congrArg (AreNaturallyEquivalent · _) (comp_lift_assoc _ _ _ _)).mpr
      ((h₀.symm.prod_lift h₁.symm).comp_right T))
  refine (congrArg (AreNaturallyEquivalent _) ?_).mp h₂
  rw [lift_whiskerRight_assoc]
  rfl

/-- The modules over a dg algebra are moreover presentable: they are a DG category over the
complexes of modules over the ground ring. -/
theorem isDGCategory_modules (R : (DGAlgebra k) _⦋0⦌) :
    IsDGCategory k (base (Prestack.Spec ((toAnimated k).app _ R)))
      (complexes (Prestack.Spec ((toAnimated k).app _ R)) ≫
        Prestack.evaluation (Prestack.point k) (ground k)) := by
  have hv (v : (DGAlgebra k) _⦋0⦌) [SSet.Quasicategory (underlying (modProj v) : SSet.{u + 1})] :
      InfinityCat.IsPresentable.{u} (underlying (modProj v) : SSet.{u + 1}) := by
    obtain ⟨S, rfl⟩ := exists_algebraVertex_eq v
    exact (FurtherNotions.PerfectModules.compactlyGenerated_modTensorCategory S).1.isPresentable
  have h := isEquivalence_evaluation R
  have := h.1
  have := h.2.1
  exact FurtherNotions.isDGCategory_sheafModule (h.isPresentable_iff.2 (hv _))

/-- Pullback along the map of the point to itself is the identity. -/
theorem pullback_toPoint_point : Prestack.pullback (Prestack.toPoint (Prestack.point k)) = 𝟙 _ := by
  rw [show Prestack.toPoint (Prestack.point k) = 𝟙 _ from by ext1; ext1; rfl]
  exact Prestack.pullback_id _

/-- The sheaves on the point act on themselves by their tensor product. -/
theorem sheafModule_point_iso :
    ∃ e : Prestack.sheafModule (Prestack.point k) ≅
        selfModule (Prestack.qcohProj (Prestack.point k)),
      e.hom ≫ selfModule.toBase _ = base _ ∧ e.hom ≫ selfModule.toAlgebra _ = complexes _ := by
  have : IsIso (pullback.fst (selfModule.toAlgebra (Prestack.qcohProj (Prestack.point k)))
      (Prestack.pullback (Prestack.toPoint (Prestack.point k)))) := by
    rw [pullback_toPoint_point]
    infer_instance
  refine ⟨asIso (pullback.fst _ _), rfl, ?_⟩
  refine pullback.condition.trans ?_
  exact (congrArg (pullback.snd _ _ ≫ ·) pullback_toPoint_point).trans (Category.comp_id _)

/-! ### Prestacks without points -/

/-- On a prestack without points a family of the module is a family of complexes over a set
with a marked point. -/
theorem isPullback_of_isEmpty (E : Prestack k) (hE : ∀ n, IsEmpty (E.points _⦋n⦌)) :
    IsPullback (functorModule.toAlgebra _ _ : Prestack.sheafModule E ⟶ _)
      (functorModule.toBase _ _) (Prestack.qcohProj (Prestack.point k)) NMarked.collapse :=
  have := Prestack.isIso_qcohProj_of_isEmpty fun d => hE d.unop.len
  FurtherNotions.isPullback_functorModule_of_isIso (Prestack.pullback_proj _)

/-- The sheaves on a prestack without points are, as a module, the complexes that act, over the
sets with a marked point. -/
theorem sheafModule_iso_of_isEmpty (E : Prestack k) (hE : ∀ n, IsEmpty (E.points _⦋n⦌)) :
    Nonempty (Prestack.sheafModule E ≅
      pullback (Prestack.qcohProj (Prestack.point k)) (NMarked.collapse (ι := Unit))) :=
  ⟨(isPullback_of_isEmpty E hE).isoPullback⟩

end DerivedGeometry.SheafModuleSanity
