/-
The double dual of the carry category with the composition reversed.
-/
import Canon.Agreement.Morita.DoubleDual.Evaluation
import Canon.Lemmas.Agreement.Morita.Reverse
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.MoritaEquivalence
import Canon.Lemmas.TensorCat.VecG.Reverse

/-!
# The composition of the double dual matters

* `RefAgreement.isTensorEquivalent_moduleEnd_self_of_reverse`: the dual of `Vec_G^ω` acting on
  itself is `Vec_G^ω'` for `ω' (x, y, z) = ω (z, y, x)⁻¹`.
* `RefAgreement.not_isTensorEquivalent_mop_moduleEnd_evaluation_carry`: the carry category is not
  tensor equivalent to its double dual with the composition reversed.
-/

universe w v

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open MonoidalOpposite groupCohomology

namespace RefAgreement

/-- For `ω' (x, y, z) = ω (z, y, x)⁻¹` the category `Vec_G^ω'` is tensor equivalent to the dual
category of `Vec_G^ω` acting on itself. -/
theorem isTensorEquivalent_moduleEnd_self_of_reverse {k : Type w} [Field k] {G : Type v}
    [CommGroup G] {ω ω' : mulCocycles₃ G kˣ} (h : ∀ x y z, ω'.1 x y z = (ω.1 z y x)⁻¹)
    [∀ Z : VecG k ω, PreservesFiniteColimits (tensorRight Z)] :
    IsTensorEquivalent k (VecG k ω') (ModuleEnd k (VecG k ω) (VecG k ω)) := by
  obtain ⟨F, hM, hF, hE⟩ := isTensorEquivalent_mop_moduleEnd_self (k := k) (VecG k ω)
  let _ := VecG.reverseMonoidal (ω := ω) (ω' := ω') h
  have : (mopFunctor (VecG k ω)).IsEquivalence :=
    (MonoidalOpposite.mopEquiv (VecG k ω)).isEquivalence_functor
  have : (VecG.reverse ω ω').IsEquivalence := by
    unfold VecG.reverse
    infer_instance
  let R : VecG k ω' ⥤ ModuleEnd k (VecG k ω) (VecG k ω) :=
    VecG.reverse ω ω' ⋙ F.mopLift ⋙
      (mopMopEquivalence (ModuleEnd k (VecG k ω) (VecG k ω))).functor
  have : R.Additive := ⟨fun {X Y f g} => congrArg Quiver.Hom.unmop (hF.map_add _ _)⟩
  have : R.Linear k := ⟨fun {X Y} f r => congrArg Quiver.Hom.unmop (hF.map_smul r _)⟩
  exact ⟨R, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- The carry category is not tensor equivalent to the dual, with the composition reversed, of
its dual category acting by evaluation. -/
theorem not_isTensorEquivalent_mop_moduleEnd_evaluation_carry :
    let C := VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)
    letI := evaluationAction ℂ C C
    ∀ [ActionLinear ℂ (ModuleEnd ℂ C C) C],
      ¬ IsTensorEquivalent ℂ C (ModuleEnd ℂ (ModuleEnd ℂ C C) C)ᴹᵒᵖ := by
  intro C _ h
  let _ := evaluationAction ℂ C C
  let ω := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle
  let ω' : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
    ⟨fun x y z => (ω.1 z y x)⁻¹, (mem_mulCocycles₃.1 ω.2).inv_reverse⟩
  have : IsFusion ℂ C := VecG.isFusion
  have : IsFusion ℂ (VecG ℂ ω') := VecG.isFusion
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  have : ∀ Z : C, PreservesFiniteColimits (tensorRight Z) :=
    fun Z => TensorCat.preservesFiniteColimits_tensorRight Z
  have e : IsTensorEquivalent ℂ (VecG ℂ ω') (ModuleEnd ℂ C C) :=
    isTensorEquivalent_moduleEnd_self_of_reverse (ω := ω) fun _ _ _ => rfl
  have : IsFusion ℂ (ModuleEnd ℂ C C) := e.isFusion
  have : TensorCat.IsSemisimple C := inferInstance
  have := isExactModuleCategory_of_isSemisimple ℂ (ModuleEnd ℂ C C) C
  have hM : IsMoritaEquivalent ℂ (ModuleEnd ℂ C C) C :=
    IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion inferInstance C h
  obtain ⟨M, _, _, _, _, _, -, hs, -, hd⟩ :=
    exists_of_isMoritaEquivalent_universe.{_, _, _, _, _, 1} hM.symm
  exact not_isMoritaEquivalent_carry_reverse (ω' := ω') (fun _ _ _ => rfl)
    (isMoritaEquivalent_of_isTensorEquivalent_oppositeDualCat (e.trans hd))

end RefAgreement
