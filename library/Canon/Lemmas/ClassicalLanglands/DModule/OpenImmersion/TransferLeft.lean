import Canon.Lemmas.ClassicalLanglands.DerivedTensor.CyclicBimodule
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.PushforwardModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormOpen

/-!
# `D_{Y←V}` along an open immersion

For an open immersion `j : V ⟶ Y` of smooth schemes over a field of characteristic zero the
transfer bimodule `D_{Y←V}` is `j⁻¹D_Y = D_V` on the pullback of top forms, so tensoring with it
only reads `D_V`-modules as `j⁻¹D_Y`-modules.

## Main results

* `ClassicalLanglands.isCyclicOn_transferBimoduleLeft`
* `ClassicalLanglands.sheafTensorTransferLeftIso`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {V Y : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth Y.hom] (j : V ⟶ Y) [IsOpenImmersion j.left]

/-- The action of the germs of an operator on the pullback of forms is by the transpose. -/
theorem smul_operatorsGerms_openFormPullback (U : V.left.Opens)
    (P : differentialOperatorsOn V U) :
    (formRelativeAction j).smul (U := U) (operatorsGerms j U P) (openFormPullback j U) =
      formPostcompose j (transposeOn le_rfl P) (openFormPullback j U) :=
  ((formRelativeAction j).smul_toGerms _ _ _).trans (formPrecompose_openFormPullback j P)

/-- The right action of an operator on the pullback of forms is that of its germs. -/
theorem formRightAction_openFormPullback {U W : V.left.Opens} (h : U ≤ W)
    (r : differentialOperatorsOn V W) :
    formPostcompose j (transposeOn h r) (openFormPullback j U) =
      (formRelativeAction j).smul (U := U)
        (germRestrict j.left.base (differentialOperatorSheaf Y).obj h (operatorsGerms j W r))
        (openFormPullback j U) := by
  refine Eq.trans ?_ (congrArg (fun s => (formRelativeAction j).smul (U := U) s
    (openFormPullback j U)) (operatorsGerms_restrict j h r))
  exact ((smul_operatorsGerms_openFormPullback j U (restrictOperators V h r)).trans
    (congrArg (fun ψ => formPostcompose j ψ (openFormPullback j U))
      (transposeOn_map h le_rfl h r))).symm

/-- **`D_{Y←V}` is free of rank one on the pullback of forms.** -/
theorem isCyclicOn_transferBimoduleLeft :
    (transferBimoduleLeft j).IsCyclicOn (operatorsGermsHom j) (openFormPullback j) where
  res _ := Subtype.ext (funext fun _ => rfl)
  bijective U := by
    have hb : Function.Bijective fun P : differentialOperatorsOn V U =>
        (formRelativeAction j).smul (U := U) (operatorsGerms j U P) (openFormPullback j U) := by
      refine ⟨fun P Q h => ?_, fun φ => ?_⟩
      · obtain ⟨R, -, hR⟩ := existsUnique_formPostcompose_openFormPullback_eq j
          (formPostcompose j (transposeOn le_rfl Q) (openFormPullback j U))
        exact (hR P ((smul_operatorsGerms_openFormPullback j U P).symm.trans
          (h.trans (smul_operatorsGerms_openFormPullback j U Q)))).trans (hR Q rfl).symm
      · obtain ⟨P, hP, -⟩ := existsUnique_formPostcompose_openFormPullback_eq (U := U) j φ
        exact ⟨P, (smul_operatorsGerms_openFormPullback j U P).trans hP⟩
    have hg : Function.Bijective (operatorsGerms j U) :=
      ⟨operatorsGerms_injective j U, operatorsGerms_surjective j U⟩
    exact (Function.Bijective.of_comp_iff _ hg).1 hb
  act {U W} h r := formRightAction_openFormPullback j h r

/-- **Tensoring with `D_{Y←V}` reads a `D_V`-module as a module over `j⁻¹D_Y`.** -/
def sheafTensorTransferLeftIso :
    (transferBimoduleLeft j).sheafTensorOnSheaves ≅ toGermModules j :=
  (isCyclicOn_transferBimoduleLeft j).sheafTensorIso
    ((toGermModulesAdjunction j).ofNatIsoRight (toOperatorModulesIso j))

end ClassicalLanglands
