import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FlatAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjectionFlatTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalkInduced
import Canon.Lemmas.SatakeCategory.InverseImageStalk
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The stalks of the tensor product with the transfer bimodule

At a point `x` the stalk of `D_{X→Y}` is induced from the functions near `x`, so that of
`D_{X→Y} ⊗ f⁻¹M` is the base change `O_x ⊗ M_(f x)` of the stalk of `M`, by `b ⊗ m ↦ b • (1 ⊗ m)`.
For a flat morphism the bimodule is then flat on stalks.

## Main results

* `ClassicalLanglands.bijective_stalkBaseChange_transferUnit`.
* `ClassicalLanglands.isStalkFlat_transferBimodule`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry
open scoped TensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra stalkPullbackModule

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  (M : SheafOfModules.{u} (differentialOperatorSheaf Y))

/-- The stalk of `D_{X→Y} ⊗ f⁻¹M` is the tensor product of the stalks. -/
def transferPullbackStalkEquiv (x : X.left) :
    ↑(TopCat.Presheaf.stalk (transferPullback f M).val.presheaf x) ≃+
      (transferBimodule f).StalkTensorObj x
        (DerivedTensor.stalkObj M.val (f.left.base x)) :=
  (((transferBimodule f).sheafTensorStalkIso x).app M.val).addCommGroupIsoToAddEquiv

/-- The equivalence on the germ of an elementary section. -/
theorem transferPullbackStalkEquiv_germ {x : X.left} {W : X.left.Opens} (hx : x ∈ W)
    {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) (t : (functionSetting f).operators W)
    (m : DSections M V) :
    transferPullbackStalkEquiv f M x
        (TopCat.Presheaf.germ (transferPullback f M).val.presheaf W x hx
          (transferTensorSection f M h t m)) =
      (transferBimodule f).stalkTmul (transferGerm f hx t)
        (DerivedTensor.moduleGerm M.val V (f.left.base x) (h hx) m) := by
  let T := transferBimodule f
  let φ := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X.left) (T.tensor.obj M.val).presheaf)
  have : IsIso φ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} _
  let z : T.TensorObj M.val W := T.tmul (M := M.val) ⟨V, h⟩ t m
  have hφ : φ (T.tensorGerm M.val W x hx z) =
      TopCat.Presheaf.germ (transferPullback f M).val.presheaf W x hx
        (transferTensorSection f M h t m) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply (F := (T.tensor.obj M.val).presheaf) W x hx
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X.left)
        (T.tensor.obj M.val).presheaf) z
  change T.toStalkTensor x M.val (inv φ _) = _
  rw [← hφ]
  refine (congrArg (T.toStalkTensor x M.val) (ConcreteCategory.congr_hom (IsIso.hom_inv_id φ)
    (T.tensorGerm M.val W x hx z))).trans ?_
  exact T.stalkTensorEquiv_germ M.val W hx ⟨V, h⟩ t m

variable [CharZero k] [Smooth Y.hom]

/-- **The stalks of `D_{X→Y} ⊗ f⁻¹M` are the base changes of those of `M`.** -/
theorem bijective_stalkBaseChange_transferUnit (x : X.left) :
    letI := (f.left.stalkMap x).hom.toAlgebra
    letI := stalkFunctionModule M (f.left x)
    Function.Bijective ((transferUnit f M).stalkBaseChange x) := by
  obtain ⟨U, hxU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
  let := (f.left.stalkMap x).hom.toAlgebra
  let := stalkFunctionModule M (f.left x)
  have hT := isInducedRight_transferStalk f hU c hxU
  have hN : ∀ (r : Y.left.presheaf.stalk (f.left x))
      (y : ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left x))),
      (stalkFrame Y hU c hxU).coeff r • y = r • y := fun _ _ => rfl
  let e := (transferPullbackStalkEquiv f M x).trans (hT.tensorEquiv hN)
  have key : ∀ z, e ((transferUnit f M).stalkBaseChange x z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul b y =>
      obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
      obtain ⟨W₀, hW₀, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf b
      let W : X.left.Opens := W₀ ⊓ f.left ⁻¹ᵁ V
      have hx : x ∈ W := ⟨hW₀, hV⟩
      rw [← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (inf_le_left : W ≤ W₀)) x hx s]
      let b' : Γ(X.left, W) := restrictSections X (inf_le_left : W ≤ W₀) s
      have hsec : (transferUnit f M).stalkHom x
          (TopCat.Presheaf.germ M.val.presheaf V (f.left x) hV m) =
            moduleGerm X (transferPullback f M) x hx (transferUnitOn f M inf_le_right m) :=
        ((transferUnit f M).stalkHom_germ x hV m).trans
          ((moduleGerm_restrict X (transferPullback f M) x (V := f.left ⁻¹ᵁ V) hV
            (inf_le_right : W ≤ _) hx _).symm.trans (congrArg _
              (restrict_transferUnitOn f M le_rfl inf_le_right m)))
      refine (congrArg e (((transferUnit f M).stalkBaseChange_tmul x _ _).trans
        ((congrArg₂ (fun (P : OperatorStalk X x) q => P • q) (stalkCoeff_germ X x hx b') hsec).trans
          (moduleGerm_smul X (transferPullback f M) x hx (mulOn X W b') _).symm))).trans ?_
      refine (congrArg (fun q => e (moduleGerm X (transferPullback f M) x hx q))
        (operatorSMul_transferTensorSection f M inf_le_right _ _ m)).trans ?_
      refine (congrArg (hT.tensorEquiv hN)
        (transferPullbackStalkEquiv_germ f M hx inf_le_right _ m)).trans ?_
      refine Eq.trans (congrArg (fun t => hT.pairing t _) ?_)
        ((hT.pairing_gen hN _ 1 _).trans (congrArg _ (one_smul _ _)))
      rw [MulOpposite.op_one, one_smul]
      refine (transferGerm_smul f hx _ _).trans ?_
      show _ = (stalkCoeff X x _ • transferStalkAct f x 1 : TransferStalk f x)
      rw [stalkCoeff_germ]
      refine congrArg (_ • ·) ?_
      refine Eq.trans ?_ (one_smul (OperatorStalk Y (f.left x))ᵐᵒᵖ
        (show (transferBimodule f).RightStalk x from transferStalkUnit f x)).symm
      exact transferGerm_restrict f le_top hx (pullbackOperator f ⊤)
  exact ⟨Function.LeftInverse.injective (g := e) key,
    fun y => ⟨e y, e.injective (key _)⟩⟩

/-- **The transfer bimodule of a flat morphism is flat on stalks.** -/
theorem isStalkFlat_transferBimodule [Flat f.left] : (transferBimodule f).IsStalkFlat := by
  intro x N N' g hg
  obtain ⟨U, hxU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
  have : Module.Flat (Y.left.presheaf.stalk (f.left x)) (X.left.presheaf.stalk x) :=
    Flat.stalkMap f.left x
  exact (isInducedRight_transferStalk f hU c hxU).keepsInjective g.hom hg

end ClassicalLanglands
