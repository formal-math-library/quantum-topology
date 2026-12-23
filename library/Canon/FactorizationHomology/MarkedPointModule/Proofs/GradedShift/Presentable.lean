/-
The graded vector spaces as coefficients of factorization homology.
-/
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Module
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepAbelian
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.DiagramBimod
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# The graded vector spaces as coefficients

The graded vector spaces are a rigid abelian tensor category in `Pr_c`, and the graded vector spaces
with an automorphism are a module category over them.

* `GradedShift.loops`: the graded vector spaces with an automorphism, as a locally presentable
  linear category.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction QuantumGroup
  FurtherNotions.ModuliAlgebra BraidedDualizability.RigidField

noncomputable section

namespace FactorizationHomology.GradedShift

attribute [local instance] loopsAction

instance : IsLocallyFinitelyPresentable.{0} Graded :=
  isLocallyFinitelyPresentable (ReductiveDatum.torus ℤ) ℂ 1

instance : HasColimitsOfSize.{0, 0} Graded :=
  hasColimits (ReductiveDatum.torus ℤ) ℂ 1

instance (X : Graded) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  preservesColimits_tensorLeft X

instance (X : Graded) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_tensorRight X

instance : LFPCat.IsTensorCategory (⟨⟨Graded⟩⟩ : LFPCat.{0, 0, 1} ℂ) :=
  isTensorCategory_repCat (ReductiveDatum.torus ℤ) ℂ 1

theorem isRigid_graded : LFPCat.IsRigid (⟨⟨Graded⟩⟩ : LFPCat.{0, 0, 1} ℂ) :=
  isRigid_repCat (ReductiveDatum.torus ℤ) ℂ 1

theorem nonempty_abelian_graded : Nonempty (Abelian Graded) :=
  (exists_abelian (ReductiveDatum.torus ℤ) ℂ 1).nonempty

instance : Pr.IsTensorCategory ℂ graded :=
  ⟨(isTensorCategory_repCat (ReductiveDatum.torus ℤ) ℂ 1).isBilinearCocontinuous_tensor⟩

instance : HasPullbacks Graded := by
  obtain ⟨_⟩ := nonempty_abelian_graded
  infer_instance

instance : IsLocallyPresentable.{0} Graded :=
  ⟨⟨_, Cardinal.fact_isRegular_aleph0, isLocallyFinitelyPresentable _ ℂ 1⟩⟩

/-- The graded vector spaces with an automorphism, as a locally presentable linear category. -/
abbrev loops : Pr.{0, 0, 1} ℂ :=
  ⟨Loops ⥤ Graded⟩

instance : Pr.IsRightModuleCategory ℂ graded loops := by
  have h := (isTensorCategory_repCat (ReductiveDatum.torus ℤ) ℂ 1).isBilinearCocontinuous_tensor
  have h1 (F : loops.carrier) : PrTensor.IsCocontinuousLinear ℂ
      ((curriedAction Graded loops.carrier).flip.obj F) :=
    isCocontinuousLinear_pointwise_fixed (k := ℂ) Loops _
      (fun j => (curriedTensor Graded).obj (F.obj j))
      (fun j => ⟨(h.1 (F.obj j)).1, (h.1 (F.obj j)).2.1, (h.1 (F.obj j)).2.2⟩)
      (fun _ => Iso.refl _) fun j _ _ f => ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h2 (a : Graded) : PrTensor.IsCocontinuousLinear ℂ
      ((curriedAction Graded loops.carrier).obj a) :=
    isCocontinuousLinear_pointwise (k := ℂ) Loops _ (fun _ => (curriedTensor Graded).flip.obj a)
      (fun _ => ⟨(h.2 a).1, (h.2 a).2.1, (h.2 a).2.2⟩) (fun _ => Iso.refl _)
      fun j _ _ f => ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact ⟨⟨fun F => ⟨(h1 F).1, (h1 F).2.1, (h1 F).2.2⟩,
    fun a => ⟨(h2 a).1, (h2 a).2.1, (h2 a).2.2⟩⟩⟩

end FactorizationHomology.GradedShift
