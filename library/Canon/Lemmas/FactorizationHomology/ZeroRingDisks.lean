/-
The zero algebra on discs over the zero ring.
-/
import Canon.FactorizationHomology.Coefficient
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraTriangle
import Canon.Lemmas.FactorizationHomology.ZeroRingAlgebra
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.PrOperad.Multilinear
import Canon.Lemmas.PrOperad.ZeroRingMonoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# The zero algebra on discs over the zero ring

* `FactorizationHomology.isDiskAlgebraOf_zeroAlgebra`: over the zero ring the zero algebra is the
  algebra of the zero category with trivial twist.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite InfinityCat
open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology

variable (k : Type w) [CommRing k]

/-- Over the zero ring the zero algebra is the disc algebra of the zero category. -/
theorem isDiskAlgebraOf_zeroAlgebra [Subsingleton k] :
    IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ zeroAlgebra k false) (PrCat.zero.{w} k)
      (Iso.refl _) := by
  have hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor (PrCat.zero.{w} k).carrier)) :=
    isCocontinuousMultilinear_uncurry₂ _
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
  refine ⟨⟨isSymmetricMonoidal_proj_zeroRing, ?_, fun _ _ => isCoCartesianEdge_proj _⟩,
    ⟨fun X Y => Subsingleton.elim _ _, ?_, hA, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Category.assoc, zeroAlgebra_comp_proj]
  · refine zeroAlgebra_app_triangle _ _ _ ?_ ?_ ?_ _ _ _ ?_ ?_
    all_goals first
      | exact fun i => rfl
      | exact funext fun i => by (fin_cases i; rfl)
  · refine (zeroAlgebra_app_edge k false _ (PrOp.zeroHom k _) rfl).trans ?_
    have h := fun (g : zeroFam.{w} k 0 ⟶ zeroFam.{w} k 1) =>
      PrOp.ofNerve_mk₁_eq_edge_ofObj_zero k (X := zeroFam k 0) (Y := zeroFam k 1)
        (Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0)))
        (Sigma.ext rfl (heq_of_eq (funext fun _ => rfl))) g
    exact (h _).trans (congrArg (fun d => PrOp.edge (PrOp.Fam.Hom.ofObj (D := PrCat.zero.{w} k) d))
      (Subsingleton.elim _ (𝟙_ (PrCat.zero.{w} k).carrier)))
  · refine ⟨tensorLeftHom _ hA ≫ tensorHom _ hA, 𝟙 _, ?_, ⟨tensorRightHom _ hA ≫ tensorHom _ hA,
      𝟙 _, associatorCell _ hA, ?_, ?_, rfl⟩⟩
    all_goals refine zeroAlgebra_app_triangle _ _ _ ?_ ?_ ?_ _ _ _ ?_ ?_
    all_goals first
      | exact fun i => by fin_cases i <;> rfl
      | exact funext fun i => by fin_cases i <;> rfl
  all_goals
    refine ⟨_, 𝟙 _, _, ?_, ?_, Category.comp_id _⟩
    all_goals refine zeroAlgebra_app_triangle _ _ _ ?_ ?_ ?_ _ _ _ ?_ ?_
    all_goals first
      | exact fun i => by fin_cases i <;> rfl
      | exact funext fun i => by fin_cases i <;> rfl

end FactorizationHomology

end
