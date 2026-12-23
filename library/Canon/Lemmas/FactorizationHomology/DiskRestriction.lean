import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.InertFunctor
import Canon.Lemmas.FactorizationHomology.DiskUnit

/-!
# Disk algebras from functors of surfaces

The disjoint unions of disks are closed under disjoint unions, so a symmetric monoidal functor on
surfaces restricts to an algebra over the disks.

## Main results

* `FactorizationHomology.isDiskAlgebra_ι_comp`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat OperadicNerve

namespace FactorizationHomology

/-- A symmetric monoidal functor on surfaces restricts to an algebra over the disks. -/
theorem isDiskAlgebra_ι_comp {s : Bool} (b : Bool) {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    (hq : IsSymmetricMonoidal q) {F : (Mfld2Op.{u} s).1 ⟶ V}
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F) :
    IsDiskAlgebra s b q ((Disk2Op.{u} s b).ι ≫ F) := by
  refine ⟨hq, by rw [Category.assoc, hF.1], ?_⟩
  rintro ⟨e, hE⟩ he
  obtain ⟨X, Y, E, rfl⟩ := exists_edge_eq e
  have hX : ∀ i, (X.2 i).IsDiskUnion b := by
    have h : family ((OperadicNerve _ _).map (SimplexCategory.δ (1 : Fin 2)).op (edge E)) = X :=
      (congrArg family (δ_one_edge E)).trans (family_vertex X)
    exact h ▸ hE (SimplexCategory.δ (1 : Fin 2))
  obtain ⟨Z, P, hZ, hα, hP⟩ := exists_isCoCartesianEdge_edge (Surface.forget.{u} s)
    (Surface.continuous_comp.{u} s) (Surface.IsDiskUnion b) (Surface.exists_empty s b)
    Surface.exists_sum_of_isDiskUnion X hX (Fam.Hom.index E)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  let e₀ : (Disk2Op.{u} s b : SSet.{u + 1}) _⦋1⦌ := ⟨edge P, edge_mem_disk2Op P hX hZ⟩
  refine ComplementaryLemmas.InertFunctor.isCoCartesianEdge_app (e₀ := e₀)
    (isCoCartesianFibration_memberSubcomplex _ _ _ (Surface.exists_empty s b)
      Surface.exists_sum_of_isDiskUnion).1 hq.isCoCartesianFibration.1 _
    (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ hP) (hF.2 _ hP) he
    (Subtype.ext ((δ_one_edge E).trans (δ_one_edge P).symm)) ?_
  exact (proj_app_edge P).trans ((congrArg (fun α => ComposableArrows.mk₁ α) hα).trans
    (proj_app_edge E).symm)

end FactorizationHomology
