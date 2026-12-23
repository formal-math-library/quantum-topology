/-
The map of coherent data on all families of marked surfaces, over the one-point set.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.RestrictedTriangles
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSinglesData
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedUnderlying

/-!
# The map on the marked surfaces

* `FamPseudoOn.coveredToMarked_comp_toMkd2Map`: over the one-point set the map of coherent data
  on all families of marked surfaces is that of their coherent functors.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam FamClass

theorem liftClass_coveredPath {M N O : CoveredSurface.{w + 1}} {f : M ⟶ N} {g : N ⟶ O}
    {h : M ⟶ O} (γ : Path h (f ≫ g)) :
    liftClass (Q := coveringClass.{w + 1}) (F := coveredSingle.map h)
        (G := coveredSingle.map f ≫ coveredSingle.map g)
        (Path.Homotopic.Quotient.mk (coveredPath γ)) =
      coveredClass (Path.Homotopic.Quotient.mk γ) := by
  refine class_ext ((valClass_liftClass _).trans ?_)
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

namespace FamPseudoOn

variable {k : Type w} [CommRing k] (W : FamPseudoOn k coveringClass.{w + 1} fun _ => True)

/-- Over the one-point set the map of the data is that of the coherent functors. -/
theorem coveredToMarked_comp_toMkd2Map :
    coveredToMarked ≫ (underlying (Mkd2Op.{w + 1}).2).ι ≫ W.toMkd2Map (fun _ => trivial) =
      W.coveredData.toPrOp CoveredSurface.forget := by
  refine (LinearData.comp_toPrOp_eq W.coveredData (𝟙 _) _ fun σ => ?_).symm.trans
    (Category.id_comp _)
  obtain ⟨N₀, N₁, N₂, f, g, h, γ, rfl⟩ :=
    exists_eq_underTriangle injective_coveredForget_map σ
  refine (LinearData.tri_simplexData_underTriangle injective_coveredForget_map f g γ
    W.coveredData).trans ((W.classTri_coveredData (Path.Homotopic.Quotient.mk γ)).trans ?_)
  have e := W.toMap_app_triangle Mkd2Op.coveringSubcomplex.ι (fun _ _ => trivial)
    coveringClass_mem_edge
    (coveredToMarked.app (op ⦋2⦌) (underTriangle injective_coveredForget_map f g γ)).1
    (X := ⟨coveredSingle.obj N₀, fun _ => trivial⟩) (Y := ⟨coveredSingle.obj N₁, fun _ => trivial⟩)
    (Z := ⟨coveredSingle.obj N₂, fun _ => trivial⟩) (coveredSingle.map f) (coveredSingle.map g)
    (h := coveredSingle.map h) (coveredPath γ) (coveredToMarked_underTriangle f g γ)
  refine Eq.trans ?_ (congrArg (fun x : EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 3))) (PrOp.Fam.{w} k) =>
    (OrderData.ofFunctor x).tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩)
      (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)) e).symm
  refine Eq.trans ?_ (OrderData.tri_ofFunctor_triangle _ _ _).symm
  rw [liftClass_coveredPath γ]

end FamPseudoOn

end FactorizationHomology.Bridge

end
