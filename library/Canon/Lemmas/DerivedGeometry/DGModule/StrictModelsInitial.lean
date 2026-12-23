import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsSections
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Strict models of coCartesian sections on an index with an initial object

Over an index with an initial object whose algebra is the ground, a coCartesian section in one
position is equivalent to the strict base changes of its value at the initial object.

## Main results

* `DerivedGeometry.StrictModels.strictSection_app_initial`: the value at the initial object;
* `DerivedGeometry.StrictModels.exists_invertible_section_strictSection`: the equivalence.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry.StrictModels

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k} {j₀ : J}
  {φ : (Functor.const J).obj (A.obj j₀).1 ⟶ A ⋙ inducedFunctor _}
  (M : SemifreeModule (A.obj j₀).1.obj)

/-- Where the structure map is the identity the strict base change is the module itself. -/
theorem strictSection_app_initial (hφ : φ.app j₀ = 𝟙 (A.obj j₀).1) :
    (strictSection φ M).app (op ⦋0⦌) (nerveEquiv.symm j₀) =
      tupleVertex (oneTuple (A.obj j₀) M) := by
  refine (congrArg (fun z => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 0 ⋙ z))
    (ComposableArrows.ext₀ (F := nerveEquiv.symm j₀ ⋙ strictFamily φ M ⋙ tupleConstantForms k)
      (G := ComposableArrows.mk₀ (oneTuple (A.obj j₀) M)) ?_)).trans rfl
  refine congrArg (oneTuple (A.obj j₀)) ?_
  exact (congrArg (fun f : (A.obj j₀).1 ⟶ (A.obj j₀).1 => M.baseChange f.hom) hφ).trans
    M.baseChange_id

/-- **On an index with an initial object a coCartesian section in one position is equivalent to
the strict base changes of its value there.** -/
theorem exists_invertible_section_strictSection [Algebra ℚ k] (h₀ : Limits.IsInitial j₀)
    (hφ : φ.app j₀ = 𝟙 (A.obj j₀).1) (b : nerve J ⟶ moduleFamily k)
    (hb : b ≫ moduleFamilyProj k = strictSection φ M ≫ moduleFamilyProj k)
    (hbe : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (b.app (op ⦋1⦌) e))
    (hv : b.app (op ⦋0⦌) (nerveEquiv.symm j₀) = tupleVertex (oneTuple (A.obj j₀) M)) :
    ∃ η : nerve J ⟶ sectionArrows (moduleFamilyProj k) b (strictSection φ M),
      η ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
      sectionArrows.cylinder ((SSet.yonedaEquiv (X := nerve J) (n := ⦋0⦌)).symm
          (nerveEquiv.symm j₀) ≫ η) =
        snd _ _ ≫ SSet.yonedaEquiv.symm ((moduleFamily k).σ 0
          (tupleVertex (oneTuple (A.obj j₀) M))) ∧
      IsInvertibleTransformation (sectionArrows.cylinder η) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin _
  have := innerFibration_moduleFamilyProj k
  let v := tupleVertex (oneTuple (A.obj j₀) M)
  refine sectionArrows.exists_invertible_section_of_leftAnodyne
    (sectionArrows.leftAnodyne_vertex_of_isInitial h₀)
    (sectionArrows.exists_edge_of_isInitial h₀) hb hbe
    (fun e => isCoCartesianEdge_strictSection _ M e) ((moduleFamily k).σ 0 v)
    ((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v).trans hv.symm)
    ((SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) v).trans
      (strictSection_app_initial M hφ).symm)
    ?_ (isCoCartesianEdge_σ this v)
  refine (SSet.σ_naturality_apply (moduleFamilyProj k) 0 v).trans ?_
  exact congrArg ((DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0)
    (congrArg ((moduleFamilyProj k).app (op ⦋0⦌)) hv.symm)

end DerivedGeometry.StrictModels

end
