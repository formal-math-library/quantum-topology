/-
Sections of tensor products of complexes over the functions on each open.
-/
import Canon.Lemmas.Algebra.Homology.KFlatTensor
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Coproducts
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.OpenwiseTensorSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TensorTotal

/-!
# Sections of tensor products of complexes over the functions on each open

The sections on an open preserve coproducts.  So on every open the sections of the tensor product
of two complexes of modules are the tensor product of the complexes of their sections over the
functions there.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.tensorTotalSectionsIso`
-/

open CategoryTheory CategoryTheory.Linear.RightModule Limits ComplexShape MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) (U : P)

/-- The sections on an open preserve coproducts. -/
instance preservesCoproducts_totFunctor (J : Type) :
    PreservesColimitsOfShape (Discrete J) (totFunctor (X := X) U) := by
  refine ⟨fun {F} => ?_⟩
  suffices h : ∀ M : J → X.Modules, PreservesColimit (Discrete.functor M) (totFunctor U) from
    @preservesColimit_of_iso_diagram _ _ _ _ _ _ (Discrete.functor (fun j => F.obj ⟨j⟩)) F _
      Discrete.natIsoFunctor.symm (h _)
  intro M
  refine Functor.preservesColimit_of_iSup_range_eq_top _ M (eq_top_iff.2 fun y hy => ?_)
  clear hy
  set S := ⨆ j, LinearMap.range ((totFunctor U).map (Sigma.ι M j)).hom
  change Tot (∐ M) U at y
  induction y using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | of d x =>
    have hx : x ∈ ⨆ j, LinearMap.range ((valueAt ℂ (⟨U, d⟩ : X.Site)).map (Sigma.ι M j)).hom :=
      (Functor.iSup_range_map_sigmaι_eq_top (valueAt ℂ (⟨U, d⟩ : X.Site)) M).symm ▸
        Submodule.mem_top
    show totOf (∐ M) U d x ∈ S
    induction hx using Submodule.iSup_induction' with
    | mem j x hx =>
      obtain ⟨x', rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem
        (p := fun j => LinearMap.range ((totFunctor U).map (Sigma.ι M j)).hom) j
        ⟨totOf (M j) U d x', totMapLin_totOf (Sigma.ι M j) d x'⟩
    | zero => exact (map_zero (totOf (∐ M) U d)).symm ▸ S.zero_mem
    | add a b _ _ ha hb => exact (map_add (totOf (∐ M) U d) a b).symm ▸ add_mem ha hb

/-- **On every open the sections of the tensor product of complexes are the tensor product of the
complexes of sections** over the functions there, naturally in both complexes. -/
def tensorTotalSectionsIso :
    (totFunctor U).mapHomologicalComplex (up ℤ) ⋙
        ((curriedTensor (ModuleCat.{0} (X.ring U))).mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
          (Functor.whiskeringRight _ _ _).obj
            (HomologicalComplex₂.totalFunctor (ModuleCat.{0} (X.ring U)) (up ℤ) (up ℤ) (up ℤ))) ⋙
        (Functor.whiskeringLeft _ _ _).obj ((totFunctor U).mapHomologicalComplex (up ℤ)) ≅
      tensorTotal X ⋙
        (Functor.whiskeringRight _ _ _).obj ((totFunctor U).mapHomologicalComplex (up ℤ)) :=
  Functor.mapBifunctorTotalTransportIso (openwiseSectionsIso X U)

end AlgebraicGeometry.GradedRingDiagram

end
