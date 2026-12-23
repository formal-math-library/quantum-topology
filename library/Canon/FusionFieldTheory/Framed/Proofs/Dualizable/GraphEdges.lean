/-
Graphs of tensor functors into pointed categories have adjoint classes.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.GradedVect
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Generators
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading
import Canon.Lemmas.FusionFieldTheory.Boundary.Graph
import Canon.Lemmas.FusionFieldTheory.Boundary.ProductInvertible
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeAdjunction
import Canon.Lemmas.TensorCat.VecG.Pointed

/-!
# Graphs among the generating classes

The label of a semisimple bimodule category that is free of rank one on the right over a pointed
split separable tensor category with simple unit is among the classes with adjoints. So are the
labels of the graphs of tensor functors into categories of twisted graded vector spaces.

* `FusionFieldTheory.Dualizable.labelEdge_mem_adjointEdges_of_free`: free bimodule categories.
* `FusionFieldTheory.Dualizable.labelEdge_graphBimod_mem_adjointEdges`: graphs.
-/

open CategoryTheory MonoidalCategory HigherCat TensorCat

namespace FusionFieldTheory.Dualizable

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The class of a semisimple bimodule category free of rank one on the right over a pointed split
separable tensor category with simple unit has adjoints among the classes. -/
theorem labelEdge_mem_adjointEdges_of_free {C D : FinTensorCat.{0, 0, 1} k}
    (hC : IsSplitSeparable C) (hD : IsSplitSeparable D) [Simple (𝟙_ D.carrier)]
    (hp : TensorCat.IsPointed D.carrier) (M : FinBimodCat k C D) [IsSemisimple M.carrier]
    (m : M.carrier) [(MonoidalRightAction.actionLeft D.carrier m).IsEquivalence] :
    labelEdge P M ∈ adjointEdges P := by
  obtain ⟨N, hN, h, h'⟩ :=
    exists_swap_adjunctions_of_free m (reading P) hp hD.scalar hC.separable hD.separable
  exact ⟨C, D, M, N, hC, hD, inferInstance, hN, h, h', rfl⟩

/-- The graph of a tensor functor into twisted graded vector spaces has adjoints among the
classes. -/
theorem labelEdge_graphBimod_mem_adjointEdges [CharZero k] {C : FinTensorCat.{0, 0, 1} k}
    (hC : IsSplitSeparable C) {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (F : C.carrier ⥤ (VecG.finTensorCat k ω).carrier)
    [F.Monoidal] (hF : IsRightExactLinear k F) :
    labelEdge P (graphBimod F hF) ∈ adjointEdges P := by
  have hD := isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (graphBimod F hF).carrier := hD.separable.2.1.toIsSemisimple
  let m : (graphBimod F hF).carrier := 𝟙_ (VecG.finTensorCat k ω).carrier
  have : (MonoidalRightAction.actionLeft (VecG.finTensorCat k ω).carrier m).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (leftUnitorNatIso (VecG.finTensorCat k ω).carrier).symm
      (Functor.isEquivalence_refl (C := (VecG.finTensorCat k ω).carrier))
  have := Boundary.simple_unit_vecG (k := k) ω
  exact labelEdge_mem_adjointEdges_of_free P hC hD (VecG.isPointed k ω) _ m

end FusionFieldTheory.Dualizable
