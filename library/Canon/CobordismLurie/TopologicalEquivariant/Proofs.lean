import Canon.CobordismLurie.TopologicalEquivariant.Proofs.StandardSimplices
import Canon.CobordismLurie.TopologicalEquivariant.Statements

/-!
# Continuous and simplicial equivariant maps out of a frame bundle agree: proof
-/

open CategoryTheory Simplicial HigherCat

namespace CobordismLurie

attribute [local instance] stdSingularGroup stdSingularAction

/-- The statement `isWeakEquivalence_stdSingularEquivariantMap` holds.

Route: the source gives no proof (the standard fact that spaces of equivariant maps may be formed
in simplicial sets). The frames are a principal bundle over the CW complex; a simplicial
equivariant map out of the extended singular complex extends continuously over the pullback to
its realisation (`TopEq.exists_isHat`), and an equivariant section over the CW complex
(`TopEq.exists_equivariant_section`, from `TopEq.isWeakEquivalence_sing_realisationMap`) brings
it back to the bundle (`TopEq.isWeakEquivalence_stdSingularMap`). Maps out of the singular
complex on standard simplices are compared with these through the pullback of that complex over
restriction to standard simplices, a trivial fibration
(`TopEq.isWeakEquivalence_of_forall_toSSetObjEquiv`). -/
theorem isWeakEquivalence_stdSingularEquivariantMap_proved (n : ℕ)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (Y : Type) [TopologicalSpace Y] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Y]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Y] :
    IsWeakEquivalence (stdSingularEquivariantMap (Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.orthonormalFrameBundle n E).TotalSpace Y) :=
  TopEq.isWeakEquivalence_of_forall_toSSetObjEquiv
    (Bundle.orthonormalFrameBundle n E).isPrincipalBundle (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) _ fun _ _ _ _ _ _ => rfl

end CobordismLurie
