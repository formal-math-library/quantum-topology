/-
The value of a field theory on a disc.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.FieldTheoryLaws
import Canon.Lemmas.Checks.BordismB.ConnectedSurface

/-!
# The value of a field theory on a disc

A field theory with values in Hamiltonian algebras takes the same value on every disc whose circle
is outgoing.

## Main results

* `HamiltonianAlgebra.IsReducedFieldTheory.isIsomorphicAlong_disc_congr`.
-/

noncomputable section

open BordismB CategoryTheory GarsideBaxter.MooreTachikawa Metric
open scoped Manifold ContDiff

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup}
  {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}
  {dual : Prop}

/-- **Every disc has the same value**: a Hamiltonian algebra is the value on one bordism from an
empty manifold to the circle whose surface is a disc exactly if it is the value on any other. -/
theorem IsReducedFieldTheory.isIsomorphicAlong_disc_congr (hZ : IsReducedFieldTheory Z dual)
    {M M' : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty M'.carrier]
    {V : BordismB M circle} {V' : BordismB M' circle}
    (h : Nonempty (V.carrier ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (h' : Nonempty (V'.carrier ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (c : Unit ≃ ConnectedComponents M.carrier ⊕ ConnectedComponents circle.carrier)
    (c' : Unit ≃ ConnectedComponents M'.carrier ⊕ ConnectedComponents circle.carrier)
    {S : HamiltonianAlgebra fun _ : Unit ↦ G} :
    S.IsIsomorphicAlong (Z (Hom.mk V)) c ↔ S.IsIsomorphicAlong (Z (Hom.mk V')) c' := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  let f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x ↦ isEmptyElim x
      contMDiff_invFun := fun x ↦ isEmptyElim x }
  have hf : M.orientation.Preserves M'.orientation f := fun x ↦ isEmptyElim x
  have : ConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
  have : ConnectedSpace V.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  have hV : Hom.mk V = (Hom.ofDiffeo f hf).comp (Hom.mk V') :=
    (Hom.mk_eq_mk_iff.2 (Checks.ConnectedSurface.equiv_iff_nonempty_homeomorph.2
      ⟨e.trans e'.symm⟩)).trans (Hom.ofDiffeo_comp_mk V' f hf).symm
  have h₁ : (Z (Hom.mk V)).Isomorphic
      ((Z (Hom.mk V')).reindex ((componentsCongr f).sumCongr (Equiv.refl _))) := by
    rw [hV]
    exact hZ.1.2.2.2.1 f hf (Hom.mk V')
  have h₂ : ((Z (Hom.mk V)).reindex c).Isomorphic ((Z (Hom.mk V')).reindex c') := by
    refine isomorphic_trans (isomorphic_reindex h₁ c) (isomorphic_trans (reindex_reindex _ _ _) ?_)
    have : c.trans ((componentsCongr f).sumCongr (Equiv.refl _)) = c' :=
      Equiv.ext fun i ↦ c'.symm.injective (Subsingleton.elim _ _)
    rw [this]
    exact isomorphic_refl _
  exact ⟨fun h ↦ isomorphic_trans h h₂, fun h ↦ isomorphic_trans h (isomorphic_symm h₂)⟩

end HamiltonianAlgebra

end
