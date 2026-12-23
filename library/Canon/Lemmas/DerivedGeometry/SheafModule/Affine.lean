import Canon.DerivedGeometry.QCohFunctor
import Canon.Lemmas.FurtherNotions.AffineSheaves.Modules
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# The DG category of sheaves on an affine prestack

Let a dg algebra `R` present an animated algebra `A`.  The DG category of quasi-coherent sheaves on
`Spec A` is that of the modules over `R`, on which complexes act by base change.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.1.

## Main results

* `DerivedGeometry.Prestack.isDGCategoryByBaseChange_sheafCategory_spec`
* `DerivedGeometry.exists_isInvertibleEdge_toAnimated`: every animated algebra is presented.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Every animated algebra is presented by a dg algebra**, if the ground ring contains `ℚ`. -/
theorem exists_isInvertibleEdge_toAnimated (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    ∃ (R : (DGAlgebra k) _⦋0⦌) (e : SSet.Edge A ((toAnimated k).app _ R)), IsInvertibleEdge e := by
  obtain ⟨-, -, G, -, h⟩ := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  exact ⟨G.app _ A, h.symm.exists_edge A⟩

namespace Prestack

/-- **The sheaves on `Spec A` are the DG category of modules** over each dg algebra `R` that
presents `A`. -/
theorem isDGCategoryByBaseChange_sheafCategory_spec {A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {R : (DGAlgebra k) _⦋0⦌} {e : SSet.Edge A ((toAnimated k).app _ R)} (he : IsInvertibleEdge e) :
    IsDGCategoryByBaseChange R (sheafCategory (Spec A)).toOver := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  obtain ⟨ε, h₀, h₁⟩ := (Spec A).2.exists_lift_edge (Spec.identityPoint A) e.edge
    (e.src_eq.trans (Spec.proj_identityPoint A).symm)
  let y : (dgPoints (Spec A) : SSet.{u + 1}) _⦋0⦌ := ⟨((Spec A).points.δ 0 ε, R),
    (SSet.δ_naturality_apply (Spec A).proj 0 ε).trans ((congrArg _ h₁).trans e.tgt_eq)⟩
  have hy : IsStronglyInitial y := isStronglyInitial_dgPoint_of_point hT _
    (IsStronglyInitial.of_invertible_forget (HomInitial.isStronglyInitial_identity A)
      (SSet.Edge.mk ε h₀ rfl) (isInvertibleEdge_of_edge_eq h₁.symm he))
  have hp := isEquivalence_underlyingEvaluation_of_isStronglyInitial _ hy
  obtain ⟨_, _, -⟩ := id hp
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq R
  have : Quasicategory (underlying (modTensorCategory S).proj : SSet.{u + 1}) := hp.2.1
  exact FurtherNotions.isDGCategoryByBaseChange_sheaves (hp.isPresentable_iff.2
    (FurtherNotions.PerfectModules.compactlyGenerated_modTensorCategory S).1.isPresentable) hy

end Prestack

end DerivedGeometry
