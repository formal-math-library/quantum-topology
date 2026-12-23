/-
An LMO value of a homology cylinder over the disc.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Trivial
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianFamily
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAId
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCylinders
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LagClass
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.EmptyTangle
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The cylinder over the disc cut out by the empty tangle

The cobordism presented by the empty tangle is a homology cylinder over the disc, and the
identity of `0` is a value of its LMO invariant.

## Main results

* `CylinderLie.tsA_id_zero`: the identity of `0` is the series one.
* `CylinderLie.exists_isLMOValue_disc`: a cylinder over the disc with that value.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open StrandChord Jacobi LMOExamples AlgebraicTopology

/-- The identity of `0` in the category of top-substantial series is the series one. -/
theorem tsA_id_zero : (TsA.id ℚ 0).1 = 1 := by
  simp only [TsA.id, Fin.sum_univ_zero]
  rw [show (⟨0, _⟩ : DiagramSpace.degreePart ℚ (Fin 0 ⊕ Fin 0) 1) = 0 from rfl, map_zero,
    GradedCompletion.exp_zero]

/-- A homology cylinder over the disc has the identity as an LMO value. -/
theorem exists_isLMOValue_disc {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ) : ∃ x : Cylinder 0,
    IsLMOValue Φ (leftBracketedWord 0) (leftBracketedWord 0) x.1 (TsA.id ℚ 0) := by
  obtain ⟨M, hM⟩ := BottomTopTangle.exists_presents emptyTangle
  obtain ⟨j, hj, hr, hside, hrest⟩ := id hM
  have : ContractibleSpace emptyTangle.carrier :=
    convex_standardCube.contractibleSpace (nonempty_interior_standardCube.mono interior_subset)
  have huniv : emptyTangle.exterior = Set.univ := by simp [BottomTopTangle.exterior]
  let e : M.carrier ≃ₜ emptyTangle.carrier :=
    hj.toHomeomorph.trans ((Homeomorph.setCongr (hr.trans huniv)).trans (Homeomorph.Set.univ _))
  have hsub : Subsingleton (firstHomology M.carrier) :=
    (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e
      ).toLinearEquiv.toEquiv.subsingleton_congr.2
        (subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _)
  have hsurf : Subsingleton (firstHomology (standardSurface 0)) := by
    obtain ⟨F, -⟩ := id identity_zero_equivalent_cube
    have : Subsingleton (firstHomology (Cobordism.identity 0).carrier) :=
      (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 F
        ).toLinearEquiv.toEquiv.subsingleton_congr.2 subsingleton_firstHomology_cube
    exact (Cobordism.firstHomologyMap_identity_ends 0).1.1.subsingleton
  have hcyl : M.IsHomologyCylinder :=
    ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩,
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩,
      LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  have hs : IsSymmetrizedLift noStrands.closed (noStrands.integralNu Φ Sum.isRight)
      (emptySeries (ArcIndex 0 0 ⊕ Fin 0)) := by
    unfold QTangleDecomposition.integralNu QTangleDecomposition.withNu
    rw [compositeValue_eq_one noStrands Φ fun j => j.elim0, Finset.univ_eq_empty,
      Finset.toList_empty, List.map_nil, List.prod_nil, mul_one]
    exact isSymmetrizedLift_emptySeries _
  have hk : IsSurgeryValue Φ (g := 0) (f := 0) (k := 0) noStrands 0
      (1 : JacobiSeries ℚ (ArcIndex 0 0)) := by
    refine ⟨by simp, emptySeries _, hs, ?_, ?_⟩
    · rw [ofOpenSeries_emptySeries]
      exact isGaussianAlong_one_of_isEmpty _
    · rw [ofOpenSeries_emptySeries, gaussianIntegralAlong_one_of_isEmpty, signatureFactor]
      simp [Matrix.posInertia, Matrix.negInertia]
  have hu : IsUnnormalizedLMOValue Φ 1 1 M (TsA.id ℚ 0).1 := by
    rw [tsA_id_zero]
    exact ⟨emptyTangle, hM, isHomologyCube_emptyTangle, 0, emptyFramedTangle, 0, noStrands,
      ⟨isHomologyCube_emptyTangle, isSurgeryPresentation_emptyTangle⟩,
      ⟨1, one_pos, fun _ _ i => i.elim0⟩, presents_noStrands,
      rfl, rfl, hk⟩
  refine ⟨Cylinder.mk M hcyl, ?_⟩
  rw [show leftBracketedWord 0 = 1 from rfl]
  refine ⟨⟨hA, hG, rfl, rfl, M, rfl, isLagrangian_of_isHomologyCylinder hcyl⟩, M, TsA.id ℚ 0, TsA.id ℚ 0, rfl, hu, ?_, (TsA.id_comp _).symm⟩
  rw [tsA_id_zero, tGenus, Finset.prod_eq_one fun i _ => i.elim0]

end FiniteTypeFoundations.CylinderLie

end
